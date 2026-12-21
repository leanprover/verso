/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Lean.Data.Lsp.Ipc
import Lean.Server.Test.Runner
public import Std.Sync.Mutex
import Lean.Server.FileWorker.WidgetRequests
import VersoUtil.Elan

set_option doc.verso true

/-!
A client of the Lean language server for the tests and benchmarks. It starts {lit}`lake serve` in a
Lake workspace so that documents can import the workspace's libraries. It communicates with the
server over LSP as an editor does. Diagnostics are read through the server's interactive
diagnostics, with their trace messages expanded into text.
-/

namespace VersoGen.Server

open Lean Lean.Lsp Lean.JsonRpc

open Lean.Server.Test.Runner.Client (InteractiveDiagnostic InteractiveGoal MsgEmbed StrictOrLazy)

/--
The directory for the files that the tests and benchmarks generate in the Lake workspace at
{name}`root`. It is below the workspace's {lit}`.lake` directory, which git ignores.
-/
public def scratchDir (root : System.FilePath) (name : String) : System.FilePath :=
  root / ".lake" / "versogen" / name

/--
A language server session, with the ID of its next request and an action that stops the server's
processes.
-/
public structure Server where
  nextId : IO.Ref Nat
  stop : IO Unit

/--
The largest number of milliseconds that a wait on a task counts for the gap between two steps of its
timer. The steps are 10 ms apart, and on a loaded machine they are rarely more than a few hundred
milliseconds apart, so the gaps between slow steps count in full. A longer gap, such as one during
which the machine slept, counts as this much.
-/
public def pollStepCap : Nat := 1000

/--
The time that a wait has counted after a step of its timer, when it had counted {name}`counted`
milliseconds and {name}`step` milliseconds passed since the previous step.
-/
public def countPollStep (counted step : Nat) : Nat := counted + min step pollStepCap

/--
Sleeps in steps of 10 ms until the steps have counted {name}`ms` milliseconds or the task is
cancelled, counting each gap between two steps with {name}`countPollStep`.
-/
def countTo (ms : Nat) : IO Unit := do
  let mut last ← IO.monoMsNow
  let mut counted := 0
  while counted < ms && !(← IO.checkCanceled) do
    IO.sleep 10
    let now ← IO.monoMsNow
    counted := countPollStep counted (now - last)
    last := now

/--
Waits for {name}`task`, and gives whether it finishes before the wait has counted {name}`ms`
milliseconds. The wait returns as soon as {name}`task` finishes. It counts the time in steps of
10 ms, each up to {name}`pollStepCap` milliseconds, so that a gap during which the machine slept
counts as {name}`pollStepCap` milliseconds.
-/
def taskFinishesWithin {β : Type} (ms : Nat) (task : Task β) : IO Bool := do
  if ← IO.hasFinished task then return true
  let timer ← IO.asTask (countTo ms) .dedicated
  let finished ← IO.waitAny [task.map (fun _ => true), timer.map (fun _ => false)]
  IO.cancel timer
  return finished || (← IO.hasFinished task)

/--
Runs {name}`act` in a task of its own and waits for it for at most {name}`ms` milliseconds. The
result is {name}`none` if {name}`act` doesn't finish in time.

When {name}`act` doesn't finish in time, its task is cancelled. The task keeps running until
{name}`act` ends, so an action that would wait for ever ends when {name}`IO.checkCanceled` is true.
-/
public def finishesWithin {α : Type} (ms : Nat) (act : IO α) : IO (Option α) := do
  let task ← IO.asTask act .dedicated
  if ← taskFinishesWithin ms task then return some (← IO.ofExcept task.get)
  IO.cancel task
  return none

/-! # Communication With a Server's Process -/

/-- The standard streams of a server's process: pipes for its LSP messages and its standard error. -/
@[expose] public def serverStdio : IO.Process.StdioConfig :=
  { stdin := .piped, stdout := .piped, stderr := .piped }

/--
The server's report that the file worker of a document exited, or of a fatal error for the
document.
-/
public inductive WorkerExit where
  /-- The worker exited with code 1, as it does after an uncaught exception. -/
  | code1
  /-- The worker exited with a code other than 0, 1 and 2. -/
  | otherCode
  /--
  The server reported a fatal error for the document, without an exit code. The worker exited, or it
  couldn't process the document's header and hasn't exited.
  -/
  | fatalError

/-- The exit of a file worker that a message of the server reports, if it reports one. -/
def WorkerExit.ofMessage? : JsonRpc.Message → Option WorkerExit
  | .responseError _ .workerExited .. => some .code1
  | .responseError _ .workerCrashed .. => some .otherCode
  | .notification "$/lean/fileProgress" (some params) =>
    match fromJson? (toJson params) with
    | .ok (p : LeanFileProgressParams) =>
      if p.processing.any (·.kind == .fatalError) then some .fatalError else none
    | .error _ => none
  | _ => none

/--
The diagnostics that an editor shows for a document after the publication {name}`p`, when it showed
{name}`shown` before. An incremental publication appends its diagnostics to those shown, and any
other publication replaces them.

A server that supports incremental publications sends each version's first publication in full,
and then only the diagnostics that are new. The set shown is that of the last publications, also
for a newer version of the document until a publication for that version arrives.
-/
public def shownAfter (shown : Array Lsp.Diagnostic) (p : PublishDiagnosticsParams) :
    Array Lsp.Diagnostic :=
  if p.isIncremental? == some true then shown ++ p.diagnostics else p.diagnostics

/--
Records the publication {name}`p` in the diagnostics {name}`shown` that an editor shows for each
document, as {name}`shownAfter` gives them.
-/
def recordShown (shown : IO.Ref (Std.HashMap DocumentUri (Array Lsp.Diagnostic)))
    (p : PublishDiagnosticsParams) : IO Unit :=
  shown.modify fun s => s.insert p.uri (shownAfter (s.getD p.uri #[]) p)

/-- A message of a server with the time when the client's reader took it off the pipe. -/
public structure Arrival where
  message : JsonRpc.Message
  /-- The time of arrival, in nanoseconds of {name}`IO.monoNanosNow`. -/
  time : Nat

/--
The largest number of notifications that wait in a client's inbox. When another one arrives, the
oldest one is dropped.
-/
def inboxNotificationLimit : Nat := 1000

/-- The messages that wait in a client's inbox, and why the client's reader ended, once it has. -/
public structure InboxState where
  /-- The messages that haven't been taken, the oldest first. -/
  arrivals : Array Arrival := #[]
  /-- The number of notifications among the waiting messages. -/
  notifications : Nat := 0
  ended? : Option String := none

/-- The messages taken off the pipe by a client's reader, for the client's actions to take. -/
public structure Inbox where
  state : Std.Mutex InboxState
  arrived : Std.Condvar

def Inbox.new : BaseIO Inbox :=
  return { state := ← Std.Mutex.new {}, arrived := ← Std.Condvar.new }

/--
Adds a message to the inbox. When more than {name}`inboxNotificationLimit` notifications wait, the
oldest one is dropped.
-/
def Inbox.push (inbox : Inbox) (a : Arrival) : BaseIO Unit := do
  inbox.state.atomically do
    let s ← get
    let isNotification (a : Arrival) : Bool := a.message matches .notification ..
    let arrivals := s.arrivals.push a
    let notifications := s.notifications + if isNotification a then 1 else 0
    match arrivals.findFinIdx? isNotification with
    | some k =>
      if notifications > inboxNotificationLimit then
        set { s with arrivals := arrivals.eraseIdx k, notifications := notifications - 1 }
      else set { s with arrivals, notifications }
    | none => set { s with arrivals, notifications }
  inbox.arrived.notifyAll

/-- Records that the reader has ended, so that a take from the empty inbox throws an error. -/
def Inbox.close (inbox : Inbox) (reason : String) : BaseIO Unit := do
  inbox.state.atomically (modify fun s => { s with ended? := s.ended?.or (some reason) })
  inbox.arrived.notifyAll

/--
Takes the oldest message from the inbox, waiting until there is one. When the inbox is empty and the
reader has ended, it throws an error with the reason.
-/
def Inbox.take (inbox : Inbox) : IO Arrival := do
  let taken : Except String Arrival ← inbox.state.atomicallyOnce inbox.arrived
      (return !(← get).arrivals.isEmpty || (← get).ended?.isSome) do
    let s ← get
    match s.arrivals[0]?, s.ended? with
    | some a, _ =>
      let notifications := s.notifications - if a.message matches .notification .. then 1 else 0
      set { s with arrivals := s.arrivals.extract 1, notifications }
      return .ok a
    | none, some reason => return .error s!"the server's output ended: {reason}"
    -- Unreachable: the wait ends when a message has arrived or the reader has ended.
    | none, none => return .error "the inbox is empty"
  match taken with
  | .ok a => return a
  | .error e => throw <| IO.userError e

/--
The connection of a client to a server's process. The client's reader takes each message off the
pipe as it arrives, records what it shows and puts it into the client's inbox. It records the first
exit of a file worker that a message reports and the diagnostics that an editor shows for each
document.
-/
public structure Client where
  process : IO.Process.Child serverStdio
  workerExit : IO.Ref (Option WorkerExit)
  /-- The diagnostics that an editor shows for each document, as {name}`shownAfter` gives them. -/
  shown : IO.Ref (Std.HashMap DocumentUri (Array Lsp.Diagnostic))
  /-- The messages collected by the reader and not yet taken. -/
  inbox : Inbox
  /-- The reader, which ends at the end of the server's output. -/
  reader : Task (Except IO.Error Unit)

/-- Actions that communicate with a server's process over LSP. -/
public abbrev ClientM := ReaderT Client IO

/-- Sends a request to the server. -/
public def writeRequest [ToJson α] (r : Request α) : ClientM Unit := do
  (IO.FS.Stream.ofHandle (← read).process.stdin).writeLspRequest r

/-- Sends a notification to the server. -/
public def writeNotification [ToJson α] (n : Notification α) : ClientM Unit := do
  (IO.FS.Stream.ofHandle (← read).process.stdin).writeLspNotification n

/--
Records a publication of diagnostics in the diagnostics that an editor shows, as
{name}`shownAfter` does.
-/
public def Client.recordPublication (client : Client) (p : PublishDiagnosticsParams) : IO Unit :=
  recordShown client.shown p

/--
Records what a message of the server shows: a publication of diagnostics in {name}`shown`, as
{name}`shownAfter` gives it, and the first exit of a file worker in {name}`workerExit`. A
publication that doesn't decode is thrown as an error.
-/
def recordArrival (workerExit : IO.Ref (Option WorkerExit))
    (shown : IO.Ref (Std.HashMap DocumentUri (Array Lsp.Diagnostic))) (message : JsonRpc.Message) :
    IO Unit := do
  if let .notification "textDocument/publishDiagnostics" (some param) := message then
    match fromJson? (toJson param) with
    | .ok p => recordShown shown p
    | .error e => throw <| IO.userError s!"can't decode the diagnostics: {e}"
  workerExit.modify (·.or (WorkerExit.ofMessage? message))

/--
Starts the client of the server's process {name}`process`, with its reader. The reader takes every
message off the pipe as it arrives, records it with {name}`recordArrival` and with
{name}`onMessage`, and puts it into the client's inbox. When the server's output ends or a record
fails, the reader ends and closes the inbox.
-/
public def Client.start (process : IO.Process.Child serverStdio)
    (workerExit : IO.Ref (Option WorkerExit))
    (onMessage : JsonRpc.Message → IO Unit := fun _ => pure ()) : IO Client := do
  let shown ← IO.mkRef {}
  let inbox ← Inbox.new
  let stdout := IO.FS.Stream.ofHandle process.stdout
  let reader ← IO.asTask (prio := .dedicated) do
    try
      repeat
        let message ← stdout.readLspMessage
        let time ← IO.monoNanosNow
        recordArrival workerExit shown message
        onMessage message
        inbox.push { message, time }
    catch e => inbox.close (toString e)
  return { process, workerExit, shown, inbox, reader }

/-- Takes the server's next message from the client's inbox, with its time of arrival. -/
public def readArrival : ClientM Arrival := do
  (← read).inbox.take

/--
Takes the server's next message from the client's inbox. A message that reports the exit of a file
worker is thrown as an error.
-/
public def readMessage : ClientM JsonRpc.Message := do
  let { message, .. } ← readArrival
  if (WorkerExit.ofMessage? message).isSome then
    throw <| IO.userError "the server's file worker exited, or the server reported a fatal error \
      for the document, such as for a header that the file worker couldn't process"
  return message

/-- A server's error response to a request, without the request's ID. -/
public structure ResponseError where
  code : ErrorCode
  message : String
  data? : Option Json := none
deriving ToJson

public instance : ToString ResponseError where
  toString e := (toJson e).compress

/--
Reads the response to the request {name}`id`, discarding the notifications and requests before it.
A response to another request and the exit of a file worker are thrown as errors.
-/
partial def readResponse (id : RequestID) : ClientM (Except ResponseError Json) := do
  let checkId (rid : RequestID) : IO Unit := do
    unless rid == id do throw <| IO.userError s!"Expected id {id}, got id {rid}"
  match ← readMessage with
  | .response rid result =>
    checkId rid
    return .ok result
  | .notification .. | .request .. => readResponse id
  | .responseError rid code message data? =>
    checkId rid
    return .error { code, message, data? }

/--
Reads the response to the request {name}`id` as a value of {name}`α`. An error response is thrown
as an error.
-/
def readResponseAs (id : RequestID) (α) [FromJson α] : ClientM α := do
  match ← readResponse id with
  | .ok result =>
    match fromJson? result with
    | .ok v => return v
    | .error e => throw <| IO.userError s!"Unexpected result '{result.compress}'\n{e}"
  | .error e => throw <| IO.userError s!"error response: {e}"

/--
Waits until the server has published the diagnostics of {name}`version` of the document
{name}`uri`. The result is the diagnostics published in the meantime, merged, if there are any.
-/
partial def collectDiagnostics (id : RequestID) (uri : DocumentUri) (version : Nat) :
    ClientM (Option PublishDiagnosticsParams) := do
  writeRequest ⟨id, "textDocument/waitForDiagnostics", WaitForDiagnosticsParams.mk uri version⟩
  loop none
where
  loop (merged? : Option PublishDiagnosticsParams) : ClientM (Option PublishDiagnosticsParams) := do
    match ← readMessage with
    | .response rid _ => if rid == id then return merged? else loop merged?
    | .responseError rid _ msg _ =>
      if rid == id then throw <| IO.userError s!"waiting for diagnostics failed: {msg}"
      else loop merged?
    | .notification "textDocument/publishDiagnostics" (some param) =>
      match fromJson? (toJson param) with
      | .ok (p : PublishDiagnosticsParams) =>
        loop (some (Ipc.mergePublishDiagnosticsParams merged? p))
      | .error e => throw <| IO.userError s!"can't decode the diagnostics: {e}"
    | _ => loop merged?

/--
The largest number of bytes of a line without its line break that the copy of a server's standard
error keeps before it writes them.
-/
def stderrLineLimit : Nat := 65536

/--
Copies the bytes read from {name}`stderr` to {name}`out` and, as long as {name}`file?` has a handle,
to that file, until the end of {name}`stderr`. Each line is written once its line break is read, a
line longer than {name}`stderrLineLimit` bytes in pieces of that size. It reads on when a write
fails.

The copy reads one byte at a time. It copies about 1.5 MB per second on a loaded machine, so a
server that writes 5 MB at once waits about three seconds for its pipe. In fuzz runs, the servers
write almost nothing to their standard error.
-/
def copyStderr (stderr : IO.FS.Handle) (out : IO.FS.Stream)
    (file? : Option (Std.Mutex (Option IO.FS.Handle))) : IO Unit := do
  let write (bytes : ByteArray) : IO Unit := do
    if bytes.isEmpty then return
    try out.write bytes; out.flush catch _ => pure ()
    if let some file := file? then
      file.atomically do
        if let some handle ← get then
          try handle.write bytes; handle.flush catch _ => pure ()
  -- The bytes read after the last line break
  let mut line := ByteArray.empty
  repeat
    -- A read returns once it has as many bytes as it asks for, or at the end of the pipe. A read of
    -- one byte returns each byte as soon as the process has written it.
    let byte ← stderr.read 1
    if byte.isEmpty then break
    line := line ++ byte
    if byte.data == #['\n'.toUInt8] || line.size ≥ stderrLineLimit then
      write line
      line := .empty
  write line

/--
The copy of a server's standard error, made in a task of its own, with the file that receives it.
-/
structure StderrCopy where
  task : Task (Except IO.Error Unit)
  file? : Option (Std.Mutex (Option IO.FS.Handle))

/--
Spawns a server's process with {name}`args` and copies its standard error to {name}`out` and to the
file {name}`stderrFile?`.
-/
def spawnServer (args : IO.Process.SpawnArgs) (out : IO.FS.Stream)
    (stderrFile? : Option System.FilePath) : IO (IO.Process.Child serverStdio × StderrCopy) := do
  let child ← IO.Process.spawn { args with toStdioConfig := serverStdio }
  let file? ← stderrFile?.mapM fun path => do
    Std.Mutex.new (some (← IO.FS.Handle.mk path .write))
  let task ← IO.asTask (copyStderr child.stderr out file?) .dedicated
  return (child, { task, file? })

/--
How long the copy of a server's standard error and the client's reader of its output have to reach
the ends of their pipes after the server stops, in milliseconds.
-/
def drainDeadline : Nat := 5000

/--
Waits until the copy has reached the end of the server's standard error, for at most
{name}`deadline` milliseconds. When the deadline passes first, the file ends with a line that says
so, and the copy writes nothing more to it.
-/
def StderrCopy.finish (copy : StderrCopy) (deadline : Nat := drainDeadline) : IO Unit := do
  if ← taskFinishesWithin deadline copy.task then return
  if let some file := copy.file? then
    file.atomically do
      if let some handle ← get then
        try
          handle.putStr s!"\n[this file ends here, {deadline} ms after the server stopped, before \
            the end of the server's standard error]\n"
        catch _ => pure ()
      set (none : Option IO.FS.Handle)

/--
Waits until the client's reader has reached the end of the server's output, for at most
{name}`deadline` milliseconds. When the deadline passes first, the inbox is closed, so that a take
from it doesn't wait for the reader.
-/
def Client.finish (client : Client) (deadline : Nat := drainDeadline) : IO Unit := do
  unless ← taskFinishesWithin deadline client.reader do
    client.inbox.close s!"the server's output didn't end within {deadline} ms after it stopped"

/--
The IDs of the child processes of the process {name}`pid`. They are empty when they can't be listed.
-/
public def childProcesses (pid : UInt32) : IO (Array UInt32) := do
  try
    let out ← IO.Process.output { cmd := "pgrep", args := #["-P", toString pid, "."] }
    return (out.stdout.splitOn "\n").toArray.filterMap fun line =>
      line.trimAscii.toNat?.map (·.toUInt32)
  catch _ => return #[]

/-- The IDs of the descendants of the process {name}`pid`, parents before their children. -/
public partial def descendants (pid : UInt32) : IO (Array UInt32) := do
  let children ← childProcesses pid
  return children ++ (← children.flatMapM descendants)

/-- Sends {lit}`SIGKILL` to the processes of the process group {name}`pgid`. -/
def killGroup (pgid : UInt32) : IO Unit := do
  try discard <| IO.Process.output { cmd := "pkill", args := #["-KILL", "-g", toString pgid] }
  catch _ => pure ()

/--
Kills a server's processes with {lit}`SIGKILL` and waits for {lit}`lake serve` to exit: first the
file workers, which are the children of {lit}`lean --server` in sessions of their own, with their
descendants, then the process group of {lit}`lake serve` and {lit}`lean --server`.

A file worker is killed with its process group, which its descendants are in unless one of them
started a group of its own. Such a group is killed too.
-/
def stopProcessGroup (child : IO.Process.Child serverStdio) : IO Unit := do
  for leanServer in ← childProcesses child.pid do
    for worker in ← childProcesses leanServer do
      -- The descendants are listed before any of them is killed.
      let tree := #[worker] ++ (← descendants worker)
      for pid in tree do killGroup pid
    let args := #["-KILL", "-P", toString leanServer]
    try discard <| IO.Process.output { cmd := "pkill", args } catch _ => pure ()
  try child.kill catch _ => pure ()
  try discard child.wait catch _ => pure ()

public def Server.freshId (server : Server) : IO Nat :=
  server.nextId.modifyGet fun n => (n, n + 1)

/-- Sends a request and waits for its response, discarding notifications in between. -/
def Server.request (server : Server) (method : String) [ToJson α] (params : α) (β)
    [FromJson β] : ClientM β := do
  let id ← server.freshId
  writeRequest ⟨id, method, params⟩
  readResponseAs id β

/--
Sends a request and gives its result, or the server's error response. The exit of a file worker is
thrown, as {name}`readMessage` does.
-/
public def Server.request? (server : Server) (method : String) [ToJson α] (params : α) :
    ClientM (Except ResponseError Json) := do
  let id ← server.freshId
  writeRequest ⟨id, method, params⟩
  readResponse id

/-- Initializes the server in the same way as {name}`Lean.Server.Test.Runner.main`. -/
public def initializeServer : ClientM Unit := do
  let initializationOptions? := some {
    hasWidgets? := some true
    logCfg? := none
  }
  let capabilities := {
    textDocument? := some {
      completion? := some {
        completionItem? := some {
          insertReplaceSupport? := true
        }
      }
    }
    lean? := some {
      incrementalDiagnosticSupport? := some true
      silentDiagnosticSupport? := some true
      rpcWireFormat? := some .v1
    }
  }
  writeRequest ⟨0, "initialize", { initializationOptions?, capabilities : InitializeParams }⟩
  let _ ← readResponseAs 0 InitializeResult
  writeNotification ⟨"initialized", InitializedParams.mk⟩

/--
Sends the shutdown request {name}`id`, waits for its response and sends the exit notification. The
exit of a file worker is recorded in the client without an error. An error response to the request
is thrown with the server's message.
-/
partial def shutdownServer (id : RequestID) : ClientM Unit := do
  writeRequest ⟨id, "shutdown", Json.null⟩
  loop
where
  loop : ClientM Unit := do
    match (← readArrival).message with
    | .response rid _ => if rid == id then writeNotification ⟨"exit", Json.null⟩ else loop
    | .responseError rid _ msg _ =>
      if rid == id then throw <| IO.userError s!"error response to the shutdown request: {msg}"
      else loop
    | _ => loop

/-- The reason that language servers can't be run on a platform, given whether it is Windows. -/
def unsupportedPlatform? (isWindows : Bool) : Option String :=
  if isWindows then
    some "Code that starts a language server doesn't run on Windows, since the server's processes \
      can't be stopped there."
  else none

/-- Gives the reason that language servers can't be run on this platform, if there is one. -/
public def unsupportedHere? : IO (Option String) :=
  return unsupportedPlatform? (System.Platform.getIsWindows ())

/--
How long a server has to answer the shutdown request and exit, in milliseconds, unless the caller of
{lit}`withServer` gives another limit.
-/
public def shutdownDeadline : Nat := 10000

/-- How the shutdown of a server went. -/
public inductive Shutdown where
  /-- The server exited in time with the exit code {name}`code`. -/
  | exited (code : UInt32)
  /-- The server didn't exit in time and was killed. -/
  | late
  /-- An error ended the shutdown, and the server was killed. -/
  | failed (error : String)
deriving Repr, BEq

/--
Shuts the server of {name}`client` down with the request {name}`id` and waits for its process to
exit, for at most {name}`deadline` milliseconds.
-/
def Client.shutdown (client : Client) (id : RequestID) (deadline : Nat := shutdownDeadline) :
    IO Shutdown := do
  try
    let code? ← finishesWithin deadline <| ReaderT.run (r := client) do
      shutdownServer id
      (← read).process.wait
    return code?.elim .late .exited
  catch e => return .failed (toString e)

/--
Runs {name}`act` in a session of {lit}`lake serve` in the Lake workspace at {name}`root`, then shuts
the server down.

Lean receives {name}`options`. The server is also shut down when {name}`act` throws, and killed when
the shutdown fails or takes more than {name}`shutdownLimit` milliseconds. When {name}`initServer` is false, {name}`act`
must call {name}`initializeServer`.

The server's standard error is copied to the caller's and, with {name}`stderrFile?`, to that file.
The client's reader records the first exit of a file worker that the server reports in
{name}`workerExit`, and records each message of the server with {name}`onMessage`. How the shutdown
went is recorded in {name}`shutdown`.
-/
public def withServer (root : System.FilePath) (options : Array String)
    (act : Server → ClientM α) (initServer : Bool := true)
    (stderrFile? : Option System.FilePath := none)
    (workerExit : Option (IO.Ref (Option WorkerExit)) := none)
    (shutdown : Option (IO.Ref (Option Shutdown)) := none)
    (onMessage : JsonRpc.Message → IO Unit := fun _ => pure ())
    (shutdownLimit : Nat := shutdownDeadline) : IO α := do
  let args := Verso.Elan.getSpawnArgsForLake (#["serve", "--"] ++ options) (cwd := some root)
  let (child, copy) ← spawnServer { args with setsid := true } (← IO.getStderr) stderrFile?
  let client ← Client.start child (← workerExit.getDM (IO.mkRef none)) onMessage
  let server : Server := { nextId := ← IO.mkRef 1, stop := stopProcessGroup child }
  let stop : IO Unit := do
    let result ← client.shutdown (.num (← server.freshId)) shutdownLimit
    unless result matches .exited _ do server.stop
    if let some r := shutdown then r.set (some result)
    copy.finish
    client.finish
  try
    let result ← ReaderT.run (r := client) do
      if initServer then initializeServer
      act server
    stop
    return result
  catch e =>
    stop
    throw e

/-- An open document in a language server session, with its current version. -/
public structure OpenDoc where
  server : Server
  uri : DocumentUri
  version : IO.Ref Nat

/-- Writes a document's text to {name}`path` and opens the document in the server. -/
public def Server.openDoc (server : Server) (path : System.FilePath) (text : String) :
    ClientM OpenDoc := do
  if let some dir := path.parent then IO.FS.createDirAll dir
  IO.FS.writeFile path text
  let uri := System.Uri.pathToUri (← IO.FS.realPath path)
  writeNotification ⟨"textDocument/didOpen", {
    textDocument := { uri, languageId := "lean", version := 1, text } : DidOpenTextDocumentParams }⟩
  return { server, uri, version := ← IO.mkRef 1 }

public def OpenDoc.close (doc : OpenDoc) : ClientM Unit :=
  writeNotification ⟨"textDocument/didClose",
    { textDocument := { uri := doc.uri } : DidCloseTextDocumentParams }⟩

/-- Opens a closed document again with {name}`text`, as its next version. -/
public def OpenDoc.reopen (doc : OpenDoc) (text : String) : ClientM Unit := do
  let version ← doc.version.modifyGet fun v => (v + 1, v + 1)
  writeNotification ⟨"textDocument/didOpen", {
    textDocument := { uri := doc.uri, languageId := "lean", version, text }
    : DidOpenTextDocumentParams }⟩

/-- Sends an LSP edit as the next version. -/
public def OpenDoc.change (doc : OpenDoc) (e : Lsp.TextEdit) : ClientM Unit := do
  let version ← doc.version.modifyGet fun v => (v + 1, v + 1)
  writeNotification ⟨"textDocument/didChange", {
    textDocument := { uri := doc.uri, version? := some version }
    contentChanges := #[.rangeChange e.range e.newText]
    : DidChangeTextDocumentParams }⟩

/-- How long a document has to finish processing, in milliseconds. -/
def processingDeadline : Nat := 5 * 60 * 1000

/--
Runs {name}`act`, which waits for the server to process {name}`version` of the document. When
{name}`act` hasn't finished after five minutes, the server is stopped and an error that names the
document and the version is thrown.
-/
def OpenDoc.waitWithin (doc : OpenDoc) (version : Nat) (act : ClientM Unit) : ClientM Unit := do
  let client ← read
  if (← finishesWithin processingDeadline (ReaderT.run (r := client) act)).isNone then
    doc.server.stop
    throw <| IO.userError
      s!"the language server didn't finish version {version} of {doc.uri} within five minutes"

/--
Waits until the server has processed the current version and discards its diagnostics. When the
server hasn't finished after five minutes, it is stopped and an error that names the document and
the version is thrown.
-/
public def OpenDoc.wait (doc : OpenDoc) : ClientM Unit := do
  let id ← doc.server.freshId
  let version ← doc.version.get
  doc.waitWithin version (discard <| collectDiagnostics id doc.uri version)

/-- A diagnostic, with its message as text and with trace nodes expanded. -/
public structure TextDiagnostic where
  pos : Lsp.Position
  severity : String
  text : String
  endPos : Lsp.Position := pos
  /--
  Whether the server marks the diagnostic as silent. An editor shows a silent diagnostic among a
  position's messages, without a squiggle and without listing it among all messages.
  -/
  silent : Bool := false
deriving BEq, Repr, Inhabited, ToJson, FromJson

/-- A diagnostic's severity, preceded by {lit}`silent` for a silent diagnostic. -/
public def TextDiagnostic.kind (d : TextDiagnostic) : String :=
  if d.silent then s!"silent {d.severity}" else d.severity

public def TextDiagnostic.describe (d : TextDiagnostic) : String :=
  s!"{d.pos.line + 1}:{d.pos.character} {d.kind}: {d.text}"

/--
Runs each request to a server or wait on it, for instance within a time limit. The guard that runs
the action unchanged is {lean}`fun act => act`.
-/
public abbrev Guard := {α : Type} → ClientM α → ClientM α

def OpenDoc.rpcCall (doc : OpenDoc) (guard : Guard) (rpcSession : UInt64) (method : Name)
    (params : Json) (β : Type) [FromJson β] : ClientM β :=
  guard <| doc.server.request "$/lean/rpc/call"
    ({ textDocument := { uri := doc.uri }, position := ⟨0, 0⟩, sessionId := rpcSession, method,
       params } : RpcCallParams) β

/--
The text of a goal as the infoview shows it: the case name, one line for each group of hypotheses
with their type and value, and the target after the goal's prefix.
-/
def goalText (g : InteractiveGoal) : String :=
  let hyps := g.hyps.map fun h =>
    let names := " ".intercalate (h.names.filter (· != toString Name.anonymous)).toList
    let value := (h.val?.map (s!" := {·.stripTags}")).getD ""
    s!"{if names.isEmpty then ":" else names ++ " :"} {h.type.stripTags}{value}"
  let caseLine := (g.userName?.map (s!"case {·}")).toArray
  "\n".intercalate (caseLine ++ hyps |>.push (g.goalPrefix ++ g.type.stripTags)).toList

/-- Renders an interactive message as text, expanding trace children that are sent lazily. -/
partial def render (doc : OpenDoc) (guard : Guard) (rpcSession : UInt64) :
    Widget.TaggedText MsgEmbed → ClientM String
  | .text s => pure s
  | .append xs => return (← xs.mapM (render doc guard rpcSession)).foldl (· ++ ·) ""
  | .tag e _ =>
    match e with
    | .expr t => pure t.stripTags
    | .goal g => pure (goalText g)
    | .widget _ alt => render doc guard rpcSession alt
    | .trace _ cls msg _ children => do
      let children : Array (Widget.TaggedText MsgEmbed) ← match children with
        | .strict cs => pure cs
        | .lazy ref =>
          doc.rpcCall guard rpcSession `Lean.Widget.lazyTraceChildrenToInteractive (toJson ref) _
      let mut out := s!"[{cls}] {← render doc guard rpcSession msg}"
      for c in children do
        for line in (← render doc guard rpcSession c).split '\n' do
          out := out ++ "\n  " ++ line
      return out

/--
The text of an interactive message as the server publishes it, in the pieces between its goals. The
published text has each goal laid out as text, and each trace as {lit}`(trace)`.
-/
partial def publishedPieces (msg : Widget.TaggedText MsgEmbed) : Array String :=
  let (pieces, last) := go msg (#[], "")
  pieces.push last
where
  go : Widget.TaggedText MsgEmbed → Array String × String → Array String × String
    | .text s, (pieces, text) => (pieces, text ++ s)
    | .append xs, acc => xs.foldl (fun acc x => go x acc) acc
    | .tag (.expr t) _, (pieces, text) => (pieces, text ++ t.stripTags)
    | .tag (.goal _) _, (pieces, text) => (pieces.push text, "")
    | .tag (.widget _ alt) _, acc => go alt acc
    | .tag (.trace ..) _, (pieces, text) => (pieces, text ++ "(trace)")

/--
Whether {name}`text` is a published message with the pieces {name}`pieces` between its goals, with
any text in place of each goal.
-/
public def matchesPublished (pieces : Array String) (text : String) : Bool :=
  match pieces.toList with
  | [] => false
  | [whole] => text == whole
  | first :: rest => text.startsWith first && go rest (text.drop first.length).copy
where
  /-- Whether a text has the pieces in order and ends with the last one. -/
  go : List String → String → Bool
    | [], _ => true
    | [last], text => text.endsWith last
    | piece :: rest, text =>
      if piece.isEmpty then go rest text
      else
        -- The text after the piece's first occurrence
        match text.splitOn piece with
        | _ :: after@(_ :: _) => go rest (piece.intercalate after)
        | _ => false

/-- The name of a diagnostic's severity, which is {lit}`info` when it has none. -/
def severityName : Option DiagnosticSeverity → String
  | some .error => "error"
  | some .warning => "warning"
  | some .information => "info"
  | some .hint => "hint"
  | none => "info"

/-- A diagnostic of the server's interactive diagnostics, as text and as the server publishes it. -/
public structure RenderedDiagnostic where
  diagnostic : TextDiagnostic
  /-- The published text of the diagnostic's message, in the pieces between its goals. -/
  published : Array String
deriving BEq, Inhabited

/--
The current version's diagnostics, with their messages as text, in the order of their positions.
Each request and the wait for the diagnostics run in {name}`guard`.
-/
public def OpenDoc.renderedDiagnostics (doc : OpenDoc) (guard : Guard := fun act => act) :
    ClientM (Array RenderedDiagnostic) := do
  guard doc.wait
  let rpcSession := (← guard <| doc.server.request "$/lean/rpc/connect"
    ({ uri := doc.uri } : RpcConnectParams) RpcConnected).sessionId
  let diags ← doc.rpcCall guard rpcSession `Lean.Widget.getInteractiveDiagnostics
    (toJson ({ lineRange? := none } : Widget.GetInteractiveDiagnosticsParams))
    (Array InteractiveDiagnostic)
  let mut out := #[]
  for d in diags do
    let diagnostic := {
      pos := d.range.start, endPos := d.range.end, severity := severityName d.severity?,
      text := ← render doc guard rpcSession d.message, silent := d.isSilent? == some true
    }
    out := out.push { diagnostic, published := publishedPieces d.message }
  return out.qsort fun a b =>
    (compare a.diagnostic.pos b.diagnostic.pos).then (compare a.diagnostic.text b.diagnostic.text)
      == .lt

/--
The current version's diagnostics, as text, in the order of their positions. Each request and the
wait for the diagnostics run in {name}`guard`.
-/
public def OpenDoc.diagnostics (doc : OpenDoc) (guard : Guard := fun act => act) :
    ClientM (Array TextDiagnostic) :=
  return (← doc.renderedDiagnostics guard).map (·.diagnostic)

/--
The diagnostics that an editor shows for the document now, as the server published them. Their
messages are plain text, in which each trace is {lit}`(trace)`.
-/
public def OpenDoc.shownDiagnostics (doc : OpenDoc) : ClientM (Array TextDiagnostic) := do
  let shown := (← (← read).shown.get).getD doc.uri #[]
  return shown.map fun d => {
    pos := d.range.start, endPos := d.range.end, severity := severityName d.severity?,
    text := d.message, silent := d.isSilent? == some true
  }

/-! # Elaboration Time -/

/-- Throws if the diagnostics include an error. -/
def checkDiagnostics (p : PublishDiagnosticsParams) : IO Unit := do
  for d in p.diagnostics do
    if d.severity? == some .error then
      throw <| IO.userError s!"error while processing the file: {toJson d}"

/--
Waits until the server's {lit}`$/lean/fileProgress` notifications report that it has processed the
whole file, and throws when the server reports an error or a fatal error. It is modeled on
{name}`Lean.Server.Test.Runner.waitForMessage`.
-/
partial def waitForProcessingDone (uri : DocumentUri) (version : Nat) : ClientM Unit := do
  match ← readMessage with
  | .notification "textDocument/publishDiagnostics" (some param) =>
    match fromJson? (α := PublishDiagnosticsParams) (toJson param) with
    | Except.ok diagnosticParam =>
      checkDiagnostics diagnosticParam
      waitForProcessingDone uri version
    | Except.error inner =>
      throw <| IO.userError s!"Cannot decode publishDiagnostics parameters\n{inner}"
  | .notification "$/lean/fileProgress" (some param) =>
    match fromJson? (α := LeanFileProgressParams) (toJson param) with
    | .ok p =>
      if p.textDocument.uri == uri then
        if p.processing.isEmpty && p.textDocument.version?.getD version ≥ version then
          return
      waitForProcessingDone uri version
    | .error inner =>
      throw <| IO.userError s!"Cannot decode fileProgress parameters\n{inner}"
  | _ => waitForProcessingDone uri version

/--
The time in milliseconds that the server needs to process the file at {name}`path` again after
{name}`newText` is inserted on a line of its own at {name}`line` and {name}`character`, both counted
from 0. The server runs in the Lake workspace at {name}`root`. It throws if the server reports an
error or if a version of the file isn't processed within five minutes.
-/
public def reElabTime (root path : System.FilePath) (newText : String) (line character : Nat) :
    IO Nat := do
  let text ← IO.FS.readFile path
  withServer root #["-DstderrAsMessages=false"] fun server => do
    let doc ← server.openDoc path text
    doc.waitWithin 1 (waitForProcessingDone doc.uri 1)
    let pos : Lsp.Position := { line, character }
    let processingStart ← IO.monoMsNow
    doc.change { range := ⟨pos, pos⟩, newText := s!"\n{newText}\n" }
    doc.waitWithin 2 (waitForProcessingDone doc.uri 2)
    let processingEnd ← IO.monoMsNow
    if let some diags ← collectDiagnostics (← server.freshId) doc.uri 2 then
      checkDiagnostics diags
    return processingEnd - processingStart
