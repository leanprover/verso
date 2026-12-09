# Fuzzer for Verso in the Language Server

The fuzzer tests Verso in the Lean language server with generated
documents and edits. Its oracles check incremental elaboration against
elaboration from scratch, the reuse of top-level blocks (the blocks
directly in a document's body), the responses to LSP requests, and
that the server answers in time. The documents and edits come from the
`VersoGen` library, which is described in `bench/reuse/README.md`.

## Fuzz Runs

From a seed, the fuzzer chooses a _genre profile_, which gives the
document header and the directives, code blocks, block commands, roles
and metadata that a document may use. It generates a _surface
document_ of that profile, which represents a document as an author
writes it, and a list of edits to the surface document. It then opens
the document's text in a language server and sends each edit as _LSP
edits_, each of which is one `textDocument/didChange` notification.
After each edit, the fuzzer waits for the server's diagnostics and
applies its _oracles_, which check the server's responses against what
is expected of the document. A fuzz run _fails_ when an oracle fails.
Otherwise, it is _approved_ by every oracle.

The surface document with its edits is an _edit script_. A _fuzz run_
is an edit script together with a delay between LSP edits, the seed of
the positions where hovers are compared, and a configuration. The
options `--hovers`, `--proof-states`, `--no-intermediate-states`,
`--no-language-server-checks`, `--no-stall-check`,
`--no-early-requests`, `--request-interval-per-mb` and `--time-limit`
set the configuration. The fuzzer executes fuzz runs. An _execution_
of a fuzz run opens its document in a language server and sends it the
edits. An execution goes through _steps_, such as initializing a
server, sending an LSP edit or waiting for diagnostics. The fuzzer's
_watchdog_ stops both servers when a request to a server or a wait on
it exceeds the _time limit_ (two minutes by default). A failing fuzz
run can be executed again with `run --seeds <n>..<n>` and the same
options.

Each execution uses two language servers. The _re-elaborating server_
receives the edits. The LSP edits of one edit are its _edit sequence_.
The difference between the texts before and after an edit consists of
_replacements_, each of which is a span of the text together with the
new text that replaces it. An edit's _splitting strategy_ decides how
its replacements become LSP edits. With `wholeHunks`, each replacement
is one LSP edit. With `typing`, each replacement's old text is deleted
and its new text is typed a few characters at a time. With `garbage`,
a short piece of nonsense is inserted where each replacement goes and
removed after the replacement. With `typo`, a typo is made and
corrected before each replacement. The generator gives an edit a
reordering seed with the chance of `--reorder-chance` (30 percent by
default), and that edit's replacements are sent in a random order that
gives the same text. The second server, the _cold server_, elaborates
from scratch each text compared by the semantic oracle. Such an
elaboration is a _cold elaboration_. The cold server opens each
compared text before the re-elaborating server receives it. The fuzzer
sends the LSP edit that gives the text once the cold elaboration has
reached the top-level block of the first change since the last state
that the fuzzer read, so that the two servers elaborate the rest of
the text at the same time. Without a wait between LSP edits, the cold
elaboration of the sequence's last state reaches the block of the
sequence's first change before the first LSP edit, and the cold server
is suspended from then until the last LSP edit.

Between two LSP edits, the fuzzer waits for the fuzz run's delay,
which is either a fixed number of milliseconds or as long as it takes
to receive diagnostics (`wait`). With 0 ms, it sends the next LSP edit
as soon as it has sent the previous one. A _state_ is the
re-elaborating server's text after an LSP edit together with the
server's responses for that text. A state after an LSP edit that isn't
the last of its edit sequence is an _intermediate state_. By default,
the semantic oracle compares the intermediate states of the edit
sequences that make typos, and with the delay `wait` those of every
edit sequence. The fuzzer waits for diagnostics after each LSP edit
whose state it compares. With `--no-intermediate-states`, it compares
only the state at the end of each edit sequence, also in edit
sequences that make typos.

## Running the Fuzzer

The program `verso-internal-fuzz` must be started in the repository
root, and it doesn't run on Windows. It is started with `lake exe`,
which builds the program together with what the generated documents
import:

```
lake exe verso-internal-fuzz run --seeds 0..20
```

When the program is started directly on a tree that isn't fully built,
the language servers' file workers build the documents' imports at the
same time. Such builds can fail, and the fuzzer then reports crashes.

The range of `--seeds` includes both ends. Without `--seeds`, the
seeds start at 0 and have no end. With `--minutes`, the `run` command
doesn't start a fuzz run after that many minutes. The option `-j` sets
the number of the fuzzer's _workers_, which execute fuzz runs at the
same time. `lake exe verso-internal-fuzz run --help` lists every
option. The language servers inherit the fuzzer's environment.

Each fuzz run's document has a _size_: `small`, `medium` or
`very-large`. The option `--sizes` lists the sizes that the `run`
command chooses from, with their weights, as in
`--sizes small:80,medium:15,very-large:5`, the default. The seed
chooses a size with a chance of its weight divided by the sum of the
weights, and then the document's numbers from the size's ranges:

| Size         | Top-level blocks | Sub-parts | Edits wanted |
| ------------ | ---------------- | --------- | ------------ |
| `small`      | 2 to 8           | 0 to 3    | 1 to 6       |
| `medium`     | 6 to 24          | 0 to 9    | 1 to 6       |
| `very-large` | 80 to 320        | 0 to 120  | 1 to 2       |

The options `--blocks`, `--parts` and `--edits` replace these ranges
for every size. A script has at most the number of edits wanted, and
exactly as many unless the document runs out of nodes that take an
edit. Containers that are top-level blocks have one to four children
in small documents and three to eight in medium ones. With a chance of
10 percent, such a container has 60 to 140 children in medium
documents and 20 to 200 in very large ones. For example,
`--sizes very-large:1` runs very large documents only.

A fuzz run of a very large document checks less, and its line in the
output shows how: it gets a delay other than `wait` when `--delays`
has one, no comparisons of intermediate states, and a time limit of at
least 300 seconds for each wait on a server. Each comparison of a very
large document's state with a cold elaboration takes about a minute.

## Reading the Results

After each fuzz run, the `run` command prints one line:

```
seed <n>: <parameters> (<k> LSP edits): ok in <ms> ms; <e> fuzz runs executed, <f> failed
```

The `<parameters>` are the fuzz run's genre profile, its size, its
document's numbers of top-level blocks and sub-parts, the number of
edits wanted, the delay, the number of edits, the number of edits
whose replacements are sent in another order, and the parts of the
configuration that differ from the default. The generator spreads the
edits uniformly over the document's nodes. For a failing fuzz run,
`ok` is `FAILED`, and the failure follows on indented lines. The two
counts are those of all the fuzzer's workers so far. With more than
one worker, the lines of worker `i` start with `worker i: `. Before
the last line, a line for each size gives its numbers of fuzz runs and
of failures, their total time and their median time. The last line has
the final totals. The exit code is 0 when every fuzz run is approved
by every oracle. It is 1 when a fuzz run failed, one of the fuzzer's
workers stopped with an error or the command line is invalid.

A failure's report names the oracle that failed and the edit sequence
during or after which it failed. A failure can also be a _crash_.
Lean's language server elaborates each document in a separate process,
its _file worker_. In a crash, a server's file worker exited, an error
ended the execution without the fuzzer's watchdog stopping it, a
server's shutdown ended with an error or an exit code other than 0, or
the fuzz run's genre profile or edit script is invalid. When a file
worker exited, the report names its server, says how the worker
exited, and says whether this happened before the server reported the
document's header as processed. The server's report of a fatal error
for the document counts as an exit, also when it is about a header
that the file worker couldn't process. The `run` command writes each
failing fuzz run to `<out>/seed-<n>/`, where `<out>` is
`.lake/versogen/fuzz/runs/` unless `--out` gives another directory.
The files replace those of an earlier failure of the seed:

- `run.json` is the _saved run_, the fuzz run in a file.
- `script.json` is the fuzz run as an edit script for the reuse
  benchmark of `bench/reuse/`, which measures how much of a document
  the language server reuses after an edit. The delay, hover seed and
  configuration are extra fields.
- `failure.txt` is the failure's report.
- `failure.json` is the failure as JSON, with its summary and, for a
  semantic failure, the names of the files with the state's text and
  the cold server's text.
- `state-<s>-<k>.lean` is the text of a semantic failure's state,
  after LSP edit `<k>` of edit sequence `<s>`.
- `state-<s>-<k>-cold.lean` is the cold server's text when it differs
  from the state's text. It differs with the semantic fault, which the
  option `--inject-fault semantic` injects and which appends a
  paragraph to the cold server's text.
- `stderr-re-elaborating.txt` and `stderr-cold.txt` are what each
  server wrote to its standard error during the execution, at most the
  last megabyte. When a file worker keeps a server's standard error
  open for five seconds after the server stopped, the copy stops, and
  the file's last line says that the file doesn't reach the end of the
  server's standard error. The lines written before then are in the
  file. The servers' standard error also reaches the fuzzer's. On
  macOS, the system writes a crash report for a crashed process under
  `~/Library/Logs/DiagnosticReports`, named after the process
  (`lean-<date>-<time>.ips`). The one written at the time of the
  failure usually belongs to the crashed server.
- `shrunk.json`, `shrunk-script.json` and `shrunk.txt` correspond to
  `run.json`, `script.json` and `failure.txt` for the fuzz run after
  shrinking. `shrunk.txt` also lists the shrink steps. When shrinking
  changes a fixed delay into `wait`, the shrunk fuzz run still
  compares the intermediate states of an edit sequence exactly when
  the original fuzz run compares those of the edit sequences with the
  same splitting strategy. The shrunk fuzz run's failure as JSON, its
  texts and the servers' standard error are in `shrunk-failure.json`,
  `shrunk-state-<s>-<k>.lean`, `shrunk-state-<s>-<k>-cold.lean` and
  the files `shrunk-stderr-…`. They come from the last execution of
  the shrunk fuzz run that failed in the same way. After shrinking,
  the shrunk fuzz run is executed once more. `shrunk.txt` and the
  output say whether it reproduced the failure, reproduced as another
  failure or did not reproduce.

In the report of a semantic failure, each difference is shown in the
text that contains its range, in the style of the Rust compiler's
messages. That text is the re-elaborating server's text, or the cold
server's text when only the cold server's response has the differing
item. The lines of the top-level block that contains the difference
and of the blocks before and after it are shown, with the difference's
range underlined. When the range isn't in a top-level block, its lines
are shown together with the two lines before it and the two lines
after it. Below the range, the differing values are shown, for each
server that has one. In a diagnostic's message or a hover's contents,
the span that differs is marked with carets, and a line break is shown
as `↵`. Positions are given as `line:column` in the convention of
Lean's `Position`, with lines counted from 1 and columns counted in
code points from 0. Tabs are shown as four spaces, but carets are
misaligned after characters that a terminal shows twice as wide, such
as emoji. `failure.json` also has the state's text and the cold
server's text, the whole responses, and the LSP edits of the edit
sequence up to the state. Its positions follow LSP: lines and
characters are counted from 0, characters in UTF-16 code units.

Unless `--no-shrink` is given, each failing fuzz run is shrunk. In a
_shrink_, the fuzzer executes _candidates_, which are changed copies
of the fuzz run that are usually smaller. When a candidate fails in
the same way, the fuzzer replaces the fuzz run with it and goes on
shrinking. Each such replacement is a _shrink step_. Two failures are
the same when the same oracle fails or both are crashes, with more
details equal for some kinds. For the semantic oracle, either both
failures are at the end of an edit sequence or neither is, and the
first differences are of the same kind. They concern the same LSP
feature. Differing diagnostics also agree in the severity, in whether
they are silent and in the first line of the message on each side. For
a diagnostic that only one server reports, the server is the same too.
For a published diagnostic without a counterpart, so are the server
and where the counterpart is missing: in the other server's editor,
among the interactive diagnostics, or in the server's editor. The
positions of the differences may differ, since they move as parts of
the document are removed. For the liveness oracle, the fuzzer's
watchdog stopped both executions at the same kind of step, such as
waiting after an LSP edit or observing the cold server. Two crashes
are the same when neither names a server, or when both name the same
server and both file workers exited before the server reported the
document's header as processed, or both after.

The candidates first remove edits, then runs of children of a node
with at least four children, then single nodes. The children that
contain the nodes that the edits change stay, and the runs before and
after them are removed whole or by halves. A very large document thus
loses most of its top-level blocks in a few shrink steps.

Before shrinking, the fuzzer executes the failing fuzz run once more.
When every oracle approves it, the output says "did not reproduce".
When it fails in another way, the output says "reproduced as another
failure". In both cases, the fuzz run isn't shrunk. When every oracle
approves it, `shrunk.txt` is the only shrunk file that is written.
When it fails in another way, that failure is written to `shrunk.txt`,
`shrunk-failure.json`, the `shrunk-state-` files and the
`shrunk-stderr-` files. Since neither case writes `shrunk.json`,
`run.json` is the saved run to replay. A failure that doesn't
reproduce can depend on the language server's timing.

The `replay` command executes a saved run again and prints its
failure, if it fails. With `--verbose`, it also prints each step of
the execution. With `--out <dir>`, it also writes `failure.txt`,
`failure.json` and the text files to `<dir>`, as `run` does. A saved
run or edit script whose configuration, delay or hover seed doesn't
decode is refused with the decoder's message. In the configuration,
`intermediateStates` is one of `"none"`, `"typo"` and `"all"`. The
`shrink` command shrinks a saved run further and writes the result to
`<out>/shrunk/`, replacing what an earlier shrink wrote there. It
refuses a file that is in `<out>/shrunk/`:

```
lake exe verso-internal-fuzz replay <out>/seed-<n>/shrunk.json
lake exe verso-internal-fuzz shrink <out>/seed-<n>/shrunk.json
```

## What the Oracles Catch

- **Semantic.** The semantic oracle catches a result of incremental
  elaboration that differs from a cold elaboration of the same text.
  It compares eight LSP features in this order:
    1. diagnostics
    2. published diagnostics
    3. document symbols
    4. folding ranges
    5. hovers
    6. proof states in proofs
    7. go to definition and highlights at the uses of links and
       footnotes, after each edit sequence
    8. semantic tokens.

    The fuzzer sends its requests at positions (hovers, proof states,
    go to definition and highlights), also those of the language
    server checks, no faster than an editor would, since Lean's
    handlers for a document take time in proportion to the document
    and run to their end: between the sends of two such requests to a
    server, it waits at least 200 ms for each million bytes of the
    document (`--request-interval-per-mb`), counted from send to send.

    The diagnostics are the server's interactive diagnostics, which
    the infoview shows. A diagnostic's range, severity, message and
    whether the server marks it as silent are compared. A parse error
    that starts in the code of a `lean` block is compared by its start
    and severity only: its message is that of Lean's parser
    (`expected …` or `unexpected …; expected …`) and its severity is
    error. After an edit that leaves a command's syntax unchanged,
    Lean keeps the command's parse error from before the edit, with
    the message and end of the old text, even when the token after the
    error has changed. The same happens in a plain Lean file. In a
    comparison of the published diagnostics between the two servers,
    such a parse error is compared in the same way. The published
    diagnostics are those that an editor shows. The fuzzer derives
    them from the server's `textDocument/publishDiagnostics`
    notifications: an incremental notification adds its diagnostics to
    those shown, and any other replaces them. In each server, the
    published diagnostics are compared with the interactive ones by
    range, severity, silence and message, with any text in place of a
    goal and `(trace)` in place of a trace. The published diagnostics
    of the two servers are compared too.

    The times in the messages of the trace class `Elab.Verso.blocks`
    are left out of the compared diagnostics. Of the messages of the
    trace class `Elab.Verso.leanCode`, only the ranges of the commands
    are compared. A goal in a diagnostic, such as an unsolved goal, is
    compared as the infoview shows it: its case name, its hypotheses
    and its target. The semantic oracle also compares the intermediate
    states described under "Fuzz Runs".

    Through the diagnostics, the semantic oracle also compares the
    document's value. Generated documents import the module
    `VersoGen.Fuzz.ValueDigest`. The fuzzer starts both servers with
    its option `verso.valueDigest`, and its linter then reports a
    digest of the value of each top-level block's definition at the
    block, and a digest of the document's constant at the end of the
    document, as informational messages. A digest covers the
    definition's type and value and, at any depth, the types and
    values of the constants of the document's module that they refer
    to, such as the definitions of a block's children. It leaves out
    the names of these constants, of bound variables and of universe
    parameters. The messages of a block whose value differs from the
    cold elaboration's are reported as a difference at that block,
    with the first line `value digest of the top-level block`. The
    document's value contains the highlighting of its Lean code, with
    the code's messages. The document's digest is therefore compared
    only when the parse errors of Lean code are the same in both
    servers, with their messages and ends, since Lean can keep a parse
    error from before an edit, as described above. The servers don't
    set `trace.Elab.reuse`, whose messages in Lean code differ between
    the two servers.

    The proof state at a position in a proof consists of all the goals
    there. It is requested with `$/lean/plainGoal`, which gives each
    goal's case name, hypotheses and target as text, as an editor
    without the infoview shows them. Proof states are requested in the
    theorems and examples of `lean` code blocks: at the end of the
    line with `by` or just after `by`, and at the start and end of
    each tactic. In an intermediate state, they are requested at the
    positions before the edit sequence, moved by the LSP edits sent so
    far, except those in the range of an LSP edit or at its ends. When
    there are more such positions than `--proof-states` (eight by
    default), the hover seed chooses among them.

- **Reuse.** The reuse oracle catches a top-level block that is
  elaborated again even though it should be reused. For each top-level
  block that it elaborates, the re-elaborating server reports a
  message of the trace class `Elab.Verso.blocks` with the block's
  range and the time of the elaboration. A message that is new after
  an edit sequence shows that its block was elaborated again. The
  _edit position_ is the first position that the edit sequence
  changed. The oracle requires the server to reuse every top-level
  block that ends before the edit position. When the sequence has more
  than one LSP edit, the last top-level block that starts before the
  edit position is left out, since an intermediate state can join that
  block to the text after it. When the fuzz run waits for diagnostics
  between LSP edits, the reuse oracle also checks each LSP edit. After
  an LSP edit, the server must reuse every top-level block that ends
  before the edit's first changed position, except the last block that
  starts before that position.

    In a `lean` code block, the oracle catches a Lean command or
    tactic that is elaborated again even though Lean should reuse it.
    Each time the server elaborates a `lean` block, it reports a
    message of the trace class `Elab.Verso.leanCode`. The message
    gives each command's text range and whether Lean reused the
    command from the block's previous elaboration. For the first
    command that Lean elaborated again, it also gives each tactic's
    range and whether Lean reused it. Lean reuses a command when its
    text is unchanged, from its start to the next command's start, and
    so is all text before it. A change in the whitespace or comments
    after a command therefore elaborates that command again. After a
    parse error, a command's syntax can reach past the next command's
    start, and its text then goes on to the end of its syntax. The
    oracle requires every command whose text ends before the edit
    position. It requires them only when the server gives the code
    block its previous elaboration: when the block is a top-level
    block, or a child that follows the children that the oracle
    requires of its parent. The edit must also leave the block's
    opening line unchanged. In the first command that Lean elaborates
    again, the oracle requires the tactics that end before the edit
    position. Such a tactic may be inside a bullet or a `have` that
    contains the edit position, but not inside another tactic that
    does. Tactics from the first error in the command on aren't
    required, since Lean doesn't keep the result of a tactic that
    throws. A parse error starts where the token before it ends, so
    the tactic that ends there isn't required either: before the edit,
    its syntax may have gone on. Tactics are required only after an
    edit sequence of one LSP edit, after each LSP edit when the fuzz
    run waits for diagnostics, and after a sequence that it waited
    between. After a sequence that it didn't wait between, commands
    are required when every state keeps the code block's opening line
    and closing fence.

    In a top-level directive with extraction, the oracle catches a
    piece of extracted syntax or a step that is elaborated again even
    though it should be reused. Each piece and step reports a message
    of the trace class `Elab.Verso.extraction` with its place in the
    order of elaboration, its range (the directive's opening line for
    a step) and the time of its elaboration. The oracle requires the
    pieces and steps along the order of elaboration up to the first
    piece or step whose range doesn't end before the edit position, as
    long as each keeps its place and range in every state after the
    edit and the directive's top-level block has no parse error in any
    state. The directive's body reuses its children only when every
    piece and step was reused, so the oracle requires the body's
    children only then. These requirements apply in the same cases as
    the tactics'.

- **Language server.** The language server oracle catches responses to
  LSP requests that are wrong for the document. It runs the _language
  server checks_ of `VersoGen` against the surface document after each
  edit sequence. These cover document symbols, folding ranges, go to
  definition and highlights at links and footnotes, hovers, semantic
  tokens, and the proof states in the proofs of `lean` code blocks.
  The generator states the proof state at each position where it
  requests one. A generated theorem's hypotheses are its binders, the
  variables that it introduces and the results of its `have`s. After
  `constructor`, it has a goal for each case, and a bullet focuses on
  the first of them. Some edits break a proof, with a failing closing
  tactic, a misspelled hypothesis or a removed last step, and others
  repair it. Some generated proofs are broken from the start. In a
  broken proof, the generator states the proof states only before the
  first step with an error. Blocks with `+error` contain a broken
  proof from the start. The checks ignore diagnostics.
- **Liveness.** The liveness oracle catches a server that doesn't
  answer within the time limit. It fails when the fuzzer's watchdog
  stops an execution, or when a server doesn't finish its shutdown
  within the time limit. Such a stop kills the servers' file workers
  too. When a file worker had exited before the stop, the failure is a
  crash instead.
- **Stall.** The stall oracle catches a state that the re-elaborating
  server finishes much later than a cold elaboration of the same text
  gets through the same part of the document. For each state that the
  semantic oracle compares, it takes the re-elaborating server's
  duration, from the moment the fuzzer sends the LSP edit that gives
  the state to the arrival of the server's progress notification that
  says that the state is processed. The cold elaboration's _rest_ is
  the time from its first progress notification that has reached the
  top-level block that contains the first change, to its notification
  that the text is processed. When no top-level block starts before
  the change, the rest starts after the document's header, so that it
  doesn't include the imports. A notification has reached a line when
  each of its processing ranges ends before the line or starts on it
  or after, so that work on earlier blocks that runs on its own, such
  as a proof, doesn't count, and at least one range starts on it or
  after. A state doesn't get a verdict when the cold elaboration has
  no such notification or finishes before its suspension ends; the
  line of each fuzz run gives the number of such states. The two
  durations start together, as described under "Fuzz Runs", so that
  both servers work under the same load. The oracle fails when the
  re-elaborating server's duration exceeds twice the rest plus 500 ms.
  The rule is `isStall` in `VersoGen.Fuzz.Oracle`. A failure's report
  gives both durations, the whole cold elaboration's duration and the
  re-elaborating server's processing ranges at about ten times during
  its wait. `--no-stall-check` switches the oracle off, and
  `--durations <file>` appends both durations of each compared state
  to a file as a line of JSON.
- **Early requests.** The early request oracle catches a response to a
  request that the server sends while it elaborates a state and that
  disagrees with the response once the state is processed. The hover
  seed chooses about half of the edit sequences. Right after the last
  LSP edit of such a sequence, the fuzzer sends the requests that it
  makes to compare a state without waiting for the responses, with the
  intervals described under the semantic oracle, and then waits for
  the state's diagnostics and for every response. When the state is
  processed, the semantic oracle makes the same requests again. An
  early response agrees with the later one when it is an error for a
  modified content or a cancelled request. Otherwise, the responses
  for document symbols, folding ranges, hovers and proof states must
  be equal. The server answers a request for semantic tokens with the
  tokens of the commands that it has elaborated, so an early response
  agrees when its data is a prefix of the later data. At links and
  footnotes, Verso answers go to definition and highlights from the
  part of the document that is elaborated so far: an early response's
  highlights must be among the later ones, and its go to definition
  must be empty or equal to the later one. A request that doesn't get
  a response within the time limit fails the liveness oracle.
  `--no-early-requests` switches the early requests off.

## What the Fuzzer Doesn't Catch

- With a fixed delay, only the state at the end of each edit sequence
  is compared, except in edit sequences that make typos.
- The stall oracle times only the compared states. The opening of the
  base document isn't timed.
- Requests are sent early only right after the last LSP edit of an
  edit sequence, not between the LSP edits of a sequence.
- The document's value is compared through digests of its constants'
  values, not through their compiled code. A top-level block without a
  definition, such as a header, is covered only by the document's
  digest. Lean doesn't run linters on a command with a parse error, so
  a top-level block with a parse error has no digest, and neither does
  the document when its last block has one. The document's digest
  isn't compared in a state where the parse errors of Lean code differ
  between the servers.
- Hovers are compared only at a sample of word starts, at most eight
  by default. Proof states are compared only in generated theorems and
  examples.
- A tactic that leaves the metavariable context unchanged, such as
  `sleep`, counts as reused when the tactic before it is. The trace
  record recognizes a reused tactic by its metavariable context.
- After an edit sequence that the fuzzer didn't wait between, a
  command's trace record says only whether Lean reused it from the
  last elaboration. A command elaborated again in an unobserved
  intermediate state goes unnoticed.
- No generated edit inserts a reference to a link definition or a
  footnote together with a new definition for it. `VersoGen` makes
  that kind of edit only when it constructs a base document.
- The language server's timing isn't determined by the seed. With a
  fixed delay, the re-elaborating server can reach other intermediate
  states in another execution. A failure that depends on timing may
  therefore not reproduce.

## Other Uses

Generated documents and edits have found corner cases of Verso's
parser, and the fuzzer's parts can test more than incremental
elaboration:

- the generator, which builds surface documents from a genre profile
  (`VersoGen.Doc`, `VersoGen.Genre`);
- edit scripts, whose edits are cut into LSP edits by splitting
  strategies (`VersoGen.Edit`, `VersoGen.TextEdit`);
- the execution, which sends the edits to the re-elaborating server
  and elaborates the compared texts in the cold server
  (`VersoGen.Fuzz.Execute`);
- the oracles (`VersoGen.Fuzz.Oracle`);
- the shrinker, which keeps a candidate that fails in the same way
  (`VersoGen.Fuzz.Shrink`).

A new check is a new oracle: a case of `Failure`, a check in
`ExecState.applyOracles`, and a case of `Failure.sameAs`, so that the
shrinker can shrink its failures. Covering more syntax takes a new
genre profile or a new kind of edit. Comparing other things, such as
two toolchains, takes a different pair of servers in the execution,
such as one server of each toolchain. Tied to incremental elaboration
are the pair of a re-elaborating and a cold server, the reuse oracle,
which reads the trace classes `Elab.Verso.blocks` and
`Elab.Verso.leanCode`, and the delays between LSP edits.
