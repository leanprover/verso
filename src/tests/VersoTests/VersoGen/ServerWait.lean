/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import all VersoGen.Server.Basic

set_option doc.verso true

/-!
Tests of how the language server client waits on a server. A wait counts the gaps between the steps
of its timer in full, but it counts a long gap, such as one during which the machine slept, as at
most {name}`VersoGen.Server.pollStepCap` milliseconds. A failure means that a wait in progress fails
when a machine wakes up, that a slow machine's waits last longer than their limits, or that a wait
doesn't end when its action does. The last test checks the platforms that the client refuses to
start servers on.
-/

open Errata VersoGen.Server

namespace Verso.Tests.VersoGen.ServerWait

/--
A wait counts the time between two steps of its timer in full when it is at most
{name}`pollStepCap`, and counts a longer time, such as a sleep of the machine, as
{name}`pollStepCap`.
-/
@[test]
def pollSteps : Test := do
  assertBEq 260 (countPollStep 10 250)
  assertBEq (10 + pollStepCap) (countPollStep 10 pollStepCap)
  assertBEq (10 + pollStepCap) (countPollStep 10 (10 * 60 * 1000))

/--
Tests that a wait returns as soon as its action finishes: 200 waits on actions that finish at once
take far less than the 10 ms each of a wait that polls.
-/
@[test]
def waitEndsWithAction : Test := do
  let start ← IO.monoMsNow
  for _ in 0...200 do
    discard <| finishesWithin 60000 (pure ())
  let elapsed := (← IO.monoMsNow) - start
  assertTrue (elapsed < 1000) s!"200 waits took {elapsed} ms"

/-- Tests that a wait on an action that doesn't finish gives up after its limit. -/
@[test]
def waitStopsAtLimit : Test := do
  let start ← IO.monoMsNow
  assertTrue (← finishesWithin 100 (IO.sleep 5000)).isNone "the action doesn't finish in time"
  let elapsed := (← IO.monoMsNow) - start
  assertTrue (100 ≤ elapsed && elapsed < 2000) s!"the wait took {elapsed} ms"

/-- Language servers can't be run on Windows, and the reason says so, but they can run elsewhere. -/
@[test]
def refusesWindows : Test := do
  assertBEq none (unsupportedPlatform? false)
  let some reason := unsupportedPlatform? true | failHere "language servers are refused on Windows"
  assertContains "doesn't run on Windows" reason
