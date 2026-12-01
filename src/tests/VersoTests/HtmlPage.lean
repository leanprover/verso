/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Verso.Output.Html.Hoist
import Verso.Output.Html.Page
public meta import Verso.Output.Html
public meta import Verso.Output.Html.Hoist
public meta import Verso.Output.Html.Page

namespace Verso.Tests.HtmlPage

open Lean (Html)
open Verso.Output.Html

def note : Html := Hoist.hoist "margin" html%{<span>note</span>}

def page : Html := html%{
  <html>
    <head><base href="./"/></head>
    <body>
      <a href="/a"><a href="/b">b</a></a>
      <table>{note}</table>
    </body>
  </html>
}

def finalized (contentSecurityPolicy : Option ContentSecurityPolicy.Config := none)
    (relativizeLinks : Option Verso.Multi.Path := some #[]) (hoist repairNesting : Bool := true) :
    Option String :=
  (finalizePage contentSecurityPolicy page relativizeLinks hoist repairNesting).toOption.map (·.render)

/- Every pass -/

#test_guard finalized (some {}) ==
  some "<html><head><meta http-equiv=\"Content-Security-Policy\" content=\"script-src 'self'; base-uri 'self'\"/><base href=\"./\"/></head><body><a href=\"a\"><span data-verso-former=\"a\" data-verso-former-a-href=\"b\">b</span></a><span data-verso-hoisted=\"before\">note</span><table></table></body></html>"

/- Each pass disabled in turn -/

#test_guard finalized ==
  some "<html><head><base href=\"./\"/></head><body><a href=\"a\"><span data-verso-former=\"a\" data-verso-former-a-href=\"b\">b</span></a><span data-verso-hoisted=\"before\">note</span><table></table></body></html>"

#test_guard finalized (relativizeLinks := some #["x", "y"]) ==
  some "<html><head><base href=\"./\"/></head><body><a href=\"../../a\"><span data-verso-former=\"a\" data-verso-former-a-href=\"../../b\">b</span></a><span data-verso-hoisted=\"before\">note</span><table></table></body></html>"

#test_guard finalized (relativizeLinks := none) ==
  some "<html><head><base href=\"./\"/></head><body><a href=\"/a\"><span data-verso-former=\"a\" data-verso-former-a-href=\"/b\">b</span></a><span data-verso-hoisted=\"before\">note</span><table></table></body></html>"

#test_guard finalized (hoist := false) ==
  some "<html><head><base href=\"./\"/></head><body><a href=\"a\"><span data-verso-former=\"a\" data-verso-former-a-href=\"b\">b</span></a><table><span data-verso-hoist=\"margin\">note</span></table></body></html>"

#test_guard finalized (repairNesting := false) ==
  some "<html><head><base href=\"./\"/></head><body><a href=\"a\"><a href=\"b\">b</a></a><span data-verso-hoisted=\"before\">note</span><table></table></body></html>"
