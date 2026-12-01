/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module

import Errata
import Verso.Output.Html.Nesting
public meta import Verso.Output.Html
public meta import Verso.Output.Html.Nesting

namespace Verso.Tests.HtmlNesting

open Lean (Html)
open Verso.Output.Html

def repaired (html : Html) : String :=
  (repairNesting html).render

/- A link inside a link -/

#test_guard repaired html%{
  <a href="/docs/Nat"><code class="hl lean">Nat.<a class="token" href="/docs/Nat.add" id="use">add</a></code></a>
} ==
  "<a href=\"/docs/Nat\"><code class=\"hl lean\">Nat.<span data-verso-former=\"a\" class=\"token\" data-verso-former-a-href=\"/docs/Nat.add\" id=\"use\">add</span></code></a>"

#test_guard repaired html%{
  <a href="/1">one<a href="/2">two<a href="/3">three</a></a></a>
} ==
  "<a href=\"/1\">one<span data-verso-former=\"a\" data-verso-former-a-href=\"/2\">two<span data-verso-former=\"a\" data-verso-former-a-href=\"/3\">three</span></span></a>"

/- Blocks inside a paragraph -/

#test_guard repaired html%{
  <p>Run:<pre class="hl lean block">example := 1</pre>Then:<ul><li>Read</li></ul></p>
} ==
  "<p>Run:<span data-verso-former=\"pre\" class=\"hl lean block\">example := 1</span>Then:<span data-verso-former=\"ul\"><span data-verso-former=\"li\">Read</span></span></p>"

#test_guard repaired html%{
  <p><table class="tabular"><tr><td colspan="2">cell</td></tr></table></p>
} ==
  "<p><span data-verso-former=\"table\" class=\"tabular\"><span data-verso-former=\"tr\"><span data-verso-former=\"td\" data-verso-former-td-colspan=\"2\">cell</span></span></span></p>"

#test_guard repaired html%{
  <p><button type="button"><div class="icon">Copy</div></button></p>
} ==
  "<p><button type=\"button\"><div class=\"icon\">Copy</div></button></p>"

/- Rows and cells outside of their tables -/

#test_guard repaired html%{
  <table><tbody><td>cell</td></tbody></table>
} ==
  "<table><tbody><td>cell</td></tbody></table>"

#test_guard repaired html%{
  <tr><td>cell</td></tr>
} ==
  "<tr><td>cell</td></tr>"

#test_guard repaired html%{
  <div><tr><td>cell</td></tr></div>
} ==
  "<div><span data-verso-former=\"tr\"><span data-verso-former=\"td\">cell</span></span></div>"

/- Buttons and forms -/

#test_guard repaired html%{
  <button type="button" class="toggle">Show<button type="submit" name="more">more</button></button>
} ==
  "<button type=\"button\" class=\"toggle\">Show<span data-verso-former=\"button\" data-verso-former-button-type=\"submit\" data-verso-former-button-name=\"more\">more</span></button>"

#test_guard repaired html%{
  <form action="/search"><div><form action="/filter" id="filter"><input name="q"/></form></div></form>
} ==
  "<form action=\"/search\"><div><div data-verso-former=\"form\" data-verso-former-form-action=\"/filter\" id=\"filter\"><input name=\"q\"/></div></div></form>"

#test_guard repaired html%{
  <form><p><form>inner</form></p></form>
} ==
  "<form><p><span data-verso-former=\"form\">inner</span></p></form>"

#test_guard repaired html%{
  <form><template><form action="/a"><div><form action="/b">inner</form></div></form></template></form>
} ==
  "<form><template><form action=\"/a\"><div><form action=\"/b\">inner</form></div></form></template></form>"

/- Scopes -/

#test_guard repaired html%{
  <a href="/outer"><table><tr><td><a href="/inner">cell</a></td></tr></table></a>
} ==
  "<a href=\"/outer\"><table><tr><td><a href=\"/inner\">cell</a></td></tr></table></a>"

#test_guard repaired html%{
  <a href="/outer"><svg viewBox="0 0 1 1"><a href="/inner"><text>label</text></a></svg></a>
} ==
  "<a href=\"/outer\"><svg viewBox=\"0 0 1 1\"><a href=\"/inner\"><text>label</text></a></svg></a>"

/- Well-nested HTML -/

#test_guard repaired html%{
  <main>
    <section>
      <h2>Title</h2>
      <p><a href="/x"><code>code</code></a><button type="button">button</button></p>
      <ul><li><p>Item</p><pre>code</pre></li></ul>
      <table><thead><tr><th>A</th></tr></thead><tbody><tr><td><p>B</p></td></tr></tbody></table>
      <form><label>Name<input name="n"/></label></form>
    </section>
  </main>
} ==
  "<main><section><h2>Title</h2><p><a href=\"/x\"><code>code</code></a><button type=\"button\">button</button></p><ul><li><p>Item</p><pre>code</pre></li></ul><table><thead><tr><th>A</th></tr></thead><tbody><tr><td><p>B</p></td></tr></tbody></table><form><label>Name<input name=\"n\"/></label></form></section></main>"
