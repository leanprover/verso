import Verso

/-!
Go to definition from a link's label right after an edit answers with the label's definition. Before
the edit, the name of the role `siteRole` was at the request's position. An answer with the role's
declaration would mean that the answer came from the language server's references of the previous
text.

Go to definition from the role's name answers with the role's declaration, before the edit and after
it.
-/

open Verso Doc Elab

@[role]
def siteRole : RoleExpanderOf Unit
  | (), _ => ``(Inline.text "site")

#doc (.none) "Edits" =>

[site]: https://example.com

A {siteRole}[x] and more.
--^ sync
    --^ textDocument/definition
--^ waitForILeans
--^ change: "{siteRole}[x]" "[z][site]"
    --^ textDocument/definition

Another {siteRole}[y].
--^ sync
        --^ textDocument/definition
