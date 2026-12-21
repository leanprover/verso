import VersoManual
import VersoStem.LengthSyntax

open Lean Verso Doc Elab ArgParse Verso.Genre Manual Verso.Stem

structure LenArg where
  width : Length

instance : FromArgs LenArg DocElabM where
  fromArgs := LenArg.mk <$> .positional `width .length

@[role]
def showLength : RoleExpanderOf LenArg
  | {width}, _ => ``(Verso.Doc.Inline.text $(quote (toString (repr width))))

example : Length := length%(0.9textwidth - 1cm)
                                --^ sync
                             --^ textDocument/hover

#doc (Manual) "Lengths" =>
A {showLength "0.5linewidth - 2 \u0070t"}[].
                   --^ textDocument/hover
                                   --^ textDocument/hover
              --^ textDocument/hover
