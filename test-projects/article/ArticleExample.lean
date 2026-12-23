/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoArticle
import Illuminate
import ArticleExample.Background
import ArticleExample.Works

open Verso.Genre Article
open Verso.Stem
open Verso.Stem.InlineLean
open ArticleExample

/-- An author who is defined once and referenced from the metadata. -/
def grace : Author where
  name := "Grace Example"
  kind := .person (orcid := some "0000-0002-1825-0097")
  email := some "grace@example.org"
  affiliation := [{
    institution := "Example University", department := some "Department of Examples",
    city := some "Eksempelby", country := some "Denmark" }]
  notes := [.corresponding, .equalContribution]

/-- An author with two affiliations, one of which is shared with {name}`grace`. -/
def ada : Author where
  name := "Ada Example"
  email := some "ada@example.org"
  url := some "https://example.org/~ada"
  affiliation := [
    { institution := "Example University", department := some "Department of Examples",
      city := some "Eksempelby", country := some "Denmark" },
    { institution := "Lighthouse Keepers' Mutual Society", city := some "Nordre Fyrtoft",
      country := some "Denmark" }]
  notes := [.equalContribution]

/-- Marks an edition with the document class that it uses. -/
def withClass (cls : String) (e : Edition) : Edition :=
  { e with properties := { e.properties with strings := e.properties.strings.insert `class cls } }

/--
An edition for each engine: LuaLaTeX under the given name, and XeLaTeX and pdfLaTeX with the engine as
a suffix.
-/
def byEngine (cls name : String) (mk : String → TeXEngine → Edition) : List Edition :=
  [("", .lualatex), ("-xelatex", .xelatex), ("-pdflatex", .pdflatex)].map fun (suffix, engine) =>
    withClass cls (mk (name ++ suffix) engine)

/-- The example's ACM CCS concepts, which its ACM editions share. -/
def exampleConcepts : List CcsConcept := [
  { id := "10011007.10011006.10011008.10011009.10011012",
    path := ["Software and its engineering", "Functional languages"],
    significance := .high }]

/--
The example's editions: the HTML edition, every template under every engine, and an anonymous ACM
submission.
-/
def exampleEditions : List Edition :=
  [.html] ++
  byEngine "article" "article" (fun name engine => .latexArticle (name := name) (options := { engine })) ++
  byEngine "amsart" "amsart" (fun name engine => .amsart (name := name) (options := { engine })) ++
  byEngine "llncs" "lncs" (fun name engine => .lncs (name := name) (options := { engine })) ++
  byEngine "acmart" "acm" (fun name engine =>
    .acmart (name := name) (options := { AcmartOptions.cameraReady with engine, ccs := exampleConcepts })) ++
  [withClass "acmart" <| .acmart (name := "acm-review")
    (options := { AcmartOptions.submission with ccs := exampleConcepts })]

/-- Natural numbers, written as in mathematics. -/
notation "ℕ" => Nat

/-- Semantic brackets for the denotation of a list of numbers, which is their sum. -/
notation:max "⟦" xs "⟧" => List.foldl (· + ·) 0 xs

/-- Addition with a subscript. -/
infixl:65 " ⊕ₙ " => Nat.add

/-- The predecessor, written as a superscript. -/
postfix:max "⁻¹" => Nat.pred

/--
The sublists of a list, which stand for the subsets of a finite set. A list of $n$ elements has $2^n$.
-/
def powerset {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let ps := powerset xs; ps ++ ps.map (x :: ·)

/-- The powerset. -/
prefix:max "𝒫" => powerset

open Illuminate in
/--
A lighthouse in the crest's colors, whose tower is the given number of diagram units tall. Every
lighthouse is equally wide, so lighthouses drawn at one scale differ only in height.
-/
def lighthouse (towerHeight : Float) : Diagram SVG :=
  let blue : Color := .rgb 0x1c 0x6d 0x8b
  let yellow : Color := .rgb 0xf4 0xc5 0x42
  let outline : Stroke := { color := blue, width := 0.5 }
  let tower :=
    PathData.empty
      |>.moveTo ⟨-6, 0⟩ |>.lineTo ⟨6, 0⟩ |>.lineTo ⟨4, towerHeight⟩ |>.lineTo ⟨-4, towerHeight⟩
      |>.close
  Diagram.vcat [
    Diagram.polygon 3 4 (fill := blue) (stroke := outline),
    Diagram.rect 6 5 (fill := yellow) (stroke := outline),
    Diagram.rect 11 1.5 (fill := blue) (stroke := outline),
    Diagram.fromPath tower (fill := Color.white) (stroke := outline),
    Diagram.rect 16 2 (fill := blue) (stroke := outline)
  ]

#doc (Article) "Writing Papers in Verso" =>

%%%
shortTitle := "Papers in Verso"
authors := [ada, grace]
keywords := ["documentation", "typesetting"]
date := some "2026-12-11"
venue := some "Proceedings of an Example Workshop"
doi := some "10.0000/example"
editions := exampleEditions
%%%

:::abstract
This paper shows how an article written in Verso becomes a paper for several venues.

Its abstract has two paragraphs, to check that both reach the output.
:::

This article checks that a paper written in the article genre elaborates.
It uses ordinary Verso markup, such as `inline code`, _emphasis_, and [links](https://lean-lang.org).
This is the {only (class := "article")}[plain LaTeX]{only (class := "amsart")}[AMS]{only (class := "llncs")}[LNCS]{only (class := "acmart")}[ACM] edition.

# Introduction
%%%
tag := "intro"
%%%

Papers have sections, and sections have subsections. The proofs are in {ref "proofs"}[the appendix].
Footnotes[^notes] and margin notes{margin}[A margin note shares the footnotes' numbering.] are both notes.

[^notes]: A footnote is a margin note on the web.

Mathematics can be inline, as in $`\sum_{i=0}^{n} i = \frac{n(n+1)}{2}`, or displayed:
$$`[\![ xs ]\!] = \sum_{x \in xs} x`

## Contributions

This section lists what the paper contributes. Its first paragraph follows a heading, so it isn't
indented.

:::paragraph
The paper contributes:

* a test of the article genre's metadata,
* a section that is included from another module, and
* an unnumbered section.

The list is in the middle of this paragraph, so the text after it continues the paragraph.
:::

This is a new paragraph, so its first line is indented.

## Lean Code

Papers about Lean {citep deMoura2015 deMoura2021}[] show Lean code, and many of them use its
mathematical library {citep mathlib2020}[]. {citet ullrich2020}[] describe how Lean's notations
are defined, and {citet ullrich2019}[] describe how its compiled code manages memory. This function
doubles its argument:

```lean
def double (n : Nat) : Nat := n + n

theorem double_eq_mul (n : Nat) : double n = 2 * n := by
  unfold double
  grind
```

The theorem {lean}`double_eq_mul` relates {lean}`double` to multiplication.
Evaluating it shows its value:

```lean (name := evalDouble)
#eval double 3
```
```leanOutput evalDouble
6
```

False claims are rejected:

```lean +error (name := wrong)
example : double 2 = 5 := by decide
```
```leanOutput wrong
Tactic `decide` proved that the proposition
  double 2 = 5
is false
```

## Unicode

Lean code is full of Unicode, and so is prose about it: for all α, β, and γ, and every n ∈ ℕ,
⟦xs⟧ ≥ 0 ∧ n ≠ n + 1, with x₁ ≤ x₂ ⇒ ¬(x₂ < x₁), f ∘ g, 𝒫 s, and ⦃implicit⦄ binders.
Names such as Søren, Ærø, Łódź, and Ἀθῆναι contain letters too.

```lean
def σ₁ : List ℕ := [1, 2, 3]

theorem all_pos : ∀ x ∈ σ₁, 0 < x ∧ x ≤ 3 := by decide

theorem and_swap (p q : Prop) : p ∧ q ↔ q ∧ p :=
  ⟨fun ⟨hp, hq⟩ ↦ ⟨hq, hp⟩, fun ⟨hq, hp⟩ ↦ ⟨hp, hq⟩⟩

def compose {α β γ : Type}
    (g : β → γ) (f : α → β) : α → γ :=
  g ∘ f

def nonzero : Type := { n : ℕ // n ≠ 0 }

theorem powerset_length :
    (𝒫 σ₁).length = 2 ^ σ₁.length := by
  decide

def pairs (n : ℕ) :
    List (Σ k : Fin (n + 1), Fin (k.val + 1)) :=
  (List.finRange (n + 1)).flatMap fun k ↦
    (List.finRange (k.val + 1)).map fun j ↦ ⟨k, j⟩

theorem «weird name» (h : ∃ m : ℕ, m ≠ 0) :
    ¬ ∀ m : ℕ, m = 0 := by
  intro h'
  obtain ⟨m, hm⟩ := h
  exact hm (h' m)
```

The sum {lean}`⟦σ₁⟧` and the theorem {lean}`all_pos` use the notations, and {lean}`(5 ⊕ₙ 3)⁻¹` has a subscript and a superscript:

```lean (name := evalSum)
#eval (⟦σ₁⟧ ⊕ₙ 3)⁻¹
#check @compose
```
```leanOutput evalSum
8
```
```leanOutput evalSum
@compose : {α β γ : Type} → (β → γ) → (α → β) → α → γ
```

Goals show inaccessible names:

```lean +error (name := goals)
example : ∀ (n : ℕ), n + 0 = n ∧ 0 < n + 1 := by
  intro
  constructor
```
```leanOutput goals
unsolved goals
case left
n✝ : ℕ
⊢ n✝ + 0 = n✝

case right
n✝ : ℕ
⊢ 0 < n✝ + 1
```

## Measurements

The Lighthouse Keepers' Mutual Society kept a ledger of lamp oil, by the number of seagulls that sat
on each lighthouse's railing at dusk. {tableRef "ledger"}[] shows its last full year.

::::numberedTable (tag := "ledger")
:::caption
Lamp oil and seagulls in the ledger's last full year.
:::

:::table +header (align := center)
*
  * Lighthouse
  * Seagulls
  * Oil (pints)
*
  * Nordre Fyrtoft
  * 12
  * 3.5
*
  * Søndre Fyrtoft
  * 7
  * 11.25
*
  * Østre Fyrtoft
  * 140
  * 0.5
:::
::::

The ledger's cover shows the Society's crest:

![A lighthouse in a circle](crest.svg)

A smaller copy of the crest marks the ledger's spine:
{image "crest.svg" (width := "0.2textwidth") (maxHeight := "2cm")}[The crest, small]

The Society's three seals, from its founding, its charter and its dissolution, appear side by side
on the ledger's last page, as {figureRef "seals"}[] shows. The {figureRef "seals"}[missing seal] is
described in words.

:::::figure (tag := "seals")
::::row (align := middle) (minScale := "0.8")
{image "crest.svg" (width := "5cm")}[The founding seal]

{image "crest.svg" (width := "2.5cm")}[The charter seal]

:::cell (width := "5cm")
The dissolution seal is lost. The ledger describes it as a crest with its lighthouse dark.
:::
::::

:::caption
The Society's seals, from its founding, its charter and its dissolution.
:::
:::::

Its two stamps, for counting gulls and for counting gallons, share the ledger's margin:

::::row (align := bottom) (gap := "0.5cm")
{image "crest.svg" (width := "0.3linewidth")}[The gull stamp]

{image "crest.svg" (width := "0.15linewidth")}[The gallon stamp]
::::

The keeper's own mark spans the foot of each page:

::::row (align := top) +scaleUp
{image "crest.svg" (width := "2cm")}[The keeper's mark]

:::cell (width := "4cm")
The mark appears beside every entry that the keeper checked in person.
:::
::::

The ledger's flyleaf carries two bookplates, shown at their actual sizes in
{figureRef "bookplates"}[]. A third bookplate, {figureRef "torn-plate"}[], survives only as a note.

:::::multifigure (tag := "bookplates") (align := middle)
::::caption
The bookplates on the ledger's flyleaf.
::::

::::subfigure (tag := "first-plate")
:::caption
The first keeper's bookplate.
:::

{image "crest.svg" (width := "3cm")}[The first keeper's bookplate]
::::

::::subfigure (tag := "second-plate")
:::caption
The second keeper's bookplate.
:::

{image "crest.svg" (width := "2cm")}[The second keeper's bookplate]
::::

::::subfigure (tag := "torn-plate") (width := "4cm")
:::caption
The torn-out bookplate.
:::

The third bookplate was torn out. A pencil note says that it showed the Society's motto.
::::
:::::

The Society kept two lighthouses, whose towers {figureRef "towers"}[] draws to one scale, enlarged
to fill the line. {figureRef "nordre"}[] is the taller of the two.

:::::multifigure (tag := "towers") (align := bottom) +scaleUp
::::caption
The Society's two towers, drawn to one scale.
::::

::::subfigure (tag := "nordre")
:::caption
Nordre Fyrtoft.
:::

```diagram (alt := "The taller lighthouse, Nordre Fyrtoft") (unit := "1.2mm")
lighthouse 20
```
::::

::::subfigure (tag := "sondre")
:::caption
Søndre Fyrtoft.
:::

```diagram (alt := "The shorter lighthouse, Søndre Fyrtoft") (unit := "1.2mm")
lighthouse 12
```
::::
:::::

Each entry in the ledger was copied out by hand in a fixed form:

```
lighthouse: Nordre Fyrtoft
seagulls:   12
oil:        3.5 pints
```

The ledger's claim that the lamps stayed lit was never checked:

```lean (name := lampLit)
theorem lamps_lit : True := sorry
```
```leanOutput lampLit
declaration uses `sorry`
```

{include 1 ArticleExample.Background}

# Acknowledgments
%%%
number := false
only := { flags := [(`anonymous, false)] }
%%%

The authors thank the example reviewers, and the Lighthouse Keepers' Mutual Society for access to
its archive and its collection of seagull diagrams.

This work was supported by a grant from the Foundation for Uncertain Research, which asked that its
contribution not be mentioned and then asked why it hadn't been.

# Proofs
%%%
tag := "proofs"
appendix := true
%%%

The proofs are left to the reader. The reader, in turn, has left them to a graduate student, who
has left them in a drawer.

The drawer was last opened in 2019. Its contents at that time were recorded as: one proof of the
doubling theorem, written on a napkin; two pencils; and a sandwich of uncertain age. The napkin has
since been lost, but the sandwich is believed to be stable.

A reconstruction of the napkin proof follows from the definition of {lean}`double`, a strong cup of
tea, and a second strong cup of tea. Attempts to formalize the tea have so far failed.

The remaining results are proved by analogy with the lighthouse logbooks {citep logbooks}[].
Each result is stated in a rhyming couplet, and the proof is accepted if the couplet scans.
Reviewers who object to this method are invited to propose a rhyme for "lighthouse".

Further proofs are available on request, by post, from an address that will be provided once the
graduate student has been located.
