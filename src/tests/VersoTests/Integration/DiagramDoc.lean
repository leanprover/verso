/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Verso
public import VersoManual
public import Illuminate
public meta import Verso
public meta import VersoManual
public meta import Illuminate
public section
namespace Verso.Integration.DiagramDoc

open Verso Genre Manual
open Verso.Stem (middle)

#docs (Manual) doc "Diagrams in the Manual genre" :=
:::::::

%%%
authors := ["Harry Q. Bovik"]
%%%

A standalone diagram:

```diagram (alt := "A rectangle") (cssWidth := "10em") (texWidth := "10em")
Illuminate.Diagram.rect 30 20 (fill := Illuminate.Color.white)
```

A pair of diagrams at one scale, composed inside a row:

:::row (align := middle)
```diagram (alt := "A square") (unit := "0.5mm")
Illuminate.Diagram.rect 20 20 (fill := Illuminate.Color.white)
```

```diagram (alt := "The word hi") (unit := "0.5mm")
Illuminate.Diagram.text "hi" {}
```
:::

:::::::
