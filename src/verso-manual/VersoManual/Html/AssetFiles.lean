/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Lean.Data.Json.FromToJson
public import Std.Data.HashMap
public import Std.Data.HashSet
public import VersoManual.Html.CssFile
public import VersoManual.Html.DataFile
public import VersoManual.Html.JsFile

set_option doc.verso true

namespace Verso.Genre.Manual
open Lean Std

/--
A type of named file used in HTML assets.

When two asset files have the same filename, the page uses the greater one according to
{name}`AssetFile.compareFiles`.
-/
public class AssetFile (α : Type) where
  /-- The file's name in the output. -/
  filename : α → String
  /--
  Compares two files by the size of their contents, then by their contents in lexicographic order,
  then by their other fields.
  -/
  compareFiles : α → α → Ordering

/-- Compares two byte arrays in lexicographic order. -/
public def ByteArray.compareLex (xs ys : ByteArray) : Ordering := Id.run do
  for h : i in 0...(min xs.size ys.size) do
    let c := compare xs[i] ys[i]
    if c != .eq then return c
  return compare xs.size ys.size

public instance : AssetFile JsFile where
  filename f := f.filename
  compareFiles f g :=
    compare f.contents.js.utf8ByteSize g.contents.js.utf8ByteSize
      |>.then (compare f.contents.js g.contents.js)
      |>.then (compare f g)

public instance : AssetFile CssFile where
  filename f := f.filename
  compareFiles f g :=
    compare f.contents.css.utf8ByteSize g.contents.css.utf8ByteSize
      |>.then (compare f.contents.css g.contents.css)
      |>.then (compare f.filename g.filename)

public instance : AssetFile DataFile where
  filename f := f.filename
  compareFiles f g :=
    compare f.contents.size g.contents.size
      |>.then (ByteArray.compareLex f.contents g.contents)
      |>.then (compare f.filename g.filename)

/--
Files for a page, with at most one file for each filename.

Adding a file whose filename is already present keeps the greater of the two files, according to
{name}`AssetFile.compareFiles`. Iteration order is unspecified.
-/
public structure AssetFiles (α : Type) where
  private ofMap ::
  private byName : HashMap String α

namespace AssetFiles

variable {α : Type}

/-- The collection with no files. -/
public def empty : AssetFiles α := ⟨{}⟩

public instance : EmptyCollection (AssetFiles α) := ⟨empty⟩

public instance : Inhabited (AssetFiles α) := ⟨empty⟩

variable [AssetFile α]

/--
Adds a file. If a file with the same filename is present, the greater of the two files according to
{name}`AssetFile.compareFiles` is kept.
-/
public def insert (files : AssetFiles α) (file : α) : AssetFiles α :=
  let name := AssetFile.filename file
  match files.byName[name]? with
  | some other =>
    if AssetFile.compareFiles file other == .gt then ⟨files.byName.insert name file⟩ else files
  | none => ⟨files.byName.insert name file⟩

public instance : Singleton α (AssetFiles α) := ⟨fun f => empty.insert f⟩

public instance : Insert α (AssetFiles α) := ⟨fun f fs => fs.insert f⟩

/-- Adds all elements of a collection of files. -/
public def insertMany {ρ : Type} [ForIn Id ρ α] (files : AssetFiles α) (more : ρ) : AssetFiles α :=
  Id.run do
    let mut files := files
    for f in more do
      files := files.insert f
    return files

/-- The collection of the files in an array. -/
public def ofArray (files : Array α) : AssetFiles α := empty.insertMany files

/-- The collection of the files in a list. -/
public def ofList (files : List α) : AssetFiles α := empty.insertMany files

/-- Combines two collections, keeping the greater file for each filename. -/
public def union (files more : AssetFiles α) : AssetFiles α := files.insertMany more.byName.values

public instance : Union (AssetFiles α) := ⟨union⟩

end AssetFiles

namespace AssetFiles

variable {α : Type}

/-- The file with the given filename, if any. -/
public def get? (files : AssetFiles α) (filename : String) : Option α := files.byName[filename]?

/-- The files, in an unspecified order. -/
public def toArray (files : AssetFiles α) : Array α := files.byName.valuesArray

/-- The files, in an unspecified order. -/
public def toList (files : AssetFiles α) : List α := files.byName.values

/-- The number of files. -/
public def size (files : AssetFiles α) : Nat := files.byName.size

/-- Whether there are no files. -/
public def isEmpty (files : AssetFiles α) : Bool := files.byName.isEmpty

/-- Whether the collection contains exactly this file. -/
public def contains [BEq α] (files : AssetFiles α) (file : α) [AssetFile α] : Bool :=
  files.byName[AssetFile.filename file]? == some file

/-- Combines the files, in an unspecified order. -/
public def fold {β : Type} (files : AssetFiles α) (f : β → α → β) (init : β) : β :=
  files.byName.fold (fun acc _ v => f acc v) init

/-- Whether every file satisfies a predicate. -/
public def all (files : AssetFiles α) (p : α → Bool) : Bool := files.byName.all fun _ v => p v

/-- Whether some file satisfies a predicate. -/
public def any (files : AssetFiles α) (p : α → Bool) : Bool := files.byName.any fun _ v => p v

/-- Runs a loop over the files, in an unspecified order. -/
@[inline]
public def forIn {m : Type u → Type v} {β : Type u} [Monad m] (files : AssetFiles α) (init : β)
    (f : α → β → m (ForInStep β)) : m β :=
  files.byName.forIn (fun _ v acc => f v acc) init

public instance {m : Type u → Type v} [Monad m] : ForIn m (AssetFiles α) α where
  forIn := AssetFiles.forIn

/-- Two collections are equal when they have the same filenames with equal files. -/
public instance [BEq α] : BEq (AssetFiles α) where
  beq xs ys := private
    xs.size == ys.size && xs.byName.all fun name v => ys.byName[name]? == some v

public instance [Hashable α] : Hashable (AssetFiles α) where
  hash files := files.fold (fun h f => h + hash f) 7

public instance [Repr α] : Repr (AssetFiles α) where
  reprPrec files _ := "Verso.Genre.Manual.AssetFiles.ofList " ++ repr files.toList

public instance [ToJson α] : ToJson (AssetFiles α) where
  toJson files := toJson files.toArray

public instance [FromJson α] [AssetFile α] : FromJson (AssetFiles α) where
  fromJson? v := ofArray <$> fromJson? v
