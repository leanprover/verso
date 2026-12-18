/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Lean.Data.Json.FromToJson
public import Std.Data.TreeMap
public import Std.Data.TreeSet
public import VersoManual.Html.AssetProvenance
public import VersoManual.Html.CssFile
public import VersoManual.Html.DataFile
public import VersoManual.Html.JsFile

set_option doc.verso true

namespace Verso.Genre.Manual
open Lean Std

/-- A type of file that has a filename in the output. -/
public class AssetFile (α : Type) where
  /-- The file's name in the output. -/
  filename : α → String

public instance : AssetFile JsFile := ⟨(·.filename)⟩

public instance : AssetFile CssFile := ⟨(·.filename)⟩

public instance : AssetFile DataFile := ⟨(·.filename)⟩

/--
Files for a page, indexed by their filenames.

Each file is stored with it's _provenance_: the names of the declarations that added it. If multiple
user extensions add assets with clashing filenames, they're all tracked along with their provenance
to enable a good error message.
-/
public structure AssetFiles (α : Type) [Ord α] where
  private ofMap ::
  private byName : TreeMap String (TreeMap α (TreeSet String))

namespace AssetFiles

variable {α : Type} [Ord α]

/-- The collection with no files. -/
public def empty : AssetFiles α := ⟨{}⟩

public instance : EmptyCollection (AssetFiles α) := ⟨empty⟩

public instance : Inhabited (AssetFiles α) := ⟨empty⟩

variable [AssetFile α]

/-- Adds a file with a set of declarations as its provenance. -/
private def insertWith (files : AssetFiles α) (file : α) (provenance : TreeSet String) :
    AssetFiles α where
  byName :=
    files.byName.alter (AssetFile.filename file) fun fs => some <|
      (fs.getD {}).alter file fun ps => some ((ps.getD {}).insertMany provenance)

/--
Adds a file. Its provenance is the declaration that calls this function, unless one is provided.
-/
public def insert (files : AssetFiles α) (file : α)
    (provenance : String := by exact asset_provenance%) : AssetFiles α :=
  files.insertWith file {provenance}

/--
Adds all elements of a collection of files. Their provenance is the declaration that calls this
function, unless one is provided.
-/
public def insertMany {ρ : Type} [ForIn Id ρ α] (files : AssetFiles α) (more : ρ)
    (provenance : String := by exact asset_provenance%) : AssetFiles α := Id.run do
  let provenance : TreeSet String := {provenance}
  let mut files := files
  for f in more do
    files := files.insertWith f provenance
  return files

/--
The collection of the files in an array. Their provenance is the declaration that calls this
function, unless one is provided.
-/
public def ofArray (files : Array α) (provenance : String := by exact asset_provenance%) :
    AssetFiles α :=
  empty.insertMany files provenance

/--
The collection of the files in a list. Their provenance is the declaration that calls this function,
unless one is provided.
-/
public def ofList (files : List α) (provenance : String := by exact asset_provenance%) :
    AssetFiles α :=
  empty.insertMany files provenance

/--
The distinct files with each filename, each with its provenance.
-/
public def versions (files : AssetFiles α) : TreeMap String (TreeMap α (TreeSet String)) :=
  files.byName

/--
Every distinct file in the collection with its provenance, including all files that conflict, in
the order of their filenames and then of the files.
-/
public def entries (files : AssetFiles α) : Array (α × TreeSet String) :=
  files.byName.foldl (init := #[]) fun acc _ fs => fs.foldl (init := acc) fun acc f ps => acc.push (f, ps)

/-- Combines two collections, keeping the provenance of the files in both. -/
public def union (files more : AssetFiles α) : AssetFiles α :=
  more.byName.foldl (init := files) fun acc _ fs =>
    fs.foldl (init := acc) fun acc f ps => acc.insertWith f ps

public instance : Union (AssetFiles α) := ⟨union⟩

/--
The filenames that have more than one distinct file, with those files and their provenance.
-/
public def conflicts (files : AssetFiles α) : TreeMap String (TreeMap α (TreeSet String)) :=
  files.byName.filter fun _ fs => fs.size > 1

/--
The files, one for each filename, in the order of their filenames. When files conflict, the first
one in the files' order is included.
-/
public def toArray (files : AssetFiles α) : Array α :=
  files.byName.foldl (init := #[]) fun acc _ fs =>
    match fs.minKey? with
    | some f => acc.push f
    | none => acc

/-- The files, one for each filename, in the order of their filenames. -/
public def toList (files : AssetFiles α) : List α := files.toArray.toList

/--
The file with the given filename, if any. When files conflict, it is the first one in the files'
order.
-/
public def get? (files : AssetFiles α) (filename : String) : Option α :=
  files.byName[filename]?.bind (·.minKey?)

/-- The number of filenames. -/
public def size (files : AssetFiles α) : Nat := files.byName.size

/-- Whether there are no files. -/
public def isEmpty (files : AssetFiles α) : Bool := files.byName.isEmpty

/-- Whether the collection contains a file that is equal to this one. -/
public def contains (files : AssetFiles α) (file : α) : Bool :=
  files.byName[AssetFile.filename file]?.any (·.contains file)

/-- Combines the files, one for each filename, in the order of their filenames. -/
public def fold {β : Type} (files : AssetFiles α) (f : β → α → β) (init : β) : β :=
  files.toArray.foldl f init

/-- Whether every file satisfies a predicate. -/
public def all (files : AssetFiles α) (p : α → Bool) : Bool := files.toArray.all p

/-- Whether some file satisfies a predicate. -/
public def any (files : AssetFiles α) (p : α → Bool) : Bool := files.toArray.any p

/-- Runs a loop over the files, one for each filename, in the order of their filenames. -/
@[inline]
public def forIn {m : Type u → Type v} {β : Type u} [Monad m] (files : AssetFiles α) (init : β)
    (f : α → β → m (ForInStep β)) : m β :=
  ForIn.forIn files.toArray init f

public instance {m : Type u → Type v} [Monad m] : ForIn m (AssetFiles α) α where
  forIn := AssetFiles.forIn

/-- Two collections are equal when they have the same files with the same provenance. -/
public instance : BEq (AssetFiles α) where
  beq xs ys := private
    let xs := xs.entries
    let ys := ys.entries
    xs.size == ys.size && (xs.zip ys).all fun ((f, p), (g, q)) => compare f g == .eq && p.toList == q.toList

public instance [Hashable α] : Hashable (AssetFiles α) where
  hash files := private
    files.entries.foldl (fun h (f, ps) => mixHash h (mixHash (hash f) (hash ps.toList))) 7

public instance [Repr α] : Repr (AssetFiles α) where
  reprPrec files _ := private
    "Verso.Genre.Manual.AssetFiles " ++ repr (files.entries.map fun (f, ps) => (f, ps.toList))

public instance [ToJson α] : ToJson (AssetFiles α) where
  toJson files := private
    toJson <| files.entries.map fun (f, ps) => json%{"file": $f, "provenance": $ps.toArray}

public instance [FromJson α] : FromJson (AssetFiles α) where
  fromJson? v := private do
    let entries ← v.getArr?
    entries.foldlM (init := empty) fun files entry => do
      let f ← entry.getObjValAs? α "file"
      let ps ← entry.getObjValAs? (Array String) "provenance"
      return files.insertWith f (.ofArray ps)
