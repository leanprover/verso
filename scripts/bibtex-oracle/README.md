# BibTeX oracle

This directory holds a differential test of `VersoStem.BibTeX` against BibTeX itself. The driver
runs the `bibtex` binary on each corpus set with a generated style that dumps what BibTeX read,
loads the same files with `VersoStem.BibTeX`, and reports every difference.

The oracle runs on a developer machine. CI doesn't run it.

## Requirements

- TeX Live, for `bibtex` and `kpsewhich`
- `curl`, for the corpus files that are downloaded

## Running

From the root of the repository:

```
lake run versoMain scripts/bibtex-oracle/Oracle.lean
```

The driver prints one line per corpus set and exits with a nonzero code when a set differs.
Arguments after the file name select corpus sets: a set runs when one of its file names contains
one of the arguments.

```
lake run versoMain scripts/bibtex-oracle/Oracle.lean xampl tugboat
```

## Corpus

`corpus.txt` lists one corpus set per line, as a comma-separated list of files that load together.
A later file of a set sees the `@string` definitions of the earlier ones. A file is one of:

- a path in the repository,
- the name of a file that `kpsewhich` finds in the TeX Live installation,
- an `https` URL, which the driver downloads once into `work/downloads/`.

The files in `corpus/` are stress tests that were written for the oracle: `errors.bib` collects
syntax errors and recovery, and `names.bib` collects unusual names.

## What the driver does

For each corpus set, the driver:

1. Copies the files into `work/set-N/` as `f0.bib`, `f1.bib`, and so on.
2. Scans the files for every identifier that follows `@` and every identifier that precedes `=`.
   These are supersets of the entry types and field names.
3. Writes `dump.bst`, a style that declares all those fields, defines a function for every type,
   and writes one framed record per entry: key, type, every field that isn't missing, and the
   `format.name$` parts of each name in `author` and `editor`. The style also writes `preamble$`.
4. Writes `oracle.aux` with `\citation{*}` and runs `bibtex` with `max_print_line` at its maximum.
5. Converts BibTeX's output to `oracle.json` and counts the reader's errors and warnings in
   `oracle.blg`.
6. Loads the files with `Database.ofFiles`, writes `verso.json` and `verso-messages.txt`, and
   compares.

The comparison covers the preamble, the number and order of entries, keys, types, field values
after macro expansion and `crossref` inheritance, the split of names into tokens of the first, von,
last and jr parts, and the number of errors and of warnings.

A file that isn't valid UTF-8 is read as Latin-1 on both sides.

## What the oracle can't observe

BibTeX exposes a database only through a style, so some of what the parser produces doesn't have
a counterpart in the dump:

- the order of the fields of an entry,
- the value of a duplicate field that BibTeX discards,
- `@string` definitions, apart from their effect on field values,
- field values before `crossref` inheritance,
- a field whose name is also an entry type, a built-in function or a month macro in the same
  corpus set, because the style can't declare it,
- the character that separates two tokens of a name part (space, `~` or `-`).

Name comparisons skip names that contain non-ASCII characters. BibTeX tests letter case on bytes,
and `VersoStem.BibTeX` tests it on Unicode letters, so the von part of such a name can differ on
purpose.

BibTeX breaks output lines that are longer than 19999 characters. The driver joins lines that were
broken at a space. A value that long without a space makes the driver report an unexpected line.
