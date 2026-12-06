# Verso: An Authoring Tool for Lean

If this is your first time looking at Verso, please see
[the project's website](https://verso.lean-lang.org) for an
introduction.

Writing about Lean takes many forms, including but not limited to:

- Instructional books such as
  [Theorem Proving in Lean](https://lean-lang.org/theorem_proving_in_lean4/),
  [Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/),
  and
  [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/index.html)
- Software documentation, such as the Lean users' manual
- In-source API documentation that is both displayed in IDEs and
  included in larger documents
- Descriptions of formalization efforts that connect the formal
  artifact to mathematical text and guide the formalization, such as
  those made with Blueprint
- Web sites and blog posts
- Research papers in mathematics and computer science that use Lean
  formalizations in some essential way

Each of these genres needs different tool support than the others, and
many different ways of writing about Lean have come into existence,
including LeanInk, customizations to mdbook and Sphinx, bespoke Python
document management scripts, and doc-gen. But many of these tools
share overlapping concerns: most want to include accurately
highlighted Lean source code, include links to official descriptions
of Lean features, and have internal hyperlinking.

Verso is a collection of libraries for representing documents in Lean
paired with an alternative concrete syntax that allows them to be
written in something very much like Markdown. Documents written in
Verso can make full use of the Lean metaprogramming API to create
arbitrary new features, and these features can be made portable
between genres. The goals of the project are:

- Be a pleasant tool with which it is enjoyable to write
- Solid IDE support
- Support all of the above genres, with the ability for users to add
  their own genres
- Empower users to conveniently add their own features to the
  documentation language
- Enable but not require extensions to be usable in multiple genres

Verso's design is primarily inspired by
[Scribble](https://docs.racket-lang.org/scribble/index.html) and
[Sphinx](https://www.sphinx-doc.org/en/master/).

## Getting Started

### Examples

The [`verso-templates`](https://github.com/leanprover/verso-templates)
repository contains templates that can serve as a starting point for
Verso-based projects.

### Documentation

The [in-progress Verso manual](https://verso-user-manual.netlify.app)
describes the Verso markup language and partially documents the
built-in genres. Today, Verso is usable for running a website and blog
and for writing long-form technical documentation, such as the
[Lean language reference](https://lean-lang.org/doc/reference/latest/).

## Branches and Tags

The workflow described in this section helps Verso development work
well with the automation surrounding Lean releases. These procedures
make it easier to coordinate PRs across many repositories.

When a Lean release is created, a corresponding tag for the compatible
version of Verso is also created. For example, the `v4.19.0` tag
should be used for projects that are built in Lean 4.19.0.

Development occurs on `main`, which targets the latest release or
release candidate of Lean. In practice, `main` almost always targets a
release candidate.

Adaptation to upcoming Lean versions happens in
[`downstream-lean4`](https://github.com/leanprover/downstream-lean4),
which builds Verso together with other Lean packages against Lean
nightlies. Its automation maintains a _bump branch_ in this
repository, named `bump/v4.X.0`, that holds the changes that make
Verso build with Lean 4.X.0. `main` is repeatedly merged into the bump
branch. When the first release candidate of Lean 4.X.0 is created, the
bump branch is squash-merged onto `main` together with the toolchain
update. The
[`downstream-lean4` README](https://github.com/leanprover/downstream-lean4#readme)
describes the process, including how adaptations reach package
repositories, in detail.

Unless you're developing a feature that depends on the latest Lean
nightlies, please target `main` with your pull requests. If your
feature relies on nightlies, please target the latest bump branch.

## Contributions

The project is currently undergoing change at a rapid pace. If you'd
like to contribute, please get in touch with David Thrane Christiansen
and discuss your plans ahead of time, as there is not presently much
extra time to onboard and supervise new contributors. This may change
as the project matures.

However, one goal of the project is that users should be able to
implement their own extensions without needing to modify the Verso
libraries. If you've attempted to implement your desired feature as an
extension and run into a limitation, please open an issue so we can
try to make the system more extensible.

## Adding a Release Note

Significant pull requests should describe their changes in the Verso
manual's release notes. CI will check that this has been done. To skip
the check, add a `No-Changelog` line in the PR description, like this:

```
No-Changelog: trivial typo fix
```

To add an entry, create a module for it under
[`doc/UsersGuide/Releases/Entries/`](doc/UsersGuide/Releases/Entries/),
similar to this one:

```lean
module

public import UsersGuide.Releases.Entry

open Verso.Genre Manual InlineLean UsersGuide.Releases

set_option linter.verso.manual.headerTags false

release_note
  version := ⟨4, 34, 0⟩
  breaking := false
  tag := "feat-serve"
  prs := [876]

#doc (Manual) "Development Server" =>

Added a development server for previewing generated HTML locally.
```

Every entry module declares a `release_note` alongside its `#doc` to
associate extra metadata with the description. The entry's tag is
given by `release_note`, so the header tag linter is switched off.

The version should be the one currently under development. When
`lean-toolchain` names a stable release, that release is already
tagged and the next minor version is under development. Otherwise, the
version number reported by Lean itself is the one under development.
CI checks this, so a pull request that was initially written before a
release and lands afterwards is told which version to name.

The tag is the entry's permanent name. If needed, an entry can be
linked to using
`{ref "the-tag" (domain := UsersGuide.Releases.entry)}[...]`.

Set `breaking := true` for breaking changes. Breaking changes are
called out in the release's list of changes.

`prs` lists the pull requests that made the change. These numbers are
automatically included in the changelog and should be omitted from the
prose.

The **first paragraph** is the entry's summary in the list of changes
for that version, shown in a bulleted list. **Anything after** it
becomes a section of its own, headed by the entry's title.

Add a `public import` for the new module to
`doc/UsersGuide/Releases/Entries.lean`. An entry file that nothing
imports is not built and does not reach the manual.

## Building Documentation

To generate the Verso documentation for Verso itself, run
`generate.sh`.

### Customization of Manual Genre HTML

The title of the book being written in the manual genre can be
displayed either at the top of the screen or in the table of contents,
depending on screen width. Books with long titles may wish to add a
threshold at which the title moves to the table of contents using the
following CSS:

```css
/* Move the title from the header to the toc when there is not enough room. */
@media screen and (max-width: 1200px) {
    .toc-title {
        display: block;
    }

    .header-title {
        display: none;
    }
}
```

Vary the value `1200px` until there's space for the title. This CSS
should be saved in a served static file and added to the `extraCss`
field in the `config` parameter to `manualMain`.

## Highlighted Lean Code in Verso

Because Lean's parser is extensible, regular-expression-based syntax
highlighting is incapable of accurately identifying keywords or other
tokens. Verso includes libraries that can be used to include
accurately highlighted Lean code in documents, with support for
generating HTML with rich annotations. In particular, tactic proofs
are annotated with their proof states, so the proof can be understood
without having to open the file in a full Lean environment.

The user interface used to implement the display of proof states is
inspired by the excellent
[Alectryon](https://github.com/cpitclaudel/alectryon) by
[Clément Pit-Claudel](https://pit-claudel.fr/clement/).

## Cross-Document Cross-References

**Experimental**

In genres that support it, Verso allows linking to other Verso
documents based on _semantic_ information about what is being linked
to, rather than specific URLs. For example, it's possible to link to
"the documentation for `Monad`" rather than
`https://example.com/docs/lib/#Monad`. To support this, Verso emits a
cross-referencing database that describes the available link targets.

Documented information is organized into _domains_, which are
essentially namespaces. Documents may define whatever domains they
like, and some are provided with Verso. For instance, domains might be
"compiler options" or "constant names" or "syntax categories", but
they might also be "chapters and sections", "technical terminology",
or topics specific to a given document such as "biographies of
historical mathematicians".

Domains contain _objects_, which are identified by a _canonical name_.
For constants, the canonical name is their fully-qualified name in the
environment, while for technical terminology, it's a normalized form
of the term with plural markers removed. Objects may additionally have
arbitrary metadata associated with them, such as the titles of
sections or their position in a table of contents.

Some Verso genres that produce HTML emit a file `xref.json` in the
root of the site. These are the genres that support incoming
cross-references. In a verso project, a site that should be linked to
is referred to as a _remote_, by analogy to Git remotes.

To link to other Verso documents, do the following:

1.  Create a configuration file that describes the remotes to be used
    (see later in this section for an example). It should be called
    `verso-sources.json` and be in the same directory as the
    `lean-toolchain` file.
2.  Run `lake exe verso sync` to download a local mirror of the
    remote's cross-reference information.
3.  Use the configured name for the remote in the `ref` role to link
    to it, e.g.
    `{ref "canonicalName" (remote := "lean-reference")}[link text]`

Each remote has an update frequency. When building a document, if the
remote is configured to be updated automatically and hasn't been
updated in the specified duration, its cross-references are fetched.
`verso sync` always updates remotes.

When the structure of a remote document changes, but the documented
objects are still present, then rebuilding the current document is
sufficient to fix all broken links. If two documents depend on each
other, then this process may need to be run on both. If documented
objects are removed, then it is an error.

Downloaded remote information is stored in `.verso` in the project
root. The file `verso-xref.json` contains the local copy of each
remote's cross-reference database, while `verso-xref-manifest.json`
tracks when each was updated.

Configuration files are presently JSON, but the plan is to move them
to TOML. While JSON does not support comments, this example file
includes them for explanation:

```json
{
    "version": 0, // Version specifier for the configuration file format
    // Configured remotes. Keys are their internal names, used by the author.
    "sources": {
        "manual": {
            // The root of the source. xref.json should be here, and all
            // links will be relative to this:
            "root": "https://lean-lang.org/doc/reference/latest/",
            // How often should it be updated?
            // * "manual" means only when running verso sync,
            // * {"days": N} means every N days
            "updateFrequency": "manual",
            // Ultra-short name shown to readers to disambiguate link texts
            // (e.g. when linking to multiple versions of the same document)
            "shortName": "latest",
            // Longer name shown to readers to explain links
            "longName": "Lean Language Reference"
        }
    }
}
```

## Rendering Lean Code

Verso includes an experimental Lean-to-HTML renderer that will convert
Lean code to HTML. This HTML includes hovers, clickable "go to
definition" links, a search function, and rendered intermediate proof
states.

To use this in your project:

1. Add Verso as a package dependency.

    If you're using a `lakefile.toml` configuration, that looks like
    this:

    ```toml
    [[require]]
    name = "verso"
    git = "https://github.com/leanprover/verso.git"
    rev = "latest"
    ```

    If you're using a `lakefile.lean` configuration, that looks like
    this:

    ```lean4
    require verso from git "https://github.com/leanprover/verso.git"@"latest"
    ```

    In either case, you probably want to replace `"latest"` with the
    version of Lean you're using: if your `lean-toolchain` file
    contains `leanprover/lean4:v4.25.0`, then you should replace
    `"latest"` with `"v4.25.0"`.

2. Generate literate program data from your Lean libraries or modules
   by building their `literate` facet. For library `MyLib`, run:

    ```
    lake build MyLib:literate
    ```

    This generates files in the folder `.lake/build/literate`

3. Generate HTML from this literate program data. To put the HTML in a
   directory named `html`, run:

    ```
    lake exe verso-html .lake/build/literate html
    ```

You can preview the resulting files by running
`lake exe verso-serve html` and pointing a web browser to
http://localhost:8000/

In this output, Verso docstrings and moduledocs are rendered. Setting
`doc.verso` to `true` enables these in source files.

## Tests

The main tests can be run using `lake test`.

### EPUB Tests

To validate the EPUB fixtures, install Java, Node.js, and Python 3.
Download [EPUBCheck 5.3.0](https://github.com/w3c/epubcheck/releases/tag/v5.3.0)
and run the tests with the path to the extracted JAR:

```bash
lake test -- VersoTests --test-options -- --epubcheck-jar=/path/to/epubcheck.jar
```

### Browser Tests

Additionally, some aspects of Verso's JavaScript can be tested using
Playwright, a Python browser testing framework. These tests can be
found in the [`browser-tests`](./browser-tests) directory.

#### Browser Test Setup

To run them, first install [uv](https://github.com/astral-sh/uv) if
you don't have it. Depending on the platform, one of these commands
may do the trick:

```bash
$ curl -LsSf https://astral.sh/uv/install.sh | sh
```

```bash
$ brew install uv
```

Then, in the `browser-tests` directory, install the browser testing
engines used by Playwright:

```bash
$ cd browser-tests
$ uv run --extra test playwright install chromium firefox
```

#### Running Browser Tests

The browser tests run against Verso's own user manual. The first step
is to generate it by running `./generate.sh`.

Next, run the tests. From the project root, use this command:

```bash
$ uv run --project browser-tests --extra test pytest browser-tests -v
```

From within the `browser-tests` directory, `--project` is unnecessary:

```bash
$ cd browser-tests
$ uv run --extra test pytest . -v
```

The test runner accepts a number of parameters. The site's output
directory can be set using `--site-dir`:

```bash
$ uv run --project browser-tests --extra test pytest browser-tests --site-dir=dist -v
```

By default, the script runs a local web server, picking an available
port. If this fails, or to force a particular port for some other
reason, use the `--port` option:

```bash
$ uv run --project browser-tests --extra test pytest browser-tests --port=3000 -v
```

To use an existing server, pass `--server`:

```bash
$ uv run --project browser-tests --extra test pytest browser-tests --server-url=http://localhost:4000 -v
```

To use only one browser engine, pass `-k`:

```bash
$ uv run --project browser-tests --extra test pytest browser-tests -v -k "chromium"
```

## Formatting

Commits to the main branch will reformat all eligible files (HTML,
CSS, JavaScript, and Markdown) with [Prettier](https://prettier.io/).
There are Prettier extensions for
[VS Code](https://marketplace.visualstudio.com/items?itemName=prettier.prettier-vscode)
and for
[VSCodium](https://open-vsx.org/extension/prettier/prettier-vscode)
that you can use to format your PRs, and if you have `npm` installed
then you can format code from the command line with

```
npx prettier --write .
```

It is also possible to run the
[Prettier GitHub action](https://github.com/leanprover/verso/actions/workflows/format.yml)
to format code for an branch without having Prettier installed; the
action will run prettier and commit the formatted results.

## Deployment Infrastructure

TL;DR: push a tag of the form `vX.Y.Z` onto the commit that should be
released as the manual for that version, and the rest is automatic.

Deployment happens in GitHub Actions, in response to certain tags
being pushed. Because the latest version of the GH action file will
always be used, and we want to be able to mutate tags to re-deploy old
manual versions (e.g. to update CSS for consistent look and feel while
keeping content version-accurate), the steps of the workflow that
might change are captured in scripts that are versioned along with the
code.

The files are:

- `deploy/prep.sh` is used to set up the build, installing OS-level
  dependencies.

- `deploy/build.sh` is used to build the executable that generates the
  manual.

- `deploy/generate.sh` builds the manual, saving it in
  `_out/html-multi` and packaging release assets.

- `deploy/release.py` puts the generated HTML in the right place on a
  new commit on the `deploy` branch.

- `deploy/release_utils.py` contains shared utilities used by both
  Python scripts (version parsing, version comparison, git helpers).

Everything above is what needs to happen specifically to the single
version of the documentation that is being updated in the course of
the deploy. There is one further step, which is computing the desired
state of the final `postdeploy` branch from the state in the `deploy`
branch. This is done by the script `overlay.py`, which is triggered by
pushes to `deploy`, and therefore runs at branch `main` rather than at
the tag being pushed.

- `deploy/overlay.py` processes `deploy` → `postdeploy`.

### Deployment Overview

The goal is to have versioned snapshots of the user's guide, with a
structure like:

- `https://verso.lean-lang.org/doc/latest/` — latest version
- `https://verso.lean-lang.org/doc/stable/` — latest stable version
- `https://verso.lean-lang.org/doc/4.29.0/` — guide for v4.29.0
- `https://verso.lean-lang.org/doc/4.29.0-rc1/` — guide for
  v4.29.0-rc1

and so forth. The root URL shows an index of all available versions.

Orphan branches `deploy` and `postdeploy` contain the versioned
content. For example, the `deploy` branch might contain:

- `/4.29.0-rc1/` — built HTML for 4.29.0-rc1
- `/4.29.0/` — built HTML for 4.29.0
- `/4.28.0/` — built HTML for 4.28.0
- `/latest/` — copy of `/4.29.0/` (the most recent version)
- `/stable/` — copy of `/4.29.0/` (the most recent non-RC version)
- `/index.html` — root page listing all versions

The `latest` and `stable` directories are full copies rather than
symlinks because Netlify deployment doesn't support symlinks.

The `release.py` script is responsible for updating this structure. It
takes the generated HTML directory, the version number, the commit
SHA, and the deployment branch name as arguments, and then does the
following:

1. It copies the HTML to the branch (deleting an existing directory
   first if needed).
2. It stamps every HTML file with a comment containing the source
   commit SHA and a UTC timestamp.
3. It updates the `latest` directory to be a copy of the most recent
   version, with all numbered releases being considered more recent
   than any nightly and real releases being more recent than their
   RCs.
4. It updates the `stable` directory to be a copy of the most recent
   non-RC version.
5. It generates a root `index.html` listing all available versions.
6. It commits the changes to the deployment branch, then switches back
   to the original branch.

A successful push to `deploy` triggers a GH action that runs the
`overlay.py` script, which creates commits to `postdeploy` (based on
`deploy`). These commits include all desired overlays.

A successful push to `postdeploy` triggers a GH Action which publishes
the content to Netlify.

We might have named the two branches `predeploy` and `deploy`, but
chose instead `deploy` and `postdeploy` so that we could leave
unchanged any older tags that have workflows emitting commits to
`deploy`.

### Overlays

The script `overlay.py` computes `postdeploy` from `deploy` any time
`deploy` changes. Its purpose is to add metadata or make in-place
changes to deployed content that is best thought of as a unified
overlay on top of the data that exists at the historical version tags.

Currently-applied overlays:

- **`noindex` meta tag**: Added to every HTML file in every version
  directory _except_ `latest/`. This prevents search engines from
  indexing old versions.
- **Canonical URL**: Added to every HTML file, pointing to the
  corresponding page under `latest/`. This tells search engines where
  the authoritative version lives.

Examples of additional overlays we might add in the future:

- global CSS changes across all versions, for consistency
- banners appended to sufficiently old versions describing how they
  are deprecated and unsupported

Interactions between overlays created by `overlay.py` and manual
versions should be carefully considered to ensure
backwards-compatibility.

An overlay that simply injects a `<div>` inside old versions is
relatively safe, because the document being injected into doesn't need
to know about the injection. However, if a document depends rigidly on
the presence of data created by the overlay mechanism, a problem could
occur if the overlay changes to not produce that data in the future.

Therefore we can be careful on both sides:

- overlays should, ideally, as time goes on, only monotonically
  produce more data, e.g. it should only add fields to injected
  javascript values and avoid changing the contract of existing
  fields.
- documents should, ideally, fail gracefully if injected data they
  expect to exist is missing

### Local Testing

To test `overlay.py` locally before pushing, do the following.

- Ensure the deployment branches exist locally.
- You'll probably want to do

```
git fetch
git checkout deploy
git reset --hard remotes/upstream/deploy
git checkout postdeploy
git reset --hard remotes/upstream/postdeploy
```

- From the repository checkout directory, on branch `main`, from a
  clean working directory (i.e. make sure to commit any changes you've
  made) run

```shell
python3 -B deploy/overlay.py . deploy postdeploy
```

- Inspect whatever `postdeploy` results you're interested in, e.g.

```
git show postdeploy:4.29.0-rc1/index.html
# Expect to see <meta name="robots" content="noindex">
```

```
git show postdeploy:latest/index.html
# Expect to *not* see <meta name="robots" content="noindex">
```

## Licenses

Verso is licensed under the Apache license - please see the file
[LICENSE](./LICENSE) for details.

Verso additionally includes third-party software made available under
the MIT license. These components, and their copyright and licensing
information, are in the [vendored-js](./vendored-js/) directory.
