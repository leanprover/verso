# MathJax

MathJax 4.1.3 (https://www.mathjax.org/, Apache License 2.0, see `mathjax/LICENSE`).

Each directory below is an npm package exactly as published:

- `mathjax`: MathJax itself, from the npm package `mathjax`.
- `mathjax-newcm-font`, `mathjax-stix2-font` and `mathjax-schola-font`: MathJax's math fonts, from
  the npm packages `@mathjax/mathjax-newcm-font`, `@mathjax/mathjax-stix2-font` and
  `@mathjax/mathjax-schola-font`.

The lakefile's `versoData` target copies the files that pages use to Verso's data directory when Lake
builds Verso: all of `mathjax`, each font's HTML output data (`chtml.js` and `chtml`), and the
fonts' licenses. `Verso.Output.Html.writeMathJax` writes them to a site from there.

To update to a new release, replace each directory with the contents of the `package` directory in
the package's tarball, without changing anything. A package's tarball for version `V` is at
`https://registry.npmjs.org/NAME/-/BASENAME-V.tgz`, where `BASENAME` is the package name without its
scope, for example `https://registry.npmjs.org/@mathjax/mathjax-stix2-font/-/mathjax-stix2-font-4.1.3.tgz`.
Use the same version for all four packages. Then change the version at the top of this file.

The fonts are MathJax's renamed versions of these fonts. The font packages don't include the fonts'
licenses, which are in `licenses`:

- New Computer Modern Math, (C) 2019-2021 Antonis Tsolomitis, under the GUST Font License
  (`licenses/GUST-FONT-LICENSE.txt`).
- STIX Two Math, Copyright 2001-2021 The STIX Fonts Project Authors
  (https://github.com/stipub/stixfonts), under the SIL Open Font License 1.1
  (`licenses/STIX-OFL.txt`).
- TeX Gyre Schola Math, Copyright 2014 B. Jackowski, P. Strzelczyk and P. Pianowski (on behalf of
  TeX users groups), under the GUST Font License (`licenses/GUST-FONT-LICENSE.txt`).
