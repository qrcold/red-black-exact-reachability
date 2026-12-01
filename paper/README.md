# Paper

[Exact Reachability of Red–Black Search Trees by CLRS Insertions and Deletions](main.pdf), Yifei He, Zhejiang University. This directory contains the 48-page English manuscript dated 2026-10-31 and all 25 inputs from the author-attributed arXiv-format source ZIP.

From this directory, with TeX Live 2025 and its standard packages installed, run:

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
bibtex main
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

For a clean build, copy the 25 source inputs into an empty directory before running the commands. The PDF has 48 pages, with Theorem 4.5 on p. 33, Theorem 5.6 on p. 41, and Section 6 starting on p. 42. PDF generation timestamps can affect the byte hash. The distributed PDF and source files are identified individually in [paper-reference.json](../code/provenance/paper-reference.json).

The manuscript files in this directory are available with copyright reserved. See the [copyright notice](COPYRIGHT.md).
