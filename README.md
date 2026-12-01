# Exact Reachability of Red–Black Search Trees

Given a finite, legal red–black search tree with prescribed rational keys, colors and ordered children, can standard bottom-up CLRS updates build that exact tree from empty? The construction uses auxiliary insertions and deletions for local recoloring, then uses a one-node prune–restore induction to build the target. One witnessing program satisfies a quadratic update bound and linear node and temporary-node peaks at complete-update boundaries.

The 48-page manuscript by Yifei He gives the mathematical proofs and Algorithm 2. The theorem map locates Theorem 4.5 (exact reachability), Theorem 5.6 (simultaneous quantitative reachability) and the local construction results. [Paper](paper/main.pdf) · [Theorem map](code/THEOREM_MAP.md)

## Generate and replay a witness

From the repository root, use Python 3.9 or later with assertions enabled. The script uses only the standard library.

```sh
python3 code/independent_clrs_check.py witness code/examples/three-black.json
python3 code/independent_clrs_check.py witness code/examples/seven-black.json
python3 code/independent_clrs_check.py audit
```

A target is JSON. Use `null` for NIL and `[color, key, left, right]` for a node. Use `"B"` and `"R"` for colors. Keys are JSON integers or quoted exact fractions such as `"-10/7"`. Pass `-` in place of the input file to read from standard input.

The three-node example inserts `1/3`, `100/17`, `-10/7` and `217/34`, then deletes `217/34`. The script validates the input, replays the selected sequence from empty, checks the complete final tree and prints the operations and metrics as JSON. The finite `audit` command exercises 1,395 legal colored targets through 12 nodes and larger local configurations. The Python implementation handles the zero- or one-child deletion subcase used by the construction. [Examples](code/examples/)

## Verify in Lean

Install elan and run the following from a fresh checkout or extraction.

```sh
cd code
elan toolchain install leanprover/lean4:v4.34.0
python3 tools/verify_archive.py
python3 tools/reproduce.py --cold
```

Lean uses its bundled libraries. Both main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The cold run checks the proofs, records the declarations and axiom dependencies, and verifies the supplementary three-node example. [Reproduction instructions](code/REPRODUCIBILITY.md)

## Build and cite

The manuscript builds with TeX Live 2025, pdfLaTeX and BibTeX. Cite the manuscript dated 2026-10-31 for the mathematical results. Cite the software release `v0.1.0` using its [Zenodo version DOI](https://doi.org/10.5281/zenodo.24706935). [Paper build instructions](paper/README.md) · [Citation metadata](CITATION.cff) · [Source provenance](code/PROVENANCE.md)

## License

Apache-2.0 covers the Lean and Python software, verification tools, build configuration and original program examples identified in the license scope. The manuscript PDF, LaTeX sources and original figures are available for download with copyright reserved. [License scope](LICENSING.md) · [Manuscript copyright](paper/COPYRIGHT.md)
