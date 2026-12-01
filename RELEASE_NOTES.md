# Exact Reachability of Red–Black Search Trees v0.1.0

This release accompanies Yifei He's 48-page manuscript *Exact Reachability of Red–Black Search Trees by CLRS Insertions and Deletions*, dated 2026-10-31. It includes the manuscript PDF and its complete LaTeX source, the Lean formalization of exact and simultaneous quantitative reachability, and an independent Python witness generator.

- The Lean sources and build configuration reproduce the Git blobs from snapshot `1ac15ae14c16c89a4056dda54af9564b921ea0d2`. The theorem map identifies Theorems 4.5 and 5.6 and the construction lemmas.
- The Python generator accepts exact rational keys and replays each witness from empty, checking the complete colored target tree. The supplied three-node and seven-node examples take 5 and 19 operations, respectively.
- The release was checked by a clean TeX build, a cold Lean 4.34.0 build and axiom audit, and the Python examples and finite experiments.

Download `red-black-exact-reachability-v0.1.0.zip` and its `.sha256` file to verify the complete package. The tagged repository includes the build commands, theorem map and citation metadata.

The software is available under Apache-2.0 as specified in `LICENSING.md`. The manuscript PDF, LaTeX sources and original figures are available for download with copyright reserved under `paper/COPYRIGHT.md`.

The software is archived separately under the Zenodo version DOI [`10.5281/zenodo.24706935`](https://doi.org/10.5281/zenodo.24706935). The DOI resolves after the Zenodo deposit is published.
