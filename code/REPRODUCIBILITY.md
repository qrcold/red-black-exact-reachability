# Reproduce the Lean proofs

Use the code directory in a fresh extraction and install [elan](https://lean-lang.org/install/manual/) and Python 3.9+. The pinned compiler is Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`, with Lake `5.0.0-src+293d5d0`. The proof build uses the standard library supplied with the [toolchain](https://github.com/leanprover/lean4/releases/tag/v4.34.0).

```sh
elan toolchain install leanprover/lean4:v4.34.0
python3 tools/verify_archive.py
python3 tools/reproduce.py --cold
```

The cold-run script requires a fresh copy with no `.lake` directory. It checks source hashes before and after execution and records tool versions, exit codes, theorem statements, axiom dependencies and declaration counts in `verification/local-run/`. Run it with `--output path` to choose a fresh output directory elsewhere.

The Lean and supplemental checks can also be run directly:

```sh
lake build
lake env lean Audit.lean
lake env lean tools/CheckAxioms.lean
lake env lean tools/CheckEnvironment.lean
python3 tools/check_supplement.py
```

The main declarations are `RedBlackRat.Construction.reachableAll` (Theorem 4.5) and `RedBlackRat.Construction.reachableAll_quantitative_history` (Theorem 5.6). The latter supplies one witness whose program and run determine all six quantitative values. The peak inequalities assume a nonempty target. The full environment check enumerates public, private and generated declarations. The expected main-theorem axioms are `propext`, `Classical.choice`, and `Quot.sound`. For definitions, premises and paper correspondences see the [theorem map](THEOREM_MAP.md) and [core correspondence](CORE_CORRESPONDENCE.md).
