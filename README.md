# Affirmative Resolution of Conjectures 3.18 and 4.1 on Generalized Petersen Graphs

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) · [LaTeX Source](NOTE.tex)

This repository contains a complete, self-contained mathematical note and kernel-verified Lean 4 formalization resolving Conjectures 3.18 and 4.1 of Ignacio García-Marco and Kolja Knauer, *"Beyond symmetry in generalized Petersen graphs"*, *Journal of Algebraic Combinatorics* **59**(2) (2024), 331–357 (`doi:10.1007/s10801-023-01282-y`; `arXiv:2202.06785`).

## Contents

- [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) — complete self-contained proof note
- [`GarciaMarcoKnauer/Statement.lean`](GarciaMarcoKnauer/Statement.lean) — Lean 4 problem statements
- [`GarciaMarcoKnauer/Proof.lean`](GarciaMarcoKnauer/Proof.lean) — Lean 4 proofs (`leanprover/lean4:v4.33.1`, zero `sorry`)
- [`scripts/verify_generalized_petersen.py`](scripts/verify_generalized_petersen.py) — standalone verification script

## Reproducing the Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
lake env leanchecker GarciaMarcoKnauer
python3 scripts/verify_generalized_petersen.py
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)). Contact: `vhlinhle@gmail.com`.
