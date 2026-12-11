# Affirmative Resolution of Conjectures 3.18 and 4.1 on Generalized Petersen Graphs

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2202.06785](https://arxiv.org/abs/2202.06785)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

In *Journal of Algebraic Combinatorics* 59 (2024), García-Marco and Knauer (arXiv:2202.06785) conjectured that the generalized Petersen graph $G(n,k)$ ($0 < k < n/2$) is a monoid graph $\Cay(M,C)$ with $|C| = 2$ if and only if $(n,k) \in \{(5,2), (10,3)\}$, $k^2 \equiv 1 \pmod n$, or $k^2 \equiv \pm k \pmod n$ (Conjecture 3.18), and that the image of any endomorphism of a non-bipartite generalized Petersen graph is a retract (Conjecture 4.1). We prove both conjectures in the affirmative: for Conjecture 4.1 we classify all proper endomorphism images of non-bipartite $G(n,k)$ via parity and Chinese remainder walk bounds and construct explicit modular retractions onto each, and for Conjecture 3.18 we unconditionally rule out the remaining open branch Lemma 3.17(e).

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module.
- **Versions.** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- **Size.** 3 Lean modules (7,104 lines total).

## What is proved

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel build | PASS — verified with `lake build` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=3 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_generalized_petersen.py`](scripts/verify_generalized_petersen.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install python-sat`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.33.1` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Python 3.10+:** Install required packages: `pip install python-sat`.

```bash
git clone https://github.com/linh-math-proofs/garcia-marco-knauer-generalized-petersen
cd garcia-marco-knauer-generalized-petersen
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
python3 -m pip install python-sat
python3 scripts/verify_generalized_petersen.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`GarciaMarcoKnauer/Proof.lean`](GarciaMarcoKnauer/Proof.lean), [`GarciaMarcoKnauer/Statement.lean`](GarciaMarcoKnauer/Statement.lean), [`GarciaMarcoKnauer.lean`](GarciaMarcoKnauer.lean) | Supporting Lean 4 proof modules |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_generalized_petersen.py`](scripts/verify_generalized_petersen.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.33.1` kernel;
- Mathlib (`0df444a360ea`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_garcia_marco_knauer_generalized_petersen,
  author       = {Linh V. H. Le},
  title        = {Affirmative Resolution of Conjectures 3.18 and 4.1 on Generalized Petersen Graphs},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/garcia-marco-knauer-generalized-petersen}
}
```
