# The 19-State Rotation Theorem

*Exact Flip Distance to a Family of Associahedron Faces in Linear Time*

**Enes Unal** · Preprint version 1.0.0 · 22 December 2026

[![DOI 10.5281/zenodo.25531790](https://zenodo.org/badge/DOI/10.5281/zenodo.25531790.svg)](https://doi.org/10.5281/zenodo.25531790)
[![Verify](https://github.com/enesunal/19states/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/enesunal/19states/actions/workflows/verify.yml)

[Interactive article](https://enesunal.github.io/19states/) · [Preprint](https://zenodo.org/records/25531790) · [PDF](https://zenodo.org/records/25531790/files/19-State-Rotation-Theorem.pdf) · [Lean proofs](docs/Formalization.md) · [Reproduce](docs/Reproduction.md) · [Cite](#citation)

How many rotations does an ordered binary tree need to group each maximal
run of marked leaves into a subtree? We compute the exact minimum in
linear time. In a convex polygon, the equivalent problem is to reach
**any** triangulation containing specified diagonals whose closed intervals
in the vertex order induced by a fixed root side are pairwise disjoint.

| What the evaluator must do | Minimum states |
| --- | ---: |
| Compute distance and recover both boundary marks | **19** |
| Compute distance alone | **17** |
| Compute distance when synchronized branch exchanges also cost one move | **No finite bound** |

These minima apply to additive evaluators on contracted trees. Each join
uses only its children's states to choose a state and a charge. It cannot
inspect the accumulated charges. Every endpoint-recovering evaluator
with fewer than 19 states fails on some tree of at most 12 terminals.
This cutoff is sharp.

[![A 24-leaf tree displaying all 19 labels, with a minimum of 30 rotations](docs/preview.png)](https://enesunal.github.io/19states/)

[Open the walkthrough](https://enesunal.github.io/19states/#demo) to replay
the 30 turns. The [standalone article](index.html) also works offline.
Its 24-leaf size search is a separate computation.

## Verify the proofs

Install the toolchain in [lean-toolchain](lean-toolchain), then run these
commands from the repository root.

```sh
lake build
lake env lean Verify.lean
lake env leanchecker Rotation
```

The [Lean 4.37.1 development](Rotation.lean) uses only the standard library.
[Verify.lean](Verify.lean) checks examples and audits the axioms of 30 declarations.
The kernel replay checks the compiled library. Lean covers the tree distance
and state bounds. The [paper](preprint/main.tex) proves the polygon
interpretation and the linear-time bound.

For the independent finite checks, run `python3 preprint/reproduce.py`.
The [reproduction guide](docs/Reproduction.md) also covers the interactive
evaluator, PDF and standalone proof archives.

## Citation

Enes Unal. *The 19-State Rotation Theorem: Exact Flip Distance to a Family
of Associahedron Faces in Linear Time*. Preprint, version 1.0.0, 2026.
[doi:10.5281/zenodo.25531790](https://doi.org/10.5281/zenodo.25531790).

[BibTeX](docs/citation.bib) · [Citation file](CITATION.cff)

## License

[MIT](LICENSE) covers the Lean development, scripts and interactive code.
[CC BY 4.0](preprint/LICENSE.txt) covers the manuscript, article text and
original illustrations.

## Use of generative AI

OpenAI Codex assisted with developing and testing the rotation evaluator,
exploring proof arguments and counterexamples, writing Lean 4 proofs and
Python verification code, and drafting and revising the manuscript. Codex
also assisted with the literature search and the interactive illustrations.

The Lean kernel checked the formalized tree results, and the Python checker
reproduced the finite calculations. The geometric correspondence and
running-time analysis are arguments in the manuscript.
