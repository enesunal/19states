# Reproducing the 19-State Rotation Theorem

[Overview](../README.md) · [Formalization guide](Formalization.md) · [Preprint](https://doi.org/10.5281/zenodo.25531790)

Run commands from the repository root unless a step names another directory.
The proofs and the manuscript checker can be run independently.

## Lean proofs

Use Lean 4.37.1 with Lake. [lean-toolchain](../lean-toolchain) pins the
version. There are no external Lean packages.

```sh
lake build
lake env lean Verify.lean
lake env leanchecker Rotation
```

[Verify.lean](../Verify.lean) checks the five-turn example, 265 compatible
transitions, 115 witness substitutions, 42 certificate rows and the twist
example. It audits 30 declarations for dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. The final command replays the
library in the kernel. Successful replay can be silent.

## Independent checks

With Python 3.10 or later, run the following without optimization flags.
The [checker](../preprint/reproduce.py) uses only the standard library.

```sh
python3 preprint/reproduce.py
```

It reconstructs the join table from the endpoint rules, checks the finite
certificates and searches the small rotation and polygon flip graphs.
There are 264 legal joins, of which 260 remain after contraction.

## Interactive article

Open the downloaded [index.html](../index.html) directly in a browser.
All code and evaluator tables are inline. To compare them with the compiled
Lean tables, first run `lake build`, then use Python and Node.js 22 or later.

```sh
python3 scripts/check_article.py
```

The test runs the same JavaScript as the page. It checks all entries of
both tables and all 115 witness substitutions, which yield 101 distinct
trees. The Python checker verifies every step and score of the 30-turn
walkthrough. The separate size search first finds all 19 labels together
at 24 leaves. This measures a single example, while the structural cutoff
of 12 concerns a family of tests.

## Paper and release files

Install pdfLaTeX with Latin Modern and the usual LaTeX base, recommended
and font packages. On Ubuntu the TeX packages used in CI are
`texlive-latex-recommended`, `texlive-fonts-recommended` and `lmodern`.

```sh
python3 preprint/package.py
(cd dist && sha256sum -c SHA256SUMS)
```

The packager works from the source files in this directory, including a
downloaded source ZIP without Git history. It runs pdfLaTeX three times in
an empty directory. Archive entries use fixed timestamps and sorted paths.
The PDF build fixes the date. TeX distributions and compression libraries
can affect bytewise output. Compare checksums within the same release.

| File in `dist/` | Contents |
| --- | --- |
| `19-State-Rotation-Theorem.pdf` | Preprint version 1.0.0, including its DOI |
| `19-State-Rotation-Theorem-Lean.tar.gz` | Standalone Lean project, verification file and MIT license |
| `19-State-Rotation-Theorem-source.tar.gz` | TeX, figures, tables, independent checker and licenses |
| `19-State-Rotation-Theorem-arXiv.tar.gz` | Manuscript plus unpacked supplementary files under `anc/` |
| `SHA256SUMS` | SHA-256 digests of the four release files |

The manuscript and proof project both use version 1.0.0. The [Zenodo DOI](https://doi.org/10.5281/zenodo.25531790)
identifies the preprint.

### Verify the downloads

Extract each archive in a separate empty directory. In the Lean archive,
enter `19-State-Rotation-Theorem/` and run the three Lean commands above.
In the source archive, run `python3 reproduce.py` and run
`pdflatex -halt-on-error main.tex` three times. In the combined archive,
follow [anc/README.txt](../preprint/ancillary.txt). The trailing dot in
`python3 anc/reproduce.py .` tells the checker where to find the tables.

## Complete local check

With the tools above and a POSIX shell, run the same commands as
[verification CI](../.github/workflows/verify.yml).

```sh
bash scripts/verify.sh
```

The checks rebuild the distributions, compare the extracted contents and
run the proof and manuscript checks from the archives. All release files
stay local. [GitHub Pages](../.github/workflows/pages.yml) has a separate,
manual deployment workflow.
