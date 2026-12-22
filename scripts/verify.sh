#!/usr/bin/env bash
# Run the checks from the source distribution and the release archives.
set -euo pipefail
cd "$(dirname "$0")/.."
name=19-State-Rotation-Theorem
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

verify_lean() {
    lake build
    lake env lean Verify.lean
    lake env leanchecker Rotation
}

verify_lean
python3 -B preprint/reproduce.py
python3 -B scripts/check_article.py
python3 -B preprint/package.py
(cd dist && sha256sum -c SHA256SUMS)

for kind in Lean source arXiv; do
    mkdir "$tmp/$kind"
    tar -xzf "dist/$name-$kind.tar.gz" -C "$tmp/$kind"
done

# Compare before Lake creates build products. Both archives ship the same proof.
diff -r "$tmp/Lean/$name" "$tmp/arXiv/anc/lean"
diff -r Rotation "$tmp/Lean/$name/Rotation"
for file in Rotation.lean Verify.lean lakefile.toml lake-manifest.json lean-toolchain LICENSE; do
    cmp "$file" "$tmp/Lean/$name/$file"
done
(cd "$tmp/Lean/$name" && verify_lean)

# Run both documented checker entry points and typeset the extracted manuscript.
for file in preprint/*.tex; do
    cmp "$file" "$tmp/source/$(basename "$file")"
    cmp "$file" "$tmp/arXiv/$(basename "$file")"
done
cmp preprint/reproduce.py "$tmp/source/reproduce.py"
cmp preprint/reproduce.py "$tmp/arXiv/anc/reproduce.py"
(cd "$tmp/source" && python3 -B reproduce.py)
(
    cd "$tmp/arXiv"
    python3 -B anc/reproduce.py .
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex > /dev/null
    done
    if grep -E 'LaTeX Warning:|Overfull ' main.log; then
        exit 1
    fi
)
echo 'Lean, article, manuscript and release archives verified.'
