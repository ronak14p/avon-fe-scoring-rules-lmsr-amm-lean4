#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
cache=${MATHLIB_PACKAGES:-.lake/packages}
if [[ ! -e "$cache" ]]; then
  cache=../mathlib-cache
fi
export MATHLIB_PACKAGES=$(realpath "$cache")
work=$(mktemp -d .lake/rebuild.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
for run in first second; do
  dest="$work/$run"
  mkdir -p "$dest/Markets"
  cp .gitignore Audit.lean Markets.lean README.md assumptions.tsv audit.py build.sh \
    lake-manifest.json lakefile.toml lean-toolchain main.tex reproduce.sh verify.py "$dest"
  cp Markets/*.lean "$dest/Markets/"
  "$dest/build.sh" > "$work/$run.log" || { cat "$work/$run.log"; exit 1; }
  grep -E 'theorems checked|certified maxima|^PASS|^Pages:' "$work/$run.log"
  echo "$run build passed $(grep -c ': OK$' "$work/$run.log") checksums"
done
for f in main.pdf axioms.txt verification.txt SHA256SUMS.txt; do
  cmp "$work/first/$f" "$work/second/$f"
  cmp "$work/first/$f" "$f"
  echo "Identical across both clean builds and distributed copy  $f"
done
sha256sum main.pdf axioms.txt verification.txt SHA256SUMS.txt
