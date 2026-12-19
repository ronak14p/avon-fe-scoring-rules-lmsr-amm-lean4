#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C.UTF-8 TZ=UTC SOURCE_DATE_EPOCH=1704067200 LEAN_NUM_THREADS=3
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$HOME/.local/bin:$PATH"
mkdir -p .lake
if [[ ! -e .lake/packages && ! -L .lake/packages ]]; then
  cache=${MATHLIB_PACKAGES:-../mathlib-cache}
  [[ -d "$cache/mathlib" ]] || { echo 'Set MATHLIB_PACKAGES to the pinned package cache.' >&2; exit 1; }
  ln -s "$(realpath "$cache")" .lake/packages
fi
lean --version | grep 'version 4\.33\.1,'
python3 - <<'PY'
from pathlib import Path
import json, subprocess
for entry in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    package = Path(".lake/packages") / entry["name"]
    rev = subprocess.check_output(["git", "-C", package, "rev-parse", "HEAD"], text=True).strip()
    if rev != entry["rev"]:
        raise SystemExit(f"Wrong revision of {package.name}")
PY
# Only the local project is compiled. Never build or update the shared packages.
paths=$(lake env printenv LEAN_PATH)
out=.lake/build/lib/lean
mkdir -p "$out/Markets"
export LEAN_PATH="$out:$paths"
for f in Markets/{Core,Rules,Dual,LMSR,Frontier,Joint,Regular} Markets; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
done
lean -DwarningAsError=true Audit.lean > axioms.txt
python3 audit.py
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex >.lake/typeset.log 2>&1 || {
  tail -30 .lake/typeset.log >&2
  exit 1
}
mv main.log .lake/main.log
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' .lake/main.log; then
  exit 1
fi
pdfinfo main.pdf | grep -E '^Pages: +12$'
pdftotext main.pdf .lake/text.txt
sha256sum .gitignore Audit.lean Markets.lean Markets/*.lean README.md assumptions.tsv \
  audit.py axioms.txt build.sh lake-manifest.json lakefile.toml lean-toolchain \
  main.pdf main.tex reproduce.sh verification.txt verify.py > SHA256SUMS.txt
sha256sum --check SHA256SUMS.txt
