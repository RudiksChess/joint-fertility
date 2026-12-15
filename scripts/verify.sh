#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
result=$(lake env lean Audit.lean)
printf '%s\n' "$result"
python3 - "$result" <<'PY'
import re, sys
expected={'low_row','composite_row','scaled','rational_ratio','composite_diagonal','small_hare','least_scale','prime_middle','realize_middle'}
found=set()
for name,axioms in re.findall(r"'Joint\.(\w+)' depends on axioms: \[([^\]]*)\]",sys.argv[1]):
    found.add(name)
    extra=set(axioms.split(', '))-{'propext','Classical.choice','Quot.sound'}
    if extra:
        raise SystemExit(f'Unexpected axioms for {name} {extra}')
if found!=expected:
    raise SystemExit(f'Unexpected audit coverage {found}')
PY
python3 scripts/check.py
python3 scripts/obstruction.py
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex)
if grep -E 'Warning:|Overfull|Missing character:' paper/main.log; then exit 1; fi
