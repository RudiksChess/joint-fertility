#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../density"
# Fetch only the dependencies needed for the analytic part.
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Chebyshev.olean ]]; then
  lake exe cache get Mathlib.NumberTheory.Chebyshev Mathlib.Data.Finset.Prod \
    Mathlib.Data.Nat.Sqrt Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith \
    Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
fi
lake build
result=$(lake env lean Audit.lean)
printf '%s\n' "$result"
for name in missing_bound density_one; do
  grep -Fxq "'Joint.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$result" || {
    echo "Unexpected audit result for $name" >&2; exit 1
  }
done
