#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 visuals/generate_figures.py --check
node --test experiments/test_explorer.cjs
python3 experiments/network_demo.py
python3 experiments/shared_delays.py
python3 experiments/exact_hierarchies.py
cd formal
lake build
audit=$(lake env lean Audit.lean)
printf "%s\n" "$audit"
if printf "%s\n" "$audit" | grep -Ev "^[[:space:]]*$|depends on axioms: \[propext, Classical.choice, Quot.sound\]$"; then
  echo "Unexpected Lean audit output" >&2
  exit 1
fi
count=$(printf "%s\n" "$audit" | grep -c "depends on axioms:")
expected=$(grep -c "^#print axioms " Audit.lean)
test "$expected" -gt 0 && test "$count" -eq "$expected"
