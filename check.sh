#!/bin/sh
# Build the project from source, compare the axioms, and replay every module with Lean's kernel.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH ELAN_TOOLCHAIN
lake exe cache get
lake build

echo '== Axioms of the main theorems'
report=$(lake env lean Burnside381/Check.lean)
printf '%s\n' "$report"
for name in odd_from_97 even_from_382 all_from_381 eight_from_312 from_305 novikov_adian_burnside_odd; do
  printf '%s\n' "$report" | tr '\n' ' ' | tr -s ' ' | grep -Fq "'Burnside381.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" ||
    { echo "Unexpected axioms: $name" >&2; exit 1; }
done

echo '== No gaps in the source'
if grep -rnEw 'sorry|admit|native_decide|unsafe|implemented_by' Burnside381 --include='*.lean'; then exit 1; fi
if grep -rnE '^[[:space:]]*(private |protected )?axiom ' Burnside381 --include='*.lean'; then exit 1; fi

echo '== Kernel replay'
checker="$(lake env lean --print-prefix)/bin/leanchecker"
modules() { find "$1" -name '*.lean' | sed 's/\.lean$//; s/\//./g' | sort; }
# Every module in a run of its own, so 8 GB of memory are enough. The odd half does not use Mathlib and runs two at a time.
modules Burnside381/Odd | lake env xargs -n 1 -P 2 "$checker"
modules Burnside381 | grep -v '^Burnside381\.Odd\.' | lake env xargs -n 1 "$checker"
echo 'Burnside381: everything checked.'
