#!/usr/bin/env bash
# Build the project, compare the axioms of the main theorems, and replay every module with Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH ELAN_TOOLCHAIN
fail() { echo "FAILED: $*" >&2; exit 1; }
lake exe cache get
lake build

echo '== Axioms of the main theorems'
report=$(lake env lean Burnside381/Check.lean)
printf '%s\n' "$report"
flat=$(printf '%s' "$report" | tr '\n' ' ' | tr -s ' ')
theorems=(odd_from_97 even_from_382 all_from_381 eight_from_312 from_305 power_trivial novikov_adian_burnside_odd)
for name in "${theorems[@]}"; do
  [[ "$flat" == *"'Burnside381.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"* ]] || fail "unexpected axioms: $name"
done
[ "$(printf '%s\n' "$report" | grep -c "depends on axioms")" -eq "${#theorems[@]}" ] || fail 'unexpected axiom report'

echo '== The statements once more, written out with Mathlib terms only'
lake env lean Burnside381/Expanded.lean

echo '== No gaps in the source'
absent() { # grep must find nothing (status 1); a match or an error stops the check
  local status=0
  grep -rnE "$@" Burnside381 Burnside381.lean --include='*.lean' || status=$?
  [ "$status" -eq 1 ] || fail "forbidden words in the source, or the search failed: $*"
}
absent -w 'sorry|admit|native_decide|unsafe|implemented_by|opaque|extern|csimp|debug'
absent '^[[:space:]]*(private |protected |noncomputable )*axiom '
[ "$(cat Burnside381.lean)" = "$(printf 'import Burnside381.Statement\nimport Burnside381.Check\nimport Burnside381.Expanded')" ] || fail 'the root file must contain three imports and nothing else'

echo '== Kernel replay'
checker="$(lake env lean --print-prefix)/bin/leanchecker"
[ -x "$checker" ] || fail 'leanchecker not found'
all=$(find Burnside381 -name '*.lean' | sed 's/\.lean$//; s/\//./g' | sort)
odd=$(printf '%s\n' "$all" | grep '^Burnside381\.Odd\.')
rest=$(printf '%s\n' "$all" | grep -v '^Burnside381\.Odd\.')
# Every module in a run of its own, so 8 GB of memory are enough. The odd half does not use Mathlib and runs two at a time.
printf '%s\n' "$odd" | lake env xargs -n 1 -P 2 "$checker"
printf '%s\n' "$rest" | lake env xargs -n 1 "$checker"
echo "Burnside381: everything checked, $(printf '%s\n' "$all" | wc -l | tr -d ' ') modules replayed."
