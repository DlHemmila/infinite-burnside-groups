#!/usr/bin/env bash
# Build the project, compare the axioms of the main theorems, and replay every module with Lean's kernel.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH ELAN_TOOLCHAIN
fail() { echo "FAILED: $*" >&2; exit 1; }
lake exe cache get
lake build

echo '== Axioms of the main theorems'
report=$(lake env lean InfiniteBurnside/Check.lean)
printf '%s\n' "$report"
flat=$(printf '%s' "$report" | tr '\n' ' ' | tr -s ' ')
theorems=(odd_from_93 even_from_366 all_from_365 eight_from_240 from_233 power_trivial novikov_adian_burnside_odd ivanov_burnside_even)
for name in "${theorems[@]}"; do
  [[ "$flat" == *"'InfiniteBurnside.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"* ]] || fail "unexpected axioms: $name"
done
[ "$(printf '%s\n' "$report" | grep -c "depends on axioms")" -eq "${#theorems[@]}" ] || fail 'unexpected axiom report'

echo '== The statements once more, written out with Mathlib terms only'
lake env lean InfiniteBurnside/Expanded.lean

echo '== No gaps in the source'
absent() { # grep must find nothing (status 1); a match or an error stops the check
  local status=0
  grep -rnE "$@" InfiniteBurnside InfiniteBurnside.lean --include='*.lean' || status=$?
  [ "$status" -eq 1 ] || fail "forbidden words in the source, or the search failed: $*"
}
absent -w 'sorry|admit|native_decide|unsafe|implemented_by|opaque|extern|csimp|debug'
absent '^[[:space:]]*(private |protected |noncomputable )*axiom '
[ "$(cat InfiniteBurnside.lean)" = "$(printf 'import InfiniteBurnside.Statement\nimport InfiniteBurnside.Check\nimport InfiniteBurnside.Expanded')" ] || fail 'the root file must contain three imports and nothing else'

echo '== Kernel replay'
checker="$(lake env lean --print-prefix)/bin/leanchecker"
[ -x "$checker" ] || fail 'leanchecker not found'
all=$(find InfiniteBurnside -name '*.lean' | sed 's/\.lean$//; s/\//./g' | sort)
odd=$(printf '%s\n' "$all" | grep '^InfiniteBurnside\.Odd\.')
rest=$(printf '%s\n' "$all" | grep -v '^InfiniteBurnside\.Odd\.')
# Every module in a run of its own, so 8 GB of memory are enough. The odd half does not use Mathlib and runs two at a time.
printf '%s\n' "$odd" | lake env xargs -n 1 -P 2 "$checker"
printf '%s\n' "$rest" | lake env xargs -n 1 "$checker"
echo "InfiniteBurnside: everything checked, $(printf '%s\n' "$all" | wc -l | tr -d ' ') modules replayed."
