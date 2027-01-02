import InfiniteBurnside.Check

/-!
# The main theorems, written out

The three main statements of `InfiniteBurnside/Statement.lean` without any abbreviation of this project. Only terms of Lean and
Mathlib occur in the statements, so they can be read on their own or copied into another project. The proofs refer to `InfiniteBurnside/Check.lean`.
-/

/-- Odd exponents from 93 on. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 93 ≤ n) (odd : Odd n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  InfiniteBurnside.odd_from_93 m n hm hn odd

/-- Even exponents from 366 on. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 366 ≤ n) (even : Even n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  InfiniteBurnside.even_from_366 m n hm hn even

/-- All exponents from 365 on. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 365 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  InfiniteBurnside.all_from_365 m n hm hn
