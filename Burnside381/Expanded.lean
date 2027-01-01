import Burnside381.Check

/-!
# The main theorems, written out

The same statements as in `Burnside381/Statement.lean`, without any abbreviation of this project. Only terms of Lean and
Mathlib occur, so each `example` can be read on its own or copied into another project.
-/

/-- Odd exponents from 97 on. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 97 ≤ n) (odd : Odd n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  Burnside381.odd_from_97 m n hm hn odd

/-- Even exponents from 382 on. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 382 ≤ n) (even : Even n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  Burnside381.even_from_382 m n hm hn even

/-- All exponents from 381 on. -/
example (m n : ℕ) (hm : 2 ≤ m) (hn : 381 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  Burnside381.all_from_381 m n hm hn
