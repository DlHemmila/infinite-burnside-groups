import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# What is proved

This file imports only Mathlib and nothing from the proof. To know what the project claims, it is enough to read
this page. The two main statements are `OddFrom93` and `EvenFrom366`. The proofs are in `InfiniteBurnside/Check.lean`.
-/

namespace InfiniteBurnside

/-- The free Burnside group of exponent `n` on a set `α`: the free group on `α` modulo the normal subgroup generated
by the `n`-th powers of **all** its elements. -/
abbrev FreeBurnside (α : Type) (n : ℕ) : Type :=
  FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}

/-- **Odd exponents.** `B(m, n)` is infinite for all `m ≥ 2` and all odd `n ≥ 93`. -/
def OddFrom93 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 93 ≤ n → Odd n → Infinite (FreeBurnside (Fin m) n)

/-- **Even exponents.** `B(m, n)` is infinite for all `m ≥ 2` and all even `n ≥ 366`. -/
def EvenFrom366 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 366 ≤ n → Even n → Infinite (FreeBurnside (Fin m) n)

/-- **Both together:** all exponents from 365 on. -/
def AllFrom365 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 365 ≤ n → Infinite (FreeBurnside (Fin m) n)

/-- **Multiples of 8 from 312 on.** -/
def EightFrom312 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 312 ≤ n → 8 ∣ n → Infinite (FreeBurnside (Fin m) n)

/-- **All exponents from 305 on with at most eight exceptions.** The statement is silent about
308, 316, 324, 332, 340, 348, 356 and 364, the numbers that leave the remainder 4 modulo 8. -/
def From305 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 305 ≤ n → (n % 8 = 4 → 365 ≤ n) → Infinite (FreeBurnside (Fin m) n)

end InfiniteBurnside
