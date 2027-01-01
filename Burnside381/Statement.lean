import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# What is proved

This file imports only Mathlib and nothing from the proof. To know what the project claims, it is enough to read
this page. The two main statements are `OddFrom97` and `EvenFrom382`. The proofs are in `Burnside381/Check.lean`.
-/

namespace Burnside381

/-- The free Burnside group of exponent `n` on a set `α`: the free group on `α` modulo the normal subgroup generated
by the `n`-th powers of **all** its elements. -/
abbrev FreeBurnside (α : Type) (n : ℕ) : Type :=
  FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}

/-- **Odd exponents.** `B(m, n)` is infinite for all `m ≥ 2` and all odd `n ≥ 97`. -/
def OddFrom97 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 97 ≤ n → Odd n → Infinite (FreeBurnside (Fin m) n)

/-- **Even exponents.** `B(m, n)` is infinite for all `m ≥ 2` and all even `n ≥ 382`. -/
def EvenFrom382 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 382 ≤ n → Even n → Infinite (FreeBurnside (Fin m) n)

/-- **Both together:** all exponents from 381 on. -/
def AllFrom381 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 381 ≤ n → Infinite (FreeBurnside (Fin m) n)

/-- **Multiples of 8 from 312 on.** -/
def EightFrom312 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 312 ≤ n → 8 ∣ n → Infinite (FreeBurnside (Fin m) n)

/-- **All exponents from 305 on with at most ten exceptions.** The statement is silent about
308, 316, 324, 332, 340, 348, 356, 364, 372 and 380, the numbers that leave the remainder 4 modulo 8. -/
def From305 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 305 ≤ n → (n % 8 = 4 → 381 ≤ n) → Infinite (FreeBurnside (Fin m) n)

end Burnside381
