import InfiniteBurnside.Join
import InfiniteBurnside.Odd.Assembly.Join93

/-!
# The free Burnside groups of every exponent from 365 on are infinite

Odd half: `Odd.burnside93`, all odd exponents from 93 (`Odd/Assembly/Join93`). Even half: `EB.infinite_free_burnside`, multiples of 8 from 240 (`Even/Result`).
There is no hypothesis besides the numbers.

Some files and lemmas of the odd half have a number in their name, such as `Cut97`, `Ten95` or `views111`. This is the exponent for which they were first written. They are used
here for all odd exponents from 93 on, and the numbers in the statements are the ones that count.
-/
namespace EB

/-- The odd theorem in the form used here. -/
theorem odd93 : OddFrom 93 := fun n big odd => Odd.burnside93 n big odd

/-- **`B(m, n)` is infinite for all `m ≥ 2` and all `n ≥ 365`.** -/
theorem all365 (m n : ℕ) (hm : 2 ≤ m) (hn : 365 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  burnside365 odd93 m n hm hn

/-- The same for free generators indexed by any type with at least two elements. -/
theorem all365_any {α : Type} [Nontrivial α] {n : ℕ} (hn : 365 ≤ n) :
    Infinite (FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}) :=
  burnside_of_odd (q := 93) (by decide) odd93 (by omega) (by omega)

/-- Every `n ≥ 233` except possibly 236, 244, ..., 364. -/
theorem all_mod {α : Type} [Nontrivial α] {n : ℕ} (hn : 233 ≤ n) (h : n % 8 ≠ 4 ∨ 365 ≤ n) :
    Infinite (FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}) :=
  burnside_mod93 odd93 hn h

/-- All odd exponents from 93, and everything with such a divisor. -/
theorem all_odd {α : Type} [Nontrivial α] {n d : ℕ} (h : d ∣ n) (h1 : 93 ≤ d) (h2 : d % 2 = 1) :
    Infinite (FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}) :=
  odd_inf_rank odd93 h h1 h2

end EB
