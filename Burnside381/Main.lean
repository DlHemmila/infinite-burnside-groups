import Burnside381.Join
import Burnside381.Odd.Assembly.Join97

/-!
# The free Burnside groups of every exponent from 381 on are infinite

Odd half: `Odd.burnside97`, all odd exponents from 97 (`Odd/Assembly/Join97`). Even half: `EB.infinite_free_burnside`, multiples of 8 from 312 (`Even/Result`).
There is no hypothesis besides the numbers.
-/
namespace EB

/-- The odd theorem in the form used here. -/
theorem odd97 : OddFrom 97 := fun n big odd => Odd.burnside97 n big odd

/-- **`B(m, n)` is infinite for all `m ≥ 2` and all `n ≥ 381`.** -/
theorem all381 (m n : ℕ) (hm : 2 ≤ m) (hn : 381 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  burnside381 odd97 m n hm hn

/-- The same for free generators indexed by any type with at least two elements. -/
theorem all381_any {α : Type} [Nontrivial α] {n : ℕ} (hn : 381 ≤ n) :
    Infinite (FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}) :=
  burnside_of_odd (q := 97) (by decide) odd97 (by omega) (by omega)

/-- Every `n ≥ 305` except possibly 308, 316, ..., 380. -/
theorem all_mod {α : Type} [Nontrivial α] {n : ℕ} (hn : 305 ≤ n) (h : n % 8 ≠ 4 ∨ 381 ≤ n) :
    Infinite (FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}) :=
  burnside_mod97 odd97 hn h

/-- All odd exponents from 97, and everything with such a divisor. -/
theorem all_odd {α : Type} [Nontrivial α] {n d : ℕ} (h : d ∣ n) (h1 : 97 ≤ d) (h2 : d % 2 = 1) :
    Infinite (FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}) :=
  odd_inf_rank odd97 h h1 h2

end EB
