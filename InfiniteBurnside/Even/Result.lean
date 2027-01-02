import InfiniteBurnside.Even.Complete
import InfiniteBurnside.Even.Standard

/-! The two-generator free Burnside group in the standard quotient notation. -/
namespace EB
theorem infinite_free_burnside {n : ℕ} (hn : 239 < n) (d : 8 ∣ n) :
    Infinite (FreeGroup Bool ⧸
      Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n}) :=
  Standard.lift_inf (infinite_even hn d)

theorem burnside240 :
    Infinite (FreeGroup Bool ⧸
      Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ 240}) :=
  infinite_free_burnside (n := 240) (by decide) (by decide)

end EB
