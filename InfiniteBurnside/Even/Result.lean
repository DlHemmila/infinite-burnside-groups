import InfiniteBurnside.Even.Complete
import InfiniteBurnside.Even.Standard

/-! The two-generator free Burnside group in the standard quotient notation. -/
namespace EB
theorem infinite_free_burnside {n : ℕ} (hn : 311 < n) (d : 8 ∣ n) :
    Infinite (FreeGroup Bool ⧸
      Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n}) :=
  Standard.lift_inf (infinite_even hn d)

theorem burnside312 :
    Infinite (FreeGroup Bool ⧸
      Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ 312}) :=
  infinite_free_burnside (n := 312) (by decide) (by decide)

end EB
