import Burnside381.Odd.Step.InsideLoss
import Burnside381.Odd.Step.Six97

set_option autoImplicit false

/-! # 97 from the four parts, the last one only about lines from inside -/

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN

/-- **`B(2, n)` is infinite for every odd `n ≥ 97`, if the four statements of `Parts` hold.** -/
theorem infinite_97_parts {n : Nat} (big : 97 ≤ n) (od : (n : Int) % 2 = 1) (p : letI := model 0; Parts six_laps n) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) := by
  letI := model 0
  exact infinite_97_of big od (pieces_of (by decide) p)

end Paths.TowerD
