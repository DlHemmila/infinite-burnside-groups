import Burnside381.Odd.Step.Pieces
import Burnside381.Odd.Gates.FrameD

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 97 from the four pieces

The reading model is `model 0` of `Odd/Gates`, with the gates 16, 21, 26 for six laps. So for `n ≥ 97` it is enough to prove `Pieces`.
-/

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN

/-- **`B(2, n)` is infinite for every odd `n ≥ 97`, if the four pieces hold.** -/
theorem infinite_97_of {n : Nat} (big : 97 ≤ n) (od : (n : Int) % 2 = 1)
    (p : letI := model 0; Pieces six_laps n (model_room (by decide) (by omega)) od) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) := by
  letI := model 0
  exact infinite_97 big od (steps_of p)

section
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} (C : Scene R α) [Ungapped O]

/-- The numbers for a proof of the pieces: lowest gate 16, highest gate 26. -/
theorem numbers (d : 6 ≤ O.d) (d6 : O.d = 6) :
    letI := model 0; (Policy.safePolicy C d).low = 16 ∧ (Policy.safePolicy C d).top = 26 := by
  letI := model 0
  constructor
  · rw [Policy.safe_low, d6]; rfl
  · rw [Policy.safe_top, d6]; rfl

end
end Paths.TowerD
