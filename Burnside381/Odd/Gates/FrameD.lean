import Burnside381.Odd.Gates.ModelD
import Burnside381.Odd.Frame.TowerD

set_option autoImplicit false

/-! # The frame of `Odd/Frame` with the reading model put in

The only hypothesis is `TowerD.Steps`: the two rules pass from the current laps to all later laps. The third rule,
no whole lap in the overlap (`Separated`), is proved in `Odd/Frame` and handed to each step. -/

namespace Paths.TowerD
open Scene Scene.Measure

/-- Six laps. -/
instance sixTurns : Turns := ⟨3⟩

theorem six_laps : 6 ≤ sixTurns.d := by decide

/-- The gates for six laps are `16 + k`, `21 + k`, `26 + k`. -/
@[reducible] noncomputable def model (k : Nat) : ReadingModel := LapD.gateModel (fun d => 3 * d - 2 + k) (fun d _ => by show 3 * d ≤ 3 * d - 2 + k + 2; omega)

theorem model_top (k : Nat) : (model k).top 6 = 26 + k := by show 3 * 6 - 2 + k + 2 * (6 - 1) = _; omega

theorem model_room {k : Nat} (small : k ≤ 3) {n : Nat} (big : 97 + 2 * k ≤ n) : letI := model k; Room sixTurns.d n := by
  letI := model k
  have t : ReadingModel.top 6 = 26 + k := model_top k
  show Room 6 n
  exact ⟨by rw [t]; omega, by rw [t]; omega, by rw [t]; omega⟩

/-- **Six laps with the gates `16 + k`, `21 + k`, `26 + k`.** If the rule of six laps and the rule of three laps are handed on, then `B(2, n)` is infinite for
every odd `n ≥ 97 + 2 k`. -/
theorem infinite_gate {k : Nat} (small : k ≤ 3) {n : Nat} (big : 97 + 2 * k ≤ n) (od : (n : Int) % 2 = 1)
    (st : letI := model k; Paths.TowerD.Steps six_laps n (model_room small big) od) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) := by
  letI := model k
  exact infinite six_laps (model_room small big) od st

/-- 97 with the gates 16, 21, 26. -/
theorem infinite_97 {n : Nat} (big : 97 ≤ n) (od : (n : Int) % 2 = 1)
    (st : letI := model 0; Paths.TowerD.Steps six_laps n (model_room (by decide) (by omega)) od) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) := infinite_gate (k := 0) (by decide) (by omega) od st

end Paths.TowerD
