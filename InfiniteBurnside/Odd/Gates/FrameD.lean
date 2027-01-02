import InfiniteBurnside.Odd.Gates.ModelD
import InfiniteBurnside.Odd.Frame.TowerD

set_option autoImplicit false

/-! # The frame with the reading model put in: six laps and the gates 15, 20, 25

What is left as a hypothesis is only `TowerD.Steps`: the rules pass from the current laps to all later laps. The rule of three laps for the current laps is used in the
reading itself, since the waiting time is 9 laps (`synchronized9`). -/

namespace Paths.TowerD
open Scene Scene.Measure

/-- Six laps. -/
instance sixTurns : Turns := ⟨3⟩

theorem six_laps : 6 ≤ sixTurns.d := by decide

/-- The gates are `2 d + 3`, `3 d + 2`, `4 d + 1`. For six laps these are 15, 20, 25. -/
@[reducible] noncomputable def model93 : ReadingModel := LapD.gateModel (fun d => 2 * d + 3) (fun _ _ => Nat.le_refl _)

/-- **From 93 on there is room** for six laps with the gates 15, 20, 25. -/
theorem room93 {n : Nat} (big : 93 ≤ n) : letI := model93; Room sixTurns.d n := by
  letI := model93
  exact (LapD.room_six n).mpr (by omega)

end Paths.TowerD
