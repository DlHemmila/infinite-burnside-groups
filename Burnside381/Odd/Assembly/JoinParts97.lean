import Burnside381.Odd.Step.Parts97
import Burnside381.Odd.Short.ShortWork97
import Burnside381.Odd.Medium.Medium97
import Burnside381.Odd.Long.LongField97

/-!
# The six-lap cases at 97

The triple of gates is 16, 21, 26. All three six-lap cases use the same
stage. FinishInside97 supplies the inside case of the three-lap rule.
-/
set_option autoImplicit false

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated)

section
noncomputable local instance joinModel97 : ReadingModel := model 0

/-- Exactly the last field of Parts, at the actual levels of the tower. -/
def Inside97 (n : Nat) : Prop :=
  ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O)
    (_ : Separated u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.ungapped
    letI : Narrow u.O := l3.narrow
    InsideLoss r (clocked six_laps u) n

theorem parts97_of_inside {n : Nat} (big : 97 ≤ n) (inside : Inside97 n) :
    Parts six_laps n where
  short := short97 big
  medium := by
    intro i u fr l3 sep r
    letI : Ungapped u.O := fr.ungapped
    letI : Narrow u.O := l3.narrow
    intro a b p q w v P D fail upper lower fork
    exact medium_work r (clocked six_laps u) (by rw [u.clock]; rfl)
      fr sep (by omega : 97 ≤ (n : Int)) fail upper lower fork
  long := long_field97 big
  inside := inside

end
end Paths.TowerD
