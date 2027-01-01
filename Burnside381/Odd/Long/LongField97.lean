import Burnside381.Odd.Long.LongWork97
import Burnside381.Odd.Step.Six97

set_option autoImplicit false
namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated)

/-- Exactly the `long` field of `Pieces` (also of `Parts`) in the six-lap
model with gates 16, 21, 26. Use `long := long_field97 big`. -/
theorem long_field97 {n : Nat} (big : 97 ≤ n) :
    letI := model 0
    ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O)
        (r : Raw u.plan.ranks),
      letI : Ungapped u.O := fr.ungapped
      letI : Narrow u.O := l3.narrow
      LongWork r (clocked six_laps u) n := by
  letI := model 0
  intro i u fr l3 _ r
  letI : Ungapped u.O := fr.ungapped
  letI : Narrow u.O := l3.narrow
  have d6 : u.O.d = 6 := by rw [u.clock]; rfl
  intro a b p q w v P D miss long i₀ lo hi turns
  exact long_work97 r (clocked six_laps u) n fr l3 d6
    (numbers (allScene r) (clocked six_laps u) d6).2 (by omega) miss long i₀ lo hi turns

end Paths.TowerD
