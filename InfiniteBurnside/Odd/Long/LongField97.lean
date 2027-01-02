import InfiniteBurnside.Odd.Long.LongWork97
import InfiniteBurnside.Odd.Assembly.Parts93

set_option autoImplicit false
namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated)

attribute [local instance] gates93
theorem long_field93 {n : Nat} (big : 93 ≤ n) : Long93 n := by
  intro i u fr l3 sep _ r
  letI : Ungapped u.O := fr.rules l3
  letI : Narrow u.O := l3.narrow
  have d6 : u.O.d = 6 := by rw [u.clock]; rfl
  intro a b p q w v P D miss long i₀ lo hi turns
  exact long_work93 r (clocked six_laps u) n sep fr l3 d6
    (by rw [Policy.safe_top, d6]; rfl) (by omega) miss long i₀ lo hi turns

end Paths.TowerD
