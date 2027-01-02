import InfiniteBurnside.Odd.Short.ShortWork93
import InfiniteBurnside.Odd.Medium.Medium93
import InfiniteBurnside.Odd.Long.LongField97
import InfiniteBurnside.Odd.Assembly.FinishInside97
import InfiniteBurnside.Odd.Cover.Cover93

/-!
# The free Burnside groups of odd exponent from 93 on are infinite

The frame `Paths.TowerD.frame93` with its five inputs: short runs (`Short93`), medium runs (`Medium93`), long runs and the inside case of the rule of three laps
(`Long93`), and the rule for covered paths (`Cover93`). There is no hypothesis besides the numbers.
-/

set_option autoImplicit false

namespace Odd

/-- Distinct natural numbers give distinct classes in the free two-generator Burnside group, for every odd exponent at least 93. -/
theorem burnside93 (n : Nat) (big : 93 ≤ n) (odd : n % 2 = 1) :
    Function.Injective (fun i => classOf n (binary i)) :=
  Paths.TowerD.frame93' big odd (Paths.TowerD.short93 big) (Paths.TowerD.medium93 big) (Paths.TowerD.long_field93 big) (Paths.TowerD.inside93 big)

end Odd
