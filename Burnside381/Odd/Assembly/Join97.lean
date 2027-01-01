import Burnside381.Odd.Assembly.FinishInside97

/-!
# Odd exponents from 97 on

The quotient and the words are those of Burnside.Basis.Quotient and
Burnside.Basis.SignedWords. The two inputs below are numerical.
-/
set_option autoImplicit false

namespace Odd

/-- Distinct natural numbers give distinct classes in the free
two-generator Burnside group for every odd exponent at least 97. -/
theorem burnside97 (n : Nat) (big : 97 ≤ n) (odd : n % 2 = 1) :
    Function.Injective (fun i => classOf n (binary i)) :=
  Paths.TowerD.infinite_97_parts big (by omega) (Paths.TowerD.parts97 big)

/-- The lower endpoint, including the equality case. -/
theorem at97 : Function.Injective (fun i => classOf 97 (binary i)) :=
  burnside97 97 (by decide) (by decide)

end Odd
