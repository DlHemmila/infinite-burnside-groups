set_option autoImplicit false

/-! # The distance of two integers -/

namespace Tight

/-- The distance of two integers. -/
def dst (x y : Int) : Int := ((x - y).natAbs : Int)

/-- Linear arithmetic after unfolding distances and weights. -/
macro "tomega" : tactic =>
  `(tactic| first
    | (simp only [Proj.d, Proj.C, dst, psi] at *; omega)
    | omega)

end Tight
