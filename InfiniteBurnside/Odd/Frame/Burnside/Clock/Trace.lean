import InfiniteBurnside.Odd.Frame.Burnside.Clock.Tree

set_option autoImplicit false

/-! # A line that separates on `X` is born before it leaves `X` -/

namespace Clock
variable {N Z : Type} {T : Tree N Z}

variable {n : N} {z : Z}
namespace Tree

theorem early_birth (a : T.D (T.e n) ≠ T.D (T.e (T.rev n))) :
    T.b n ≤ T.D (T.e n) := by
  apply Int.le_of_not_gt
  exact fun l => a (T.dep _ _ _ (Rule.agree_birth n) l).symm

end Tree

end Clock
