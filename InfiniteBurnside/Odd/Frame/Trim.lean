import InfiniteBurnside.Odd.Frame.TwoLaws.Unique
set_option autoImplicit false
namespace Sharp
variable {α : Type} {P : Proj α} {r t X Y V U : α} {R : Rot P}

namespace Rot

theorem Orbit.chain {a b c : α} (h : R.Orbit a b) (k : R.Orbit b c) : R.Orbit a c := by
  induction h with
  | refl => exact k
  | step X m l _ ih => exact .step X m l (ih k)

end Rot

end Sharp
