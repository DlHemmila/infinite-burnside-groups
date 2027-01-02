import InfiniteBurnside.Odd.Frame.ReadingModel
import InfiniteBurnside.Odd.Frame.SafeCut
import InfiniteBurnside.Odd.Frame.RootReal
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Scene
open Clock Tight
namespace Policy

variable [Ungapped O] {g : G} {f : α → α}

noncomputable def safePolicy (C : Scene R α) (d : 6 ≤ O.d) : Policy C :=
  model121.pick C d

theorem safe_low (C : Scene R α) (d : 6 ≤ O.d) : (safePolicy C d).low = model121.low O.d := model121.at_low C d
theorem safe_top (C : Scene R α) (d : 6 ≤ O.d) : (safePolicy C d).top = model121.top O.d := model121.at_top C d

theorem price_move (d : 6 ≤ O.d) (F : Moves C g f) (hX : C.line X) {u : Int}
    (h : Line.Trans g (C.ln X) (C.ln (f X)) u) {z : α} (hz : z ≠ X) :
    (safePolicy C d).cash (f X) (f z) =
      (safePolicy C d).cash X z - u * ((200:Nat) * (C.ln X).p) := by
  exact model121.motion d F hX h hz

end Policy
end Scene
end Paths
