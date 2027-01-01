import Burnside381.Odd.Frame.Lift145
import Burnside381.Odd.Frame.Burnside.Projection.Order
import Burnside381.Odd.Frame.Burnside.Triangle.Position

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

namespace Paths.Scene

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {w : Int → A} {v : Nat}
  {hX : C.line X} {z : C.Dest X} {o β : Int} {g : G}
variable [Ungapped O]

/-- The *same* grid that admits all rotations respects real later five-lap
displays from either end of the observer. -/
theorem Policy.five (d7 : 6 ≤ O.d) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (hX : C.line X) {V : List A} (hV : O.Lap V) (hlate : ¬ R.Cur V)
    (hocc : ∃ P T, O.Pref (P ++ wpow V O.d ++ T))
    {x : Line O} (hx : x = C.ln X ∨ x = (C.ln X).rev)
    {Y Z : α} (ny : Y ≠ X) (nz : Z ≠ X) {u u' : Nat → G} (hy : C.At Y u) (hz : C.At Z u') (g : G)
    (h1 : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x V g (u j))
    (h2 : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x V g (u' j)) :
    (safePolicy C d7).grid X Y = (safePolicy C d7).grid X Z := by
  exact model121.display d7 full mv hX hV hlate hocc hx ny nz hy hz g h1 h2

namespace Policy
open Tight

variable (K : Policy C) {Y Z : α}

end Policy
end Paths.Scene
