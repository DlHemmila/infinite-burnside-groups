import InfiniteBurnside.Odd.Frame.ThroughMarks

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X Y : Observer C} {a b u z c : Point C}
    {L N : Line O} {e f g : Int} {s : Nat → G} {k : Nat}

/-- A shared departure at either end. -/
def Paused (X : Observer C) (a b : Point C) : Prop :=
  ∃ L, C.Way X.1 L ∧ Identical L (C.pt a.1) (C.pt b.1)

end Paths.Scene.Measure
