import InfiniteBurnside.Odd.Frame.Trim
import InfiniteBurnside.Odd.Frame.BothEnds

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X V s : α}
    {i j : Int} {ℓ : Line O}

theorem Line.up_move (ℓ : Line O) (x u : Int) :
    ℓ.up (x + u * ℓ.p) = ℓ.up x + u := by
  have h1 := ℓ.up_spec x
  have h2 := ℓ.up_spec (x + u * ℓ.p)
  have b1 := (Line.up_iff (ℓ:=ℓ) (i := x + u * ℓ.p) (y := ℓ.up x + u)).mpr (by rw [Int.add_mul]; omega)
  have b2 := (Line.up_iff (ℓ:=ℓ) (i := x) (y := ℓ.up (x + u * ℓ.p) - u)).mpr (by rw [Int.sub_mul]; omega)
  omega

end Paths
