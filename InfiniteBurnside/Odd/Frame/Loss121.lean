import InfiniteBurnside.Odd.Frame.Ideal121
import InfiniteBurnside.Odd.Frame.GateBound
import InfiniteBurnside.Odd.Frame.Advance121
import InfiniteBurnside.Odd.Frame.CrossMarks
import InfiniteBurnside.Odd.Frame.RidgeLast
import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Pass

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}
namespace Scene.Measure
variable {u v t : G} {i j h : Nat} {r : Int}

/-- `k + 3 e` laps in price show `k` laps. -/
theorem display_loss [Ungapped O] (K : Policy C) (X : Observer C)
    (U V : Point C) (size : O.d ≤ k) (far : 20100 * ((k : Int) + 3 * O.e - 1) < Tight.dst (K.grid X.val U.val) (K.grid X.val V.val)) :
    ∃ ℓ p i j, C.Way X.val ℓ ∧ Track ℓ p k (C.pt U.val) (C.pt V.val) i j := by
  have := point_cost K X U
  have := point_cost K X V
  unfold Policy.grid Tight.dst at far
  let L := C.ln X.val
  by_cases less : raw X U < raw X V
  · have h := phase_block (X:=X) (a:=U) (b:=V) (k:=k) size (Int.le_refl _) (by omega)
    obtain ⟨i,j,e⟩ := tracked (show L.Phase ((raw X U + O.e - 1)*L.p) from ⟨_,rfl⟩) h
    exact ⟨L,_,i,j,.inl rfl,e⟩
  have h := phase_block (X:=X) (a:=V) (b:=U) (k:=k) size (Int.le_refl _) (by omega)
  obtain ⟨i,j,e⟩ := tracked (show L.Phase ((raw X V + O.e - 1)*L.p) from ⟨_,rfl⟩) h
  exact ⟨L.rev,_,j,i,.inr rfl,e.rev⟩

end Scene.Measure
end Paths
