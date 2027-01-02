import InfiniteBurnside.Odd.Frame.FixedExit
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b u z : Point C}

/-- A bridge across prescribed whole phase i. -/
theorem phase_block [Ungapped O] {i : Int} {k : Nat}
    (large : O.d ≤ k) (l : raw X a + O.e - 1 ≤ i) (r : i + k < raw X b) :
    (C.ln X.val).Block (C.pt a.val) (C.pt b.val) (i * (C.ln X.val).p) k := by
  let L := C.ln X.val
  obtain ⟨v,hv⟩ := Policy.opposite_dep X.2 (point_ne a X) (.inl ⟨a.2,rfl⟩)
  have w := Line.width_bound (C.deep _ X.2) (point_dep X a) hv
  obtain ⟨s,hs⟩ := hv
  obtain ⟨_,t⟩ := hs s (Nat.le_refl _)
  obtain ⟨q,hq⟩ := point_dep X b
  obtain ⟨_,f⟩ := hq q (Nat.le_refl _)
  have a1 := L.up_iff (i := -v) (y := i)
  have a2 := L.up_iff (i := atPoint X b) (y := i+k)
  rw [Int.add_mul] at a2
  unfold Line.width at w
  unfold raw at l r
  unfold L at a1 a2
  exact Line.bridge t f ⟨_,rfl⟩ (by omega) (by omega) large

/-- A real current line whose opposite ends read the exits of u and z. -/
def BridgeEnds (R : Ranks O) (a b u z : G) : Prop :=
  ∃ L : Line O, R.Cur L.V ∧ Shared L.rev a b u ∧ Shared L a b z

theorem BridgeEnds.flip {a b u z : G} (e : BridgeEnds R a b u z) :
    BridgeEnds R a b z u := by
  obtain ⟨L,h,s,t⟩ := e
  exact ⟨L.rev,by rw [Line.rev_V];exact R.cur_inv _ h,by rwa [Line.rev_rev],s⟩

end Paths.Scene.Measure
