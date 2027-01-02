import InfiniteBurnside.Odd.Frame.Aperture

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}
namespace Scene.Policy
open Tight
variable {u a b z : α} {k j i : Nat}
variable [Ungapped O] (K : Policy C)
variable {m : Line O} {t : α}

omit [Ungapped O] in
theorem opposite_dep (lx : C.line X) (zx : Z ≠ X) (st : C.At Z s) :
    ∃ r, Dep (C.ln X).rev s r := by
  rcases st with ⟨_,rfl⟩ | ⟨lz,rfl|rfl⟩
  · obtain ⟨r,V,v⟩ := (C.ln X).rev.exists_ray (C.pt Z)
    exact ⟨_,0,fun _ _ => ⟨_,v⟩⟩
  · obtain ⟨r,_,j,_,h⟩ := (C.differ _ _ lx lz zx.symm).rev_left.ray_end
    exact ⟨r,j,fun i hi => ⟨_,h i hi⟩⟩
  · obtain ⟨r,_,j,_,h⟩ := (C.differ _ _ lx lz zx.symm).rev_left.rev_right.ray_end
    exact ⟨r,j,fun i hi => ⟨_,h i hi⟩⟩

theorem fullRange (lx : C.line X) (zx : Z ≠ X) (st : C.At Z s)
    (de : Dep (C.ln X) s e) (dr : Dep (C.ln X).rev s r) :
    let L := C.ln X
    L.up e ≤ K.lap X Z ∧ K.lap X Z ≤ L.up (-r)+O.d ∧ L.width e r ≤ O.e - 1 := by
  let L := C.ln X
  have p := L.p_pos
  have v := K.band lx zx
  have raw := L.up_spec e
  have lo := (K.gain lx zx st de).1
  refine ⟨?_,?_,Line.width_bound (C.deep X lx) de dr⟩
  · apply Int.le_of_not_gt;intro bad
    have h := Int.mul_le_mul_of_nonneg_right (show K.lap X Z+1 ≤ (C.ln X).up e by omega)
      (show (0:Int) ≤ L.p by omega)
    rw [Int.add_mul,Int.one_mul] at h
    unfold Line.kap at lo;unfold L at *;omega
  let z : C.Dest X := ⟨s,Z,zx,st⟩
  have val : K.cash X Z = K.val lx z := K.eval lx zx st
  obtain ⟨i,eq,lim⟩ : ∃ i, L.kap 200 i = K.cash X Z ∧ L.up i ≤ L.up (-r)+O.d := by
    by_cases eq : (C.ln X).kap 200 e = K.cash X Z
    · obtain ⟨i,h⟩ := id de
      obtain ⟨j,g⟩ := id dr
      obtain ⟨_,u⟩ := h (i+j) (by omega)
      obtain ⟨_,v'⟩ := g (i+j) (by omega)
      exact ⟨e,eq,Line.self_bound u v'⟩
    · have raised : (C.ln X).kap 200 e < K.cash X Z := by omega
      rw [val] at raised
      obtain ⟨_,t,_,_,_,eq,b⟩ := K.twoEnds lx z de dr raised
      exact ⟨t,eq.trans val.symm,b⟩
  have price : K.lap X Z = L.up i := by
    have := L.up_spec i
    unfold lap
    rw [Int.ediv_eq_iff_of_pos (by unfold L at *;omega),Int.mul_left_comm (L.up i) 200]
    unfold Line.kap at eq;unfold L at *;omega
  rw [price];exact lim

end Scene.Policy
end Paths
