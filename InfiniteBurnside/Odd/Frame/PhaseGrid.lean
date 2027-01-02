import InfiniteBurnside.Odd.Frame.CrossCuts

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Scene
open Clock Tight
namespace Policy

variable (K : Policy C)

/-- Record the phase index of the departure that supplied the price.
Keeping whole phases avoids a rounding error at the symmetric threshold. -/
noncomputable def lap (X Y : α) : Int :=
  (K.cash X Y + (C.ln X).p) / (200 * ((C.ln X).p : Int))

noncomputable def grid (X Y : α) := 20100 * K.lap X Y

theorem attained (lx : C.line X) (ny : Y ≠ X) : ∃ i, K.cash X Y = (C.ln X).kap 200 i := by
  obtain ⟨s,st⟩ := C.at_exists Y
  rw [K.eval lx ny st]
  have Q := (K.good lx)
  rcases Q.trace ⟨s,Y,ny,st⟩ with g|⟨m,r,_,_,g⟩
  · exact ⟨_,g⟩
  rw [g,Q.root m r,Int.max_def]
  split <;> exact ⟨_,rfl⟩

theorem band (lx : C.line X) (ny : Y ≠ X) :
    K.cash X Y ≤ 200 * (K.lap X Y * (C.ln X).p) ∧
    200 * (K.lap X Y * (C.ln X).p) < K.cash X Y + (C.ln X).p := by
  obtain ⟨i,g⟩ := K.attained lx ny
  have h := (C.ln X).up_spec i
  have p := (C.ln X).p_pos
  have f : K.lap X Y = (C.ln X).up i := by
    unfold lap
    rw [g]
    unfold Line.kap
    rw [Int.ediv_eq_iff_of_pos (by omega), Int.mul_left_comm ((C.ln X).up i) 200]
    omega
  rw [f,g]; unfold Line.kap; omega

theorem spread {U V : α} (lx : C.line X) (nu : U ≠ X) (nv : V ≠ X)
    {k : Int} (far : 20100*(k-1) < dst (K.grid X U) (K.grid X V)) :
    K.cash X U + (200*k-1)*(C.ln X).p < K.cash X V ∨
    K.cash X V + (200*k-1)*(C.ln X).p < K.cash X U := by
  have a := K.band lx nu
  have b := K.band lx nv
  have p : (0:Int) ≤ (C.ln X).p := by omega
  unfold grid dst at far
  rw [Int.sub_mul,Int.one_mul,Int.mul_assoc]
  rcases Int.le_total (K.lap X U) (K.lap X V) with h|h
  · have c := Int.mul_le_mul_of_nonneg_right (show K.lap X U+k ≤ K.lap X V by omega) p
    rw [Int.add_mul] at c; omega
  · have c := Int.mul_le_mul_of_nonneg_right (show K.lap X V+k ≤ K.lap X U by omega) p
    rw [Int.add_mul] at c; omega

variable [Ungapped O]

end Policy
end Scene
end Paths
