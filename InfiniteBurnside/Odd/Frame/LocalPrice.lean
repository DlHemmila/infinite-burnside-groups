import InfiniteBurnside.Odd.Frame.RootCoordinate
import InfiniteBurnside.Odd.Frame.ClearProjection
import InfiniteBurnside.Odd.Frame.Burnside.Reading.Rotation

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Scene
open Clock Tight
/-- The only local information we will use about the choice of prices. -/
structure Policy (C : Scene R α) where
  /-- the lowest and the highest gate, in laps -/
  low : Nat
  top : Nat
  low_ge : O.d + (O.e + 4) ≤ low
  top_ge : low + 2 * O.e ≤ top
  val : ∀ {X : α}, C.line X → C.Dest X → Int
  good : ∀ {X : α} (l : C.line X), NoClock.Coordinate (tree l) low top
    ((C.ln X).kap 200) (val l)

namespace Policy
variable (K : Policy C)

open Classical in
noncomputable def cash (X Z : α) :=
  if g : C.line X ∧ Z ≠ X then K.val g.1 ⟨(C.at_exists Z).choose,Z,g.2,(C.at_exists Z).choose_spec⟩ else 0

theorem value_at (hX : C.line X) {z : α} (hz : z ≠ X) {s t : Nat → G} (hs : C.At z s) (ht : C.At z t) :
    K.val hX ⟨s, z, hz, hs⟩ = K.val hX ⟨t, z, hz, ht⟩ := by
  by_cases hl : C.line z
  · obtain ⟨n, hn⟩ : ∃ n : C.Dir X, n.1 = C.ln z := ⟨⟨C.ln z, z, hl, hz, Or.inl rfl⟩, rfl⟩
    have h1 : K.val hX n.rev.e = K.val hX n.e :=
      (K.good hX).ends n
    have key : ∀ (u : Nat → G) (hu : C.At z u),
        K.val hX ⟨u, z, hz, hu⟩ = K.val hX n.e := by
      intro u hu
      rcases hu with ⟨h, _⟩ | ⟨_, h | h⟩
      · exact absurd hl h
      · rw [← h1]
        congr 1
        apply Subtype.ext
        show u = n.rev.e.1
        rw [n.e_rev, hn, h]
      · congr 1
        apply Subtype.ext
        show u = n.1.rev.back
        rw [hn, h]
    rw [key s hs, key t ht]
  · rcases hs with ⟨_, hs⟩ | ⟨h, _⟩
    · rcases ht with ⟨_, ht⟩ | ⟨h, _⟩
      · subst hs ht
        rfl
      · exact absurd h hl
    · exact absurd h hl

theorem eval (lx : C.line X) (ny : Y ≠ X) (st : C.At Y s) :
    K.cash X Y = K.val lx ⟨s,Y,ny,st⟩ := by
  unfold cash
  rw [dif_pos ⟨lx,ny⟩]
  exact K.value_at lx ny (C.at_exists Y).choose_spec st

variable [Ungapped O]

/-- The shorter waiting time `d + 3`. -/
theorem wait9 (lx : C.line X) : NoClock.Wait (tree lx) (fun _ => (O.e : Int) + 4) :=
  ⟨fun _ => by change (O.d:Int) ≤ _; unfold Old.d; omega, fun m n i ne hi ag =>
    synchronized9 C X lx m n i ne hi ag⟩

omit [Ungapped O] in
theorem donor (lx : C.line X) (z : C.Dest X)
    (over : (C.ln X).kap 200 ((tree lx).D z) < K.val lx z) :
    ∃ m : C.Dir X, (tree lx).D m.e = (tree lx).D z ∧
      (C.ln X).kap 200 ((tree lx).D m.rev.e) = K.val lx z ∧
      (tree lx).agree z m.e ((tree lx).cut m (O.d + (O.e + 4))) := by
  have Q := (K.good lx)
  rcases Q.trace z with e | ⟨m,r,a,b,c⟩
  · omega
  have h := (Q.root m r).symm.trans c.symm
  change max _ ((C.ln X).kap 200 ((tree lx).D m.rev.e)) = K.val lx z at h
  rw [← b] at h
  refine ⟨m,b.symm, by omega, (tree lx).mono _ _ _ _ a ((tree lx).cut_mono m (by have := K.low_ge; omega))⟩

theorem gain (lx : C.line X) (nz : Z ≠ X) (st : C.At Z s)
    (ds : Dep (C.ln X) s e) :
    (C.ln X).kap 200 e ≤ K.cash X Z ∧
    K.cash X Z < (C.ln X).kap 200 e + (400 * (O.e * (C.ln X).p) + (C.ln X).p) := by
  let z : C.Dest X := ⟨s,Z,nz,st⟩
  have dz : (tree lx).D z = e := Dep.unique (z.dep lx).choose_spec ds
  rw [K.eval lx nz st, ← dz]
  have Q := (K.good lx)
  have p := (C.ln X).p_pos
  have ep : (0:Int) ≤ O.e * (C.ln X).p := Int.mul_nonneg (by omega) (by omega)
  rcases Q.trace z with w | ⟨m,r,_,b,c⟩
  · change _ ≤ K.val lx z ∧ K.val lx z < _; omega
  rw [b, show K.val lx ⟨s,Z,nz,st⟩ = _ from c, Q.root m r]
  obtain ⟨U,lu,ux,way⟩ := m.2
  have f0 := way.at_end C lu
  have b0 := way.rev.at_end C lu
  rw [Line.rev_rev] at b0
  have dm : Dep (C.ln X) m.val.back ((tree lx).D m.rev.e) := by
    rw [← m.e_rev]; exact (m.rev.e.dep lx).choose_spec
  refine ⟨Int.le_max_left _ _, Int.max_lt.mpr ⟨by omega, ?_⟩⟩
  -- the two ends of a line leave at most `2 e` laps apart
  apply Int.lt_of_not_ge
  intro ge
  have h1 : Dep (C.ln X) m.rev.val.back ((tree lx).D m.e) := (m.e.dep lx).choose_spec
  have h2 : Dep (C.ln X) m.rev.val.rev.back ((tree lx).D m.rev.e) := by
    have e : m.rev.val.rev = m.val := Line.rev_rev _
    rw [e]; exact dm
  obtain ⟨r, _, j, _, late⟩ := (m.rev.differ lx).rev_left.ray_end
  have h3 : Dep (C.ln X).rev m.rev.val.back r := ⟨j, fun i h => ⟨_, late i h⟩⟩
  have pair := (read_pair lx m.rev h1 h3 h2).mp (by
    change (C.ln X).kap 200 ((tree lx).D m.e) + (400 * (O.e * (C.ln X).p) + (C.ln X).p) ≤ (C.ln X).kap 200 ((tree lx).D m.rev.e) at ge
    omega)
  exact Ungapped.exclude _ m.rev.val.back ⟨_, r, h1, h3, pair.1, pair.2.1⟩

end Policy
end Scene
end Paths
