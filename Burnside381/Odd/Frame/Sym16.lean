import Burnside381.Odd.Frame.Grid111
import Burnside381.Odd.Frame.CrossCuts

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Two lines and one target: not `2 e + 5` laps from both

The bounds of `Transfer` and `CrossCuts` with the smaller reading error of `Error10`.
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Scene
open Clock Tight
open Paths.Scene.Measure (Narrow)
namespace Policy
variable [model121 : Paths.Scene.ReadingModel]
variable (K : Policy C) [Ungapped O] [W : Narrow O]

/-- `gain` with error 10. -/
theorem gain10 (lx : C.line X) (nz : Z ≠ X) (st : C.At Z s) (ds : Dep (C.ln X) s e) :
    (C.ln X).kap 200 e ≤ K.cash X Z ∧ K.cash X Z < (C.ln X).kap 200 e + (200 * (O.e * (C.ln X).p) + 801 * (C.ln X).p) := by
  refine ⟨(K.gain lx nz st ds).1, ?_⟩
  have c := (K.cost_any lx nz st ds).2
  obtain ⟨i, g⟩ := K.attained lx nz
  have hi := (C.ln X).up_spec i
  have he := (C.ln X).up_spec e
  have p := (C.ln X).p_pos
  have b := K.band lx nz
  have le : (C.ln X).up i ≤ (C.ln X).up e + (O.d + 3) := by
    have f : K.lap X Z = (C.ln X).up i := by
      unfold lap
      rw [g]
      rw [Int.ediv_eq_iff_of_pos (by omega), Int.mul_left_comm ((C.ln X).up i) 200]
      unfold Line.kap; omega
    omega
  have mul := Int.mul_le_mul_of_nonneg_right le (show (0 : Int) ≤ (C.ln X).p by omega)
  rw [Int.add_mul, Int.add_mul, O.d_mul] at mul
  rw [g]
  unfold Line.kap; omega

theorem cash_ne16 (lX : C.line X) (ny : Y ≠ X) (nz : Z ≠ X)
    (ss : C.At Y s) (st : C.At Z t)
    (de : Dep (C.ln X) s e) (dk : Dep (C.ln X) t k)
    (h : K.cash X Y + (400 * (O.e * (C.ln X).p) + 802 * (C.ln X).p) < K.cash X Z) :
    (200 * (O.e * (C.ln X).p) + (C.ln X).p) ≤ (C.ln X).kap 200 k - (C.ln X).kap 200 e ∧ e ≠ k := by
  have dX := O.d_mul ((C.ln X).p : Int)
  have eX := O.e_two (C.ln X).p
  have a := K.gain10 lX ny ss de
  have b := K.gain10 lX nz st dk
  have p := (C.ln X).p_pos
  refine ⟨by omega, ?_⟩
  rintro rfl; omega

/-- In the low case the incoming path has a whole period of X in common
with Y.  Moreover Y's clock value seen from X comes from one of its
actual departures. -/
theorem low_arm16 (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y)
    (ds : Dep (C.ln X) s e) (dk : Dep (C.ln X) (C.ln Y).back k)
    (dt : Dep (C.ln Y) s f) (dh : Dep (C.ln Y) (C.ln X).back h)
    (nf : f ≠ h) (cost : (C.ln X).kap 200 e + (400 * (O.e * (C.ln X).p) + 802 * (C.ln X).p) < K.cash X Y)
    (spread : (200 * (O.e * (C.ln X).p) + (C.ln X).p) ≤ (C.ln X).kap 200 k - (C.ln X).kap 200 e) :
    (C.ln X).p < (C.ln Y).p ∧
    ((C.ln X).kap 200 k = K.cash X Y ∨ ∃ g, Dep (C.ln X) (C.ln Y).rev.back g ∧
      (C.ln X).kap 200 g = K.cash X Y) := by
  have dX := O.d_mul ((C.ln X).p : Int)
  have eX := O.e_two (C.ln X).p
  have dY := O.d_mul ((C.ln Y).p : Int)
  have eY := O.e_two (C.ln Y).p
  let n : C.Dir X := ⟨(C.ln Y).rev, Y, lY, ne.symm, Or.inr rfl⟩
  let ρ : Line.Run (C.ln X) (C.ln Y).rev := n.run lX
  have en : n.e.val = (C.ln Y).back := (C.ln Y).rev_rev ▸ rfl
  have hne := ρ.flip_dep dh
  obtain ⟨q, hq, eq, qk⟩ := (C.ln X).laps_of_cost (lo := e) (hi := k) (d :=
      200) (k := O.e) (by omega) (by rw [Int.mul_left_comm]; omega)
  have dm := O.d_mul ((C.ln X).p : Int)
  have em := O.e_two (C.ln X).p
  have lo := ρ.low (C.deep X lX) ds dk dt (by omega) hq eq (by omega)
  have hp := (C.ln X).p_pos
  have dk' : Dep (C.ln X) n.1.rev.back k := by change Dep _ n.e.val _; rwa [en]
  have pc : 200 * (O.d * (C.ln X).p) + (C.ln X).p ≤ (C.ln X).kap 200 k - (C.ln X).kap 200 e →
      (C.ln X).p < (C.ln Y).p := by
    intro bigger
    obtain ⟨q', ph', el', r'⟩ := (C.ln X).laps_of_cost (lo := e) (hi := k) (d :=
        200) (k := O.d) (by omega) (by rw [Int.mul_left_comm]; omega)
    have l' := ρ.low (C.deep X lX) ds dk dt (by omega) ph' el' (by omega)
    obtain ⟨t, rt⟩ := ρ.coarse_overlap dk' l' (by omega)
    exact Nat.lt_of_not_ge (fun h0 => Line.shorter R (ph'.add O.e) (C.differ _ _ lX lY ne).2 rt h0)
  let z : C.Dest X := ⟨_, Y, ne.symm, .inr ⟨lY, .inl rfl⟩⟩
  have z0 : z = n.e := Subtype.ext en.symm
  have val : K.cash X Y = K.val lX z :=
    K.eval lX ne.symm (.inr ⟨lY, .inl rfl⟩)
  have dep : (tree lX).D z = k := Dep.unique (z.dep lX).choose_spec dk
  have bb := K.gain10 lX ne.symm (.inr ⟨lY, .inl rfl⟩) dk
  by_cases same : (C.ln X).kap 200 k = K.cash X Y
  · exact ⟨pc (by omega), .inl same⟩
  have high : (C.ln X).kap 200 ((tree lX).D z) < K.val lX z := by
    rw [dep, ← val]; omega
  obtain ⟨m, dep0, top, ag⟩ := K.donor lX z high
  have mn : m = n := by
    by_cases ex : m = n
    · exact ex
    change (tree lX).D ((tree lX).e m) = _ at dep0
    have ff := (tree lX).off m
    have hσ : (tree lX).σ n ≤ q + O.e * (C.ln X).p := lo
    have pm := (tree lX).p_pos m
    rw [z0] at ag
    exact False.elim ((tree lX).only m n _ O.d ex ((tree lX).symm _ _ _ ag)
      (by omega) (by change _ < (tree lX).a m + O.d * (tree lX).p m at ff; omega) ((tree lX).cut_mono m (by change (O.d : Int) + O.d ≤ O.d + 2 * O.e; have := O.e_pos; unfold Old.d; omega)))
  subst m
  have dr : Dep (C.ln X) n.rev.e.val ((tree lX).D n.rev.e) := (n.rev.e.dep lX).choose_spec
  rw [n.e_rev] at dr
  have t1 : (C.ln X).kap 200 ((tree lX).D n.rev.e) = K.cash X Y := top.trans val.symm
  refine ⟨?_, .inr ⟨_, dr, t1⟩⟩
  by_cases c : 200 * (O.d * (C.ln X).p) + (C.ln X).p ≤ (C.ln X).kap 200 k - (C.ln X).kap 200 e
  · exact pc c
  exact spread_longer lX lY ne dk dr (by omega)

/-- An elevated departure provides two sightings with an exact difference.
The second cut need only reach the end of a single mark. -/
theorem force_at_other16 (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y)
    (nx : Z ≠ X) (ny : Z ≠ Y) (st : C.At Z s)
    (dk : Dep (C.ln X) (C.ln Y).back k) (ds : Dep (C.ln X) s e)
    (dt : Dep (C.ln Y) s f) (dh : Dep (C.ln Y) (C.ln X).rev.back h)
    (nf : f ≠ h) (high : K.cash X Y + (400 * (O.e * (C.ln X).p) + 802 * (C.ln X).p) < K.cash X Z) :
    ∃ (m : C.Dir X) (n : C.Dir Y) (b : Int),
      (C.ln X).kap 200 ((tree lX).D m.rev.e) = K.cash X Z ∧
      Line.Agree (C.ln X) s m.e.val ((tree lX).cut m (O.d + 2 * O.e)) ∧
      (tree lY).D n.e = f ∧ (tree lY).D n.rev.e = h ∧
      Line.Agree (C.ln Y) s n.e.val b ∧
      Line.Offset (C.ln X) (C.ln Y) s ((tree lX).cut m (O.d + 2 * O.e) - b) := by
  have dX := O.d_mul ((C.ln X).p : Int)
  have eX := O.e_two (C.ln X).p
  have dY := O.d_mul ((C.ln Y).p : Int)
  have eY := O.e_two (C.ln Y).p
  let z : C.Dest X := ⟨s, Z, nx, st⟩
  let φ := (C.ln X).kap 200
  have val : K.cash X Z = K.val lX z :=
    K.eval lX nx st
  have dep : (tree lX).D z = e := Dep.unique (z.dep lX).choose_spec ds
  have bx := K.gain10 lX nx st ds
  have by0 := K.gain10 lX ne.symm (.inr ⟨lY, .inl rfl⟩) dk
  have over : φ ((tree lX).D z) < K.val lX z := by
    rw [dep, ← val]
    by_cases he : φ e = K.cash X Z
    · exact False.elim (nf (forward_same lX lY ne dk ds dt dh (by unfold φ at he; omega)))
    · unfold φ at *; omega
  obtain ⟨m, a, b, g⟩ := K.donor lX z over
  obtain ⟨U, lu, ux, way⟩ := m.2
  have dm : Dep (C.ln X) m.val.back ((tree lX).D m.rev.e) := by
    rw [← m.e_rev]; exact (m.rev.e.dep lX).choose_spec
  have atM : C.At U m.1.back := by
    have f0 := way.rev.at_end C lu
    rwa [Line.rev_rev] at f0
  change φ ((tree lX).D m.rev.e) = _ at b
  rw [← val] at b
  have bym := K.gain10 lX ux atM dm
  have uy : U ≠ Y := by intro eq; rw [eq] at bym; unfold φ at b; omega
  let n : C.Dir Y := ⟨m.val, U, lu, uy, way⟩
  have dm' : Dep (C.ln Y) m.val.back ((tree lY).D n.rev.e) := by
    change Dep _ n.val.back _; rw [← n.e_rev]; exact (n.rev.e.dep lY).choose_spec
  have dj := forward_same lX lY ne dk dm dm' dh (by unfold φ at b; omega)
  have off := (tree lX).off m
  change (tree lX).D ((tree lX).e m) = _ at a
  rw [a, dep] at off
  have off' : e < (m.run lX).at ((m.run lX).q + O.d * m.val.p) := by
    change e < (m.run lX).at (m.run lX).q + O.d * m.val.p at off
    unfold Line.Run.at at off ⊢; omega
  obtain ⟨q, eq, vis⟩ := (m.run lX).lastMark (C.deep X lX) ds dk (by omega) off' (by
    change Line.Agree _ s m.val.rev.back ((m.run lX).at (m.run lX).q + (O.d + 2 * O.e) * m.val.p) at g
    apply g.mono; unfold Line.Run.at; omega)
  have os := (m.run lX).offset (n.run lY) vis
  obtain ⟨j,v⟩ := vis
  obtain ⟨lo,seen⟩ := (n.run lY).of_shows (s := s) (Nat.le_refl O.d)
    (q := q) ⟨j, fun i hi => (v i hi).2⟩
  have le := n.val.up_le_phase (v j (Nat.le_refl _)).2.1 lo
  change (n.run lY).q ≤ q at le
  let B := (n.run lY).at (q + O.d * n.val.p)
  have cut : (tree lY).D n.e < B := by
    have h := (tree lY).off n
    change (tree lY).D n.e < (n.run lY).at (n.run lY).q + O.d * n.val.p at h
    unfold B Line.Run.at at *; omega
  let u : C.Dest Y := ⟨s, Z, ny, st⟩
  have t1 : (tree lY).D u = f := Dep.unique (u.dep lY).choose_spec dt
  have path : (tree lY).agree u n.e B := seen
  refine ⟨m, n, B, b, g, ((tree lY).dep _ _ _ ((tree lY).symm _ _ _ path) cut).symm.trans t1, dj,seen, ?_⟩
  have tie : (tree lX).cut m (O.d + 2 * O.e) - B = (m.run lX).at q - (n.run lY).at q := by
    change (m.run lX).at (m.run lX).q + (O.d + 2 * O.e) * m.val.p - (n.run lY).at (q + O.d * m.val.p) = _
    rw [Int.add_mul]; unfold Line.Run.at; omega
  rw [tie]; exact os

def High16 (X Y Z : α) : Prop :=
  K.cash X Y + (400 * (O.e * (C.ln X).p) + 802 * (C.ln X).p) < K.cash X Z

theorem high_excludes16 (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y)
    (nx : Z ≠ X) (ny : Z ≠ Y) (st : C.At Z s)
    (high : K.High16 X Y Z) (other : K.High16 Y X Z ∨ K.High16 Y Z X) : False := by
  have dX := O.d_mul ((C.ln X).p : Int)
  have eX := O.e_two (C.ln X).p
  have dY := O.d_mul ((C.ln Y).p : Int)
  have eY := O.e_two (C.ln Y).p
  obtain ⟨k, dk⟩ := C.dep_exists lX ne.symm (.inr ⟨lY, .inl rfl⟩)
  obtain ⟨e, ds⟩ := C.dep_exists lX nx st
  obtain ⟨f, dt⟩ := C.dep_exists lY ny st
  obtain ⟨h, dh⟩ := C.dep_exists lY ne (.inr ⟨lX, .inr rfl⟩)
  have nf : f ≠ h := by
    rcases other with oh | ol
    · exact Ne.symm (K.cash_ne16 lY ne ny (.inr ⟨lX, .inr rfl⟩) st dh dt oh).2
    · exact (K.cash_ne16 lY ny ne st (.inr ⟨lX, .inr rfl⟩) dt dh ol).2
  obtain ⟨m,n,bY,tM,vM,a,b,r,os⟩ := K.force_at_other16 lX lY ne nx ny st dk ds dt dh nf high
  have hy := (C.ln Y).p_pos
  have cap := K.gain10 lY ny st dt
  have h0 := K.gain10 lY ne (.inr ⟨lX, .inr rfl⟩) dh
  rcases other with oh | ol
  · obtain ⟨k', dk'⟩ := C.dep_exists lY ne (.inr ⟨lX, .inl rfl⟩)
    obtain ⟨h', dh'⟩ := C.dep_exists lX ne.symm (.inr ⟨lY, .inr rfl⟩)
    have nf' := (K.cash_ne16 lX ne.symm nx (.inr ⟨lY, .inr rfl⟩) st dh' ds high).2.symm
    obtain ⟨m',n',bX,tM',vM',a',b',r',os'⟩ :=
      K.force_at_other16 lY lX ne.symm ny nx st dk' dt ds dh' nf' oh
    have tie := os.cancel os'
    have hx := K.gain10 lX ne.symm (.inr ⟨lY, .inr rfl⟩) dh'
    have mx : m ≠ n' := by
      intro eq; rw [eq,b'] at tM; unfold High16 at high; omega
    have my : m' ≠ n := by
      intro eq; rw [eq,b] at tM'; unfold High16 at oh; omega
    have sameX : (tree lX).D m.e = e := by
      let z : C.Dest X := ⟨s,Z,nx,st⟩
      have a0 : (tree lX).agree z m.e ((tree lX).cut m (O.d + 2 * O.e)) := vM
      have off := (tree lX).off m
      exact (((tree lX).dep _ _ _ ((tree lX).symm _ _ _ a0)
        (Int.lt_of_lt_of_le off ((tree lX).cut_mono m (by change (O.d:Int) ≤ _;omega)))).symm.trans
        (Dep.unique (z.dep lX).choose_spec ds))
    have sameY : (tree lY).D m'.e = f := by
      let z : C.Dest Y := ⟨s,Z,ny,st⟩
      have a0 : (tree lY).agree z m'.e ((tree lY).cut m' (O.d + 2 * O.e)) := vM'
      have off := (tree lY).off m'
      exact (((tree lY).dep _ _ _ ((tree lY).symm _ _ _ a0)
        (Int.lt_of_lt_of_le off ((tree lY).cut_mono m' (by change (O.d:Int) ≤ _;omega)))).symm.trans
        (Dep.unique (z.dep lY).choose_spec dt))
    have j := cut_before lX m n' mx (by omega) (sameX.trans a'.symm) vM r'
    have j' := cut_before lY m' n my (by omega) (sameY.trans a.symm) vM' r
    omega
  · obtain ⟨h', dh'⟩ := C.dep_exists lY ne (.inr ⟨lX, .inl rfl⟩)
    have nk := (K.cash_ne16 lX ne.symm nx (.inr ⟨lY, .inl rfl⟩) st dk ds high).2.symm
    have spread := (K.cash_ne16 lY ny ne st (.inr ⟨lX, .inl rfl⟩) dt dh' ol).1
    have room := (K.low_arm16 lY lX ne.symm dt dh' ds dk nk (by unfold High16 at ol; omega) spread).2
    have lim := clock_spread lY n.rev
    rw [Dir.rev_rev, a, b] at lim
    rcases room with k0 | ⟨g, dg, eq⟩
    · have dis := C.displays_of_cost (d := 200) (by omega) O.d lY dh' dt (by
        right; rw [Int.add_mul, Int.mul_left_comm, Int.mul_left_comm (O.d : Int)]; unfold High16 at ol; omega)
      obtain ⟨t, tt, ee⟩ := dis.dep C (Nat.le_refl _) lX lY ne ds
      exact (K.cash_ne16 lX ne.symm nx tt st ee ds high).2 rfl
    · have := Dep.unique dg dh
      subst g
      unfold High16 at ol; omega

/-- Two axes and one target cannot exhibit two simultaneous 16-lap separations. -/
theorem direct_symmetric16 (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y)
    (nx : Z ≠ X) (ny : Z ≠ Y) (st : C.At Z s)
    (ax : K.High16 X Y Z ∨ K.High16 X Z Y) (ay : K.High16 Y X Z ∨ K.High16 Y Z X) : False := by
  have dX := O.d_mul ((C.ln X).p : Int)
  have eX := O.e_two (C.ln X).p
  have dY := O.d_mul ((C.ln Y).p : Int)
  have eY := O.e_two (C.ln Y).p
  rcases ax with g | g
  · exact K.high_excludes16 lX lY ne nx ny st g ay
  rcases ay with f | f
  · exact K.high_excludes16 lY lX ne.symm ny nx st f (.inr g)
  obtain ⟨k, dk⟩ := C.dep_exists lX ne.symm (.inr ⟨lY, .inl rfl⟩)
  obtain ⟨e, ds⟩ := C.dep_exists lX nx st
  obtain ⟨a, dt⟩ := C.dep_exists lY ny st
  obtain ⟨b, db⟩ := C.dep_exists lY ne (.inr ⟨lX, .inl rfl⟩)
  have p := K.cash_ne16 lX nx ne.symm st (.inr ⟨lY, .inl rfl⟩) ds dk g
  have q := K.cash_ne16 lY ny ne st (.inr ⟨lX, .inl rfl⟩) dt db f
  exact Nat.lt_asymm (K.low_arm16 lX lY ne ds dk dt db q.2
    (by have := K.gain10 lX nx st ds; unfold High16 at g; omega) p.1).1
    (K.low_arm16 lY lX ne.symm dt db ds dk p.2
    (by have := K.gain10 lY ny st dt; unfold High16 at f; omega) q.1).1

theorem grid17 (lx : C.line X) (yx : Y ≠ X) (zx : Z ≠ X)
    (e : 20100 * (2 * O.e + 4) < dst (K.grid X Y) (K.grid X Z)) : K.High16 X Y Z ∨ K.High16 X Z Y := by
  have dX := O.d_mul ((C.ln X).p : Int)
  have eX := O.e_two (C.ln X).p
  have := K.spread lx yx zx (k := 2 * O.e + 5) (by omega)
  rw [Int.sub_mul, Int.mul_assoc, Int.add_mul, Int.mul_assoc 2] at this
  have := (C.ln X).p_pos
  unfold High16; omega

theorem grid_symm16 (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) (zx : Z ≠ X) (zy : Z ≠ Y)
    (e : 20100 * (2 * O.e + 4) < dst (K.grid X Y) (K.grid X Z)) : dst (K.grid Y X) (K.grid Y Z) ≤ 20100 * (2 * O.e + 4) := by
  obtain ⟨s, b⟩ := C.at_exists Z
  exact Int.le_of_not_gt fun h => K.direct_symmetric16 lx ly xy zx zy b (K.grid17 lx xy.symm zx e) (K.grid17 ly xy zy h)

end Policy
end Scene
end Paths
