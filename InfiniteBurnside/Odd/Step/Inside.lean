import InfiniteBurnside.Odd.Step.BehindLeft
import InfiniteBurnside.Odd.Step.Pieces

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# docs/odd.md, (6.7): only lines from inside are turned

`a → b` shows some copies of a later lap `W`, `a → u` keeps the first one and `b → z` the last one. Then no line of the chain has `g` laps on `a → b` of which
the first one begins with the copies or before, or the last one ends with them or behind. **Long runs are allowed.** `g` may be the lowest gate: for six laps
`15 ≤ g ≤ 17`.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X Y : Observer C} {a b c u z : Point C} {w : Int → A} {v g m i : Nat} {P D : List A} {h : Int}

noncomputable def tileOf {n : Line O} {q : Int} {H : List A} {x y : G} (st : Str O x y n q g H) : Tile O x y :=
  ⟨n, q, g, H, st.word.choose, st.phase, st.word.choose_spec, st.src⟩

/-- `g` laps of `X` on `a → b` fix the order of the departures. -/
theorem ordered {n : Line O} {q : Int} {H : List A} (hg : O.d ≤ g) (st : Str O (C.pt a.1) (C.pt b.1) n q g H) :
    (n = C.ln X.1 → raw X a + ((g : Int) - O.d) ≤ raw X b) ∧ (n = (C.ln X.1).rev → raw X b + ((g : Int) - O.d) ≤ raw X a) := by
  constructor
  · rintro rfl
    exact laps_forward (tileOf st) rfl hg
  · rintro rfl
    exact laps_forward (tileOf st).flip (Line.rev_rev _) hg

/-- **Behind a turn about another wide line** a point is not far from `b` on the side of `a`, seen from a left line. -/
theorem LeftLine.next [Ungapped O] [Narrow O] (K : Policy C) (hg : 2 * O.d + 3 ≤ g) (hh : (O.d : Int) + 3 ≤ h) (l : LeftLine g a b P X)
    (no : ¬ LeftLine g a b P Y) (far : (g : Int) + 3 < dst (raw Y a) (raw Y b)) (sp : (views111 K).Spent h a b Y c) :
    (views111 K).Kept (2 * (O.d + 3)) a b X c := by
  have ne : X ≠ Y := by rintro rfl; exact no l
  obtain ⟨n, q, H, wx, sx, low⟩ := l
  obtain ⟨m, t, J, wy, sy⟩ := wide_laps (show O.d ≤ g by omega) (by omega : (g : Int) + 4 ≤ dst (raw Y a) (raw Y b))
  have high : P.length < J.length := Nat.lt_of_not_ge fun le => no ⟨m, t, J, wy, sy, le⟩
  obtain ⟨o1, o2⟩ := ordered (X := X) (show O.d ≤ g by omega) sx
  have ca := point_cost10 K X a
  have cb := point_cost10 K X b
  have cc := point_cost10 K X c
  have shut : (∃ q' H', Str O (C.pt b.1) (C.pt c.1) n.rev q' O.d H') → False := by
    intro sc
    have s := LeftLine.behind (show O.d ≤ g by omega) ne wx wy sx low sy high sc
    have p := same_price (X := Y) (u := a) (v := c) K (by
      rcases wy with rfl | rfl
      · exact .inr s
      · rw [Line.rev_rev] at s; exact .inl s)
    have f : h < dst (K.lap Y.1 a.1) (K.lap Y.1 c.1) := sp.far
    omega
  change (K.lap X.1 a.1 < K.lap X.1 b.1 → K.lap X.1 b.1 ≤ K.lap X.1 c.1 + 2 * ((O.d : Int) + 3)) ∧
    (K.lap X.1 b.1 < K.lap X.1 a.1 → K.lap X.1 c.1 ≤ K.lap X.1 b.1 + 2 * ((O.d : Int) + 3))
  constructor
  · intro lt
    apply Int.le_of_not_gt
    intro out
    rcases wx with e | e
    · subst e
      have bl := block3 (X := X) (a := c) (b := b) (k := O.d) (Nat.le_refl _) (i := raw X c + 3) (Int.le_refl _) (by omega)
      have ph : (C.ln X.1).Phase ((raw X c + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
      obtain ⟨H', s⟩ := Str.of_shows (a := C.pt b.1) ⟨(C.ln X.1).rev_phase (ph.add (O.d : Int)), 0, fun _ _ => bl.flip ph⟩
      exact shut ⟨_, H', s⟩
    · have := o2 e; omega
  · intro lt
    apply Int.le_of_not_gt
    intro out
    rcases wx with e | e
    · have := o1 e; omega
    · subst e
      have bl := block3 (X := X) (a := b) (b := c) (k := O.d) (Nat.le_refl _) (i := raw X b + 3) (Int.le_refl _) (by omega)
      have ph : (C.ln X.1).Phase ((raw X b + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
      obtain ⟨H', s⟩ := Str.of_shows (a := C.pt b.1) ⟨ph, 0, fun _ _ => bl⟩
      exact shut ⟨_, H', by rw [Line.rev_rev]; exact s⟩

/-- A point which keeps the first copy is read like `b`, up to `d + 3`. -/
theorem LeftLine.start [Ungapped O] [Narrow O] (K : Policy C) (hg : O.d ≤ g) (L : Late R w v) (l : LeftLine g a b P X)
    (rb : Rch O (C.pt a.1) P w (C.pt b.1) v) (ru : Rch O (C.pt a.1) P w (C.pt u.1) v) : (views111 K).Kept (2 * (O.d + 3)) a b X u := by
  obtain ⟨n, q, H, wx, sx, low⟩ := l
  obtain ⟨e, ⟨_, r1⟩, ⟨_, r2⟩⟩ := kept_departure L (wx.cur X.2) hg sx low rb ru
  obtain ⟨_, r1⟩ := r1 _ (Nat.le_refl _)
  obtain ⟨_, r2⟩ := r2 _ (Nat.le_refl _)
  have s : NoReturn.Same n (C.pt b.1) (C.pt u.1) := ⟨e, _, _, r1, r2⟩
  have p := same_price (X := X) (u := b) (v := u) K (by
    rcases wx with rfl | rfl
    · exact .inl s
    · exact .inr s)
  change (K.lap X.1 a.1 < K.lap X.1 b.1 → K.lap X.1 b.1 ≤ K.lap X.1 u.1 + 2 * ((O.d : Int) + 3)) ∧
    (K.lap X.1 b.1 < K.lap X.1 a.1 → K.lap X.1 u.1 ≤ K.lap X.1 b.1 + 2 * ((O.d : Int) + 3))
  unfold dst at p
  omega

/-- **(6.7) Only lines from inside are turned.** The chain may have any length, and `W` may have runs of any length. -/
theorem only_inside [Ungapped O] [Narrow O] (K : Policy C) (hh : Reading.Views.Roomy (O.d + 3) (K.top + 4) h) (g1 : 2 * O.d + 3 ≤ g)
    (g2 : g ≤ 2 * O.d + 4) (L : Late R w v) (m1 : 1 ≤ m)
    (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D))
    (hu : Rch O (C.pt a.1) P w (C.pt u.1) v) (hz : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) v)
    (q : (views111 K).Sequence h a b u z i) :
    (views111 K).ChainOf h (fun X => ¬ LeftLine g a b P X ∧ ¬ RightLine g a b D X) a b u z i := by
  have vm : v ≤ m * v := Nat.le_mul_of_pos_left v m1
  have rb : Rch O (C.pt a.1) P w (C.pt b.1) v := Rch.mono ⟨D, base⟩ vm
  have ra : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt a.1) v := by
    have all : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt a.1) (m * v) := by
      refine ⟨S.winv P, ?_⟩
      rw [reflect O, base, S.winv_append, S.winv_append, List.append_assoc]
      congr 2
      rw [← rv_copies (S := S) (m := m) L.per (m * v)]; congr 2; omega
    exact all.mono vm
  have top := K.top_ge
  have low := K.low_ge
  have de : O.d = O.e + 1 := rfl
  have room : (O.d : Int) + 3 ≤ h := by have := hh.five; have := hh.two; omega
  have up : g < K.top + 1 := by have := hh.wide; omega
  refine Reading.Views.Sequence.only_inside hh (s := g + 3) (by omega) (by omega) ?_ ?_ ?_ ?_ q
  · exact fun X _ l => l.start K (by omega) L rb hu
  · exact fun X Y c _ l no far sp => l.next K g1 room no far sp
  · exact fun X _ l => LeftLine.start K (by omega) (reversed_late L) l ra hz
  · exact fun X Y c _ l no far sp => LeftLine.next K g1 room l no far sp

end Paths.Scene.Measure
