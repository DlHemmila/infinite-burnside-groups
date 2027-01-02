import InfiniteBurnside.Odd.Frame.Views
import InfiniteBurnside.Odd.Frame.LostThree

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Error `d + 3`, thresholds `d + 4` and `top + 4`, from width three

The lemmas of `BothEnds`, `RawTransfer`, `Crossing`, `MeetArms` and `SceneReadings` with width 3.
Nothing here restricts the lengths of the runs.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X Y : Observer C} {a b c z : Point C} {s : Nat → G} {e f g i : Int} {k : Nat}
    [Ungapped O] [W : Narrow O]

omit [Ungapped O] in
private theorem gap3 {L : Line O} {r i : Int} (w : L.width e r ≤ 3) (lo : L.up e + 3 ≤ i) (hi : i + k < L.up f) :
    -r ≤ i * L.p ∧ i * L.p + (k : Int) * L.p ≤ f := by
  unfold Line.width at w
  have a := L.up_iff (i := -r) (y := i)
  have b := L.up_iff (i := f) (y := i + k)
  rw [Int.add_mul] at b
  omega

/-- A price is at most `d + 3` above every departure of the target. -/
theorem budget10 (K : Policy C) {j : α} (ne : j ≠ X.1) (atJ : C.At j s) (dep : Dep (C.ln X.1) s e) :
    (C.ln X.1).up e ≤ K.lap X.1 j ∧ K.lap X.1 j ≤ (C.ln X.1).up e + (O.d + 3) := by
  obtain ⟨r, hr⟩ := Policy.opposite_dep X.2 ne atJ
  have h := K.fullRange X.2 ne atJ dep hr
  have w := W.three _ _ _ _ dep hr
  unfold Line.width at h w
  omega

theorem point_cost10 (K : Policy C) (X : Observer C) (z : Point C) :
    raw X z ≤ K.lap X.1 z.1 ∧ K.lap X.1 z.1 ≤ raw X z + (O.d + 3) :=
  budget10 K (point_ne z X) (.inl ⟨z.2, rfl⟩) (point_dep X z)

theorem line_cost10 (K : Policy C) (ne : X ≠ Y) :
    sight X Y ≤ K.lap X.1 Y.1 ∧ K.lap X.1 Y.1 ≤ sight X Y + (O.d + 3) :=
  budget10 K (distinct ne.symm) (Coord.back_at Y.2) (line_dep ne)

omit [Ungapped O] in
/-- Departures `4 + k` apart show `k` laps. -/
theorem positive3 (hk : O.d ≤ k) (ne : X ≠ Y)
    (hx : Dep (C.ln X.1) (C.ln Y.1).back e) (hz : Dep (C.ln X.1) (fun _ => C.pt z.1) f)
    (far : (C.ln X.1).up e + 4 + k ≤ (C.ln X.1).up f) :
    ∃ q, Line.Shows (C.ln Y.1).back (C.ln X.1) q k (C.pt z.1) := by
  obtain ⟨r, hr⟩ := Policy.opposite_dep X.2 (distinct ne).symm (Coord.back_at Y.2)
  have w := W.three _ _ _ _ hx hr
  obtain ⟨a, t⟩ := hr
  obtain ⟨b, j⟩ := hz
  obtain ⟨_, u⟩ := j b (Nat.le_refl _)
  obtain ⟨lo, hi⟩ := gap3 (k := k) (f := f) w (i := (C.ln X.1).up e + 3) (by omega) (by omega)
  have ph : (C.ln X.1).Phase (((C.ln X.1).up e + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
  exact ⟨_, ph, a, fun i h => Line.bridge (t i h).choose_spec u ph lo hi hk⟩

omit [Ungapped O] in
theorem negative3 (hk : O.d ≤ k)
    (hx : Dep (C.ln X.1) (C.ln Y.1).back e) (hz : Dep (C.ln X.1) (fun _ => C.pt z.1) f)
    (far : (C.ln X.1).up f + 4 + k ≤ (C.ln X.1).up e) :
    ∃ q, Line.Shows (C.ln Y.1).back (C.ln X.1).rev q k (C.pt z.1) := by
  obtain ⟨r, hr⟩ := Policy.opposite_dep X.2 (point_ne z X) (.inl ⟨z.2, rfl⟩)
  have w := W.three _ _ _ _ hz hr
  obtain ⟨a, t⟩ := hx
  obtain ⟨b, j⟩ := hr
  obtain ⟨_, u⟩ := j b (Nat.le_refl _)
  obtain ⟨lo, hi⟩ := gap3 (k := k) (f := e) w (i := (C.ln X.1).up f + 3) (by omega) (by omega)
  have ph : (C.ln X.1).Phase (((C.ln X.1).up f + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
  exact ⟨_, (C.ln X.1).rev_phase (ph.add k), a, fun i h =>
    (Line.bridge u (t i h).choose_spec ph lo hi hk).flip ph⟩

theorem thin10 (K : Policy C) (ne : X ≠ Y) (h : O.d + 4 ≤ dst (sight X Y) (raw X z)) :
    dst (sight Y X) (raw Y z) ≤ O.d + 3 ∧ dst (K.lap Y.1 X.1) (K.lap Y.1 z.1) ≤ O.d + 3 := by
  have transfer : ∃ t, C.At X.1 t ∧ Dep (C.ln Y.1) t (atPoint Y z) := by
    unfold dst sight raw at h
    by_cases g : (C.ln X.1).up (atLine X Y) + 4 + O.d ≤ (C.ln X.1).up (atPoint X z)
    · obtain ⟨q, showing⟩ := positive3 (Nat.le_refl _) ne (line_dep ne) (point_dep X z) g
      have side : C.Way X.1 (C.ln X.1) := .inl rfl
      exact ⟨_, side.at_end C X.2, redirect X.2 Y.2 (distinct ne) side showing (point_dep Y z)⟩
    · obtain ⟨q, showing⟩ := negative3 (Nat.le_refl _) (line_dep ne) (point_dep X z) (by omega)
      have side : C.Way X.1 (C.ln X.1).rev := .inr rfl
      exact ⟨_, side.at_end C X.2, redirect X.2 Y.2 (distinct ne) side showing (point_dep Y z)⟩
  obtain ⟨t, atX, dp⟩ := transfer
  have h1 := budget10 K (X := Y) (distinct ne) atX dp
  have h2 := point_cost10 K Y z
  have h3 := line_cost10 K ne.symm
  unfold raw at h2 ⊢
  unfold dst
  omega

theorem agree10 (ne : X ≠ Y)
    (h : sight X Y + (O.d + 4) ≤ raw X a ∧ sight X Y + (O.d + 4) ≤ raw X b ∨ raw X a + (O.d + 4) ≤ sight X Y ∧ raw X b + (O.d + 4) ≤ sight X Y) :
    raw Y a = raw Y b := by
  unfold raw sight at h
  unfold raw
  apply congrArg
  rcases h with h | h
  · have view : C.Way X.1 (C.ln X.1) := .inl rfl
    obtain ⟨q, h1⟩ := positive3 (Nat.le_refl _) ne (line_dep ne) (point_dep X a) (by omega)
    obtain ⟨r, h2⟩ := positive3 (Nat.le_refl _) ne (line_dep ne) (point_dep X b) (by omega)
    exact Dep.unique (redirect X.2 Y.2 (distinct ne) view h1 (point_dep Y a))
      (redirect X.2 Y.2 (distinct ne) view h2 (point_dep Y b))
  · have view : C.Way X.1 (C.ln X.1).rev := .inr rfl
    obtain ⟨q, h1⟩ := negative3 (Nat.le_refl _) (line_dep ne) (point_dep X a) (by omega)
    obtain ⟨r, h2⟩ := negative3 (Nat.le_refl _) (line_dep ne) (point_dep X b) (by omega)
    exact Dep.unique (redirect X.2 Y.2 (distinct ne) view h1 (point_dep Y a))
      (redirect X.2 Y.2 (distinct ne) view h2 (point_dep Y b))

/-- `top + 4` laps between the departures show `top` laps, and then the prices agree. -/
theorem fixed35 (K : Policy C) (ne : X ≠ Y) (h : K.top + 4 ≤ dst (sight X Y) (raw X z)) :
    K.lap Y.1 X.1 = K.lap Y.1 z.1 := by
  have big : O.d ≤ K.top := by have := K.low_ge; have := K.top_ge; omega
  have seen : C.Displays Y.1 X.1 K.top (fun _ => C.pt z.1) := by
    unfold dst sight raw at h
    by_cases g : (C.ln X.1).up (atLine X Y) + 4 + K.top ≤ (C.ln X.1).up (atPoint X z)
    · obtain ⟨_, v⟩ := positive3 (k := K.top) (by omega) ne (line_dep ne) (point_dep X z) g
      exact ⟨_, _, .inl rfl, 0, fun _ _ => v⟩
    · obtain ⟨_, v⟩ := negative3 (k := K.top) (by omega) (line_dep ne) (point_dep X z) (by omega)
      exact ⟨_, _, .inr rfl, 0, fun _ _ => v⟩
  have eq := K.freeze Y.2 X.2 (distinct ne.symm) (point_ne z Y) (.inl ⟨z.2, rfl⟩) seen
  unfold Policy.lap
  rw [eq]

/-- The departures of a target, read from both ends. -/
def Band3 (X : Observer C) (s : Nat → G) (i : Int) : Prop :=
  ∃ u v, Dep (C.ln X.1) s u ∧ Dep (C.ln X.1).rev s v ∧ (C.ln X.1).up (-v) ≤ i + 3 ∧ i ≤ (C.ln X.1).up u

omit [Ungapped O] in
theorem raw_band3 (X : Observer C) (a : Point C) : Band3 X (fun _ => C.pt a.1) (raw X a) := by
  obtain ⟨v, hv⟩ := Policy.opposite_dep X.2 (point_ne a X) (.inl ⟨a.2, rfl⟩)
  have h := W.three _ _ _ _ (point_dep X a) hv
  unfold Line.width at h
  exact ⟨_, _, point_dep X a, hv, by unfold raw; omega, Int.le_refl _⟩

omit [Ungapped O] in
theorem sight_band3 (ne : X ≠ Y) : Band3 X (C.ln Y.1).back (sight X Y) := by
  obtain ⟨v, hv⟩ := Policy.opposite_dep X.2 (distinct ne.symm) (Coord.back_at Y.2)
  have h := W.three _ _ _ _ (line_dep ne) hv
  unfold Line.width at h
  exact ⟨_, _, line_dep ne, hv, by unfold sight; omega, Int.le_refl _⟩

theorem Band3.cost (K : Policy C) (h : Band3 X (fun _ => C.pt a.1) i) :
    i ≤ K.lap X.1 a.1 ∧ K.lap X.1 a.1 ≤ i + (O.d + 3) := by
  obtain ⟨u, v, p, q, r, t⟩ := h
  have := K.fullRange X.2 (point_ne a X) (.inl ⟨a.2, rfl⟩) p q
  omega

omit [Ungapped O] W in
theorem Band3.up {s : Nat → G} (h : Band3 X s e) (j : Band3 X (fun _ => C.pt a.1) f) (hk : O.d ≤ k) (lim : e + 4 + k ≤ f) :
    ∃ i₀ : Nat, ∃ q, (C.ln X.1).Phase q ∧ ∀ n, i₀ ≤ n → (C.ln X.1).Block (s n) (C.pt a.1) q k := by
  obtain ⟨u, v, l, ⟨i, di⟩, b, c⟩ := h
  obtain ⟨u', v', ⟨m, fm⟩, q, _, c'⟩ := j
  have lo := Line.up_iff.mp b
  have hi := (C.ln X.1).up_iff (i := u') (y := e + 3 + k)
  rw [Int.add_mul] at hi
  have ph : (C.ln X.1).Phase ((e + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
  exact ⟨i, _, ph, fun n hn => Line.bridge (di n hn).choose_spec (fm m (Nat.le_refl _)).choose_spec ph lo (by omega) hk⟩

omit [Ungapped O] W in
theorem Band3.down {s : Nat → G} (h : Band3 X s e) (j : Band3 X (fun _ => C.pt a.1) f) (hk : O.d ≤ k) (lim : f + 4 + k ≤ e) :
    ∃ i₀ : Nat, ∃ q, (C.ln X.1).rev.Phase q ∧ ∀ n, i₀ ≤ n → (C.ln X.1).rev.Block (s n) (C.pt a.1) q k := by
  obtain ⟨u, _, ⟨i, di⟩, _, _, p⟩ := h
  obtain ⟨_, _, _, ⟨m, fm⟩, r, _⟩ := j
  have lo := Line.up_iff.mp r
  have hi := (C.ln X.1).up_iff (i := u) (y := f + 3 + k)
  rw [Int.add_mul] at hi
  have ph : (C.ln X.1).Phase ((f + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
  exact ⟨i, _, (C.ln X.1).rev_phase (ph.add k), fun n hn =>
    (Line.bridge (fm m (Nat.le_refl _)).choose_spec (di n hn).choose_spec ph lo (by omega) hk).flip ph⟩

theorem Band3.matching (ne : X ≠ Y) (l : Band3 X (fun _ => C.pt a.1) i) (r : Band3 X (fun _ => C.pt b.1) i)
    (sep : O.d + 4 ≤ dst (sight X Y) i) : raw Y a = raw Y b := by
  have j := sight_band3 ne
  unfold raw
  apply congrArg
  unfold dst at sep
  by_cases g : sight X Y + (O.d + 4) ≤ i
  · have w : C.Way X.1 (C.ln X.1) := .inl rfl
    obtain ⟨i₀, _, ph, k⟩ := j.up l (Nat.le_refl _) (by omega)
    obtain ⟨i₁, _, ph', t⟩ := j.up r (Nat.le_refl _) (by omega)
    exact (redirect X.2 Y.2 (distinct ne) w ⟨ph, i₀, k⟩ (point_dep Y a)).unique
      (redirect X.2 Y.2 (distinct ne) w ⟨ph', i₁, t⟩ (point_dep Y b))
  · have w : C.Way X.1 (C.ln X.1).rev := .inr rfl
    obtain ⟨i₀, _, ph, k⟩ := j.down l (Nat.le_refl _) (by omega)
    obtain ⟨i₁, _, ph', t⟩ := j.down r (Nat.le_refl _) (by omega)
    exact (redirect X.2 Y.2 (distinct ne) w ⟨ph, i₀, k⟩ (point_dep Y a)).unique
      (redirect X.2 Y.2 (distinct ne) w ⟨ph', i₁, t⟩ (point_dep Y b))

theorem Paused.pin3 (h : Paused X a b) : ∃ i, Band3 X (fun _ => C.pt a.1) i ∧ Band3 X (fun _ => C.pt b.1) i := by
  obtain ⟨_, w, i, p, q⟩ := h
  rcases w with rfl | rfl
  · have e : raw X a = raw X b := congrArg (C.ln X.1).up (((point_dep X a).unique p).trans (q.unique (point_dep X b)))
    exact ⟨_, raw_band3 X a, by rw [e]; exact raw_band3 X b⟩
  · have l := W.three _ _ _ _ (point_dep X a) p
    have r := W.three _ _ _ _ (point_dep X b) q
    unfold Line.width at l r
    exact ⟨(C.ln X.1).up (-i) - 3, ⟨_, _, point_dep X a, p, by omega, by omega⟩, ⟨_, _, point_dep X b, q, by omega, by omega⟩⟩

omit [Ungapped O] in
/-- A bridge across prescribed whole laps. -/
theorem block3 {i : Int} (large : O.d ≤ k) (l : raw X a + 3 ≤ i) (r : i + k < raw X b) :
    (C.ln X.1).Block (C.pt a.1) (C.pt b.1) (i * (C.ln X.1).p) k := by
  obtain ⟨v, hv⟩ := Policy.opposite_dep X.2 (point_ne a X) (.inl ⟨a.2, rfl⟩)
  have w := W.three _ _ _ _ (point_dep X a) hv
  obtain ⟨s, hs⟩ := hv
  obtain ⟨_, t⟩ := hs s (Nat.le_refl _)
  obtain ⟨q, hq⟩ := point_dep X b
  obtain ⟨_, f⟩ := hq q (Nat.le_refl _)
  obtain ⟨lo, hi⟩ := gap3 (k := k) (f := atPoint X b) w (i := i) l r
  exact Line.bridge t f ⟨_, rfl⟩ lo hi large

theorem Exposed3.shared (p : Reading.Beyond (O.d + 4) (raw X a) (raw X b) (raw X c)) :
    ∃ L, C.Way X.1 L ∧ Tied L (C.pt a.1) (C.pt b.1) (C.pt c.1) := by
  let L := C.ln X.1
  rcases p with l | r
  · let i := raw X c + 3
    have f : L.Phase (i * L.p) := ⟨_, rfl⟩
    have ll (v : Point C) (h : raw X c + (O.d + 4) ≤ raw X v) :
        ∃ P, Str O (C.pt v.1) (C.pt c.1) L.rev (-(i * L.p + O.d * L.p)) O.d P := by
      have k := block3 (X := X) (a := c) (b := v) (k := O.d) (Nat.le_refl _) (i := i) (Int.le_refl _) (by unfold i; omega)
      exact Str.of_shows ⟨L.rev_phase (f.add O.d), 0, fun _ _ => k.flip f⟩
    obtain ⟨P, x⟩ := ll a (by omega)
    obtain ⟨Q, y⟩ := ll b (by omega)
    exact ⟨L.rev.rev, .inl L.rev_rev, Shared.tied ⟨_, _, _, x, y⟩⟩
  · let j := max (raw X a) (raw X b) + 3
    have g : L.Phase (j * L.p) := ⟨_, rfl⟩
    have rr (v : Point C) (h : raw X v + 3 ≤ j) : ∃ P, Str O (C.pt v.1) (C.pt c.1) L (j * L.p) O.d P := by
      have k := block3 (X := X) (a := v) (b := c) (k := O.d) (Nat.le_refl _) h (by unfold j; omega)
      exact Str.of_shows ⟨g, 0, fun _ _ => k⟩
    obtain ⟨P, x⟩ := rr a (by unfold j; omega)
    obtain ⟨Q, y⟩ := rr b (by unfold j; omega)
    exact ⟨L.rev, .inr rfl, Shared.tied ⟨_, _, _, x, y⟩⟩

theorem conflict3 (ne : X ≠ Y) (p : Reading.Beyond (O.d + 4) (raw X a) (raw X b) (raw X c))
    (q : Reading.Beyond (O.d + 4) (raw Y a) (raw Y b) (raw Y c)) : Paused X a b ∨ Paused Y a b := by
  obtain ⟨L, w, t⟩ := Exposed3.shared p
  obtain ⟨M, v, r⟩ := Exposed3.shared q
  have di : L.Differ M := by
    have h := C.differ _ _ X.2 Y.2 (distinct ne)
    rcases w with rfl | rfl <;> rcases v with rfl | rfl
    · exact h
    · exact h.rev_right
    · exact h.rev_left
    · exact h.rev_left.rev_right
  exact (Tied.compare di (w.cur X.2) (v.cur Y.2) t r).imp (fun h => ⟨_, w, h⟩) (fun h => ⟨_, v, h⟩)

/-- **The rules of `Views` hold, with error `d + 3` and freeze `top + 4`, in the groups where every line loses fewer
than three laps.** -/
noncomputable def views111 (K : Policy C) : Reading.Views (O.d + 3) (K.top + 4) (Observer C) (Point C) where
  r := raw
  p := fun X z => K.lap X.1 z.1
  D := sight
  P := fun X Y => K.lap X.1 Y.1
  band := fun X z i => Band3 X (fun _ => C.pt z.1) i
  cost := point_cost10 K
  line := fun _ _ ne => line_cost10 K ne
  thin := fun _ _ _ ne h => thin10 K ne h
  side := fun _ _ _ _ ne h => agree10 ne h
  freeze := fun _ _ _ ne h => fixed35 K ne h
  raw_band := raw_band3
  band_cost := fun _ _ _ h => h.cost K
  band_low := fun X z _ h => by
    obtain ⟨u, v, p, _, _, t⟩ := h
    have e := p.unique (point_dep X z)
    rw [e] at t; exact t
  band_side := fun _ _ _ _ _ ne ha hb h => ha.matching ne hb h
  conflict := fun X Y a b c ne h k => (conflict3 (X := X) (Y := Y) (a := a) (b := b) (c := c) ne h k).imp
    (fun q => q.pin3) (fun q => q.pin3)

end Paths.Scene.Measure
