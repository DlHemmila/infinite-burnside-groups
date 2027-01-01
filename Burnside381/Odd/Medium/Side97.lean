import Burnside381.Odd.Medium.Hide97
import Burnside381.Odd.Frame.ArmLost

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # Step (6.1): no observer is misled by a target that agrees through lap 11 of the third copy -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Words (Per)
open Clock
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int} {g : G}

/-- The line of the first run is not the observer. -/
theorem away (d : O.d = 6) {g z : G} {L : Line O} {q : Int} {H : List A} {s₀ : Nat}
    (way : C.Way X.1 L) (sp : Spot R w v U k x s y) (x1 : 1 ≤ x) (hs : (s₀ : Int) = s)
    (st : Str O g z L q 36 H) (low : H.length ≤ P.length)
    (stop : (H.length : Int) + ((36 * L.p : Nat) : Int) < P.length + s + ((6 * U.length : Nat) : Int))
    (f : Mounted97 C g z) (fV : f.B.L.V = U) (fk : f.B.k = k) (fP : f.B.P = P ++ seg w 0 s₀) : f.X ≠ X := by
  intro same
  have sz := sp.size
  have u0 := sp.pos
  have cl := way.cur X.2
  have k7 := Nat.mul_le_mul_right U.length (show 6 ≤ k by omega)
  obtain ⟨T, w1⟩ := st.word
  let I : Tile O g z := ⟨L, q, 36, H, T, st.phase, w1, st.src⟩
  have wy := f.way
  rw [same] at wy
  have cases : f.B.L = L ∨ f.B.L = L.rev := by
    rcases way with h | h <;> rcases wy with h' | h'
    · exact .inl (h'.trans h.symm)
    · exact .inr (by rw [h', h])
    · exact .inr (by rw [h', h, Line.rev_rev])
    · exact .inl (h'.trans h.symm)
  have home97 := f.B.home97 (by omega)
  obtain ⟨j₀, home97⟩ := home97
  rcases cases with e | e
  · -- both runs point to one end
    have e38 : wpow L.V 36 = wpow L.V O.d ++ wpow L.V 30 := by rw [← wpow_add, d]
    have w2 : O.pref (g⁻¹ * z) = H ++ (wpow L.V O.d ++ (wpow L.V 30 ++ T)) := by
      rw [w1, e38]; simp only [List.append_assoc]
    obtain ⟨j₁, hj⟩ := Line.to_end st.phase w2 st.src (P.length + s₀ + 6 * U.length)
    obtain ⟨r, r1, _, _, pr⟩ := hj (j₀ + j₁) (by omega)
    have h := home97 (j₀ + j₁) (by omega)
    rw [e] at h
    have p0 := L.p_pos
    have rp : r ≤ r * L.p := Nat.le_mul_of_pos_right r p0
    have st' : Str O g (L.rev.back (j₀ + j₁)) L q r H := ⟨st.phase, ⟨_, pr⟩, st.src⟩
    obtain ⟨T', h⟩ := f.B.less (show 6 ≤ f.B.k by omega) h
    have reach : Rch O g P w (L.rev.back (j₀ + j₁)) (s₀ + 6 * U.length) := by
      refine ⟨T', ?_⟩
      rw [← h, fP, fV, seg_add, Int.zero_add, hs, sp.seven]
      simp only [List.append_assoc]
    exact sp.clash d cl fun i h1 h2 => onWord st' reach (by omega) (by omega) (by omega) (by omega)
  · -- the runs point to different ends
    rw [e, Line.rev_rev] at home97
    obtain ⟨j₁, other⟩ := I.homeR97 (by show O.d ≤ 36; omega)
    have h1 := home97 (j₀ + j₁) (by omega)
    have h2 := other (j₀ + j₁) (by omega)
    have h1 : f.B.P ++ wpow f.B.L.V f.B.k <+: O.pref (g⁻¹ * L.back (j₀ + j₁)) := h1
    have base : f.B.P ++ wpow f.B.L.V f.B.k <+: O.pref (g⁻¹ * z) := f.B.front_base
    have ib : H ++ wpow L.V 36 <+: O.pref (g⁻¹ * z) := I.front_base
    have h3 : I.front 36 (L.back (j₀ + j₁)) := (before_take97 ib base (by
      rw [fP, fV, fk]
      simp only [List.length_append, length_wpow, length_seg, L.length_V]
      omega)).trans h1
    have bl := I.cross h2 h3 (Nat.le_refl 36) (Nat.le_refl 36) (m := 6) (by show 36 + 6 ≤ 36 + 36; decide) (by omega)
    obtain ⟨E, F, e1, _⟩ := bl
    rw [show (L.back (j₀ + j₁))⁻¹ * L.back (j₀ + j₁) = 1 by group, O.pref_one] at e1
    have := congrArg List.length e1
    rw [List.length_append, List.length_append, length_wpow, L.length_V] at this
    have p0 := L.p_pos
    simp only [List.length_nil] at this
    omega

/-- Different prices come from different readings. -/
theorem value_ne [Ungapped O] (d : O.d = 6) (ne : (policy97 C d).lap X.1 b.1 ≠ (policy97 C d).lap X.1 c.1) :
    Gates.value (tree X.2) Gates.law97.law ((C.ln X.1).kap 200) (address X b) ≠
      Gates.value (tree X.2) Gates.law97.law ((C.ln X.1).kap 200) (address X c) := by
  intro e
  apply ne
  unfold Policy.lap
  rw [(policy97 C d).eval X.2 (point_ne b X) (.inl ⟨b.2, rfl⟩),
    (policy97 C d).eval X.2 (point_ne c X) (.inl ⟨c.2, rfl⟩), policy97_val, policy97_val]
  have : Gates.value (tree X.2) Gates.law97.law ((C.ln X.1).kap 200) ⟨fun _ => C.pt b.1, b.1, point_ne b X, .inl ⟨b.2, rfl⟩⟩ =
    Gates.value (tree X.2) Gates.law97.law ((C.ln X.1).kap 200) ⟨fun _ => C.pt c.1, c.1, point_ne c X, .inl ⟨c.2, rfl⟩⟩ := e
  rw [this]

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Tight (dst)
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b c u z : Point C} {w : Int → A} {v k m : Nat} {x s y : Int} {P D U : List A}

/-- `a → b` shows six copies of the later lap `W`, which has no run of 26 laps or more. -/
structure Stage (R : Ranks O) (g x : G) (P : List A) (w : Int → A) (v : Nat) (D : List A) : Prop where
  late : Late R w v
  cap : NoLong R w
  base : O.pref (g⁻¹ * x) = P ++ (seg w 0 (6 * v) ++ D)

theorem Stage.flip {g x : G} (T : Stage R g x P w v D) : Stage R x g (S.winv D) (rv S.bar w) v (S.winv P) := by
  refine ⟨reversed_late T.late, T.cap.reverse, ?_⟩
  rw [reflect O, T.base, S.winv_append, S.winv_append, List.append_assoc]
  congr 2
  rw [← rv_copies (S := S) (m := 6) T.late.per (6 * v)]; congr 2; omega

theorem Stage.reach {g x : G} (T : Stage R g x P w v D) : Rch O g P w x (6 * v) := ⟨D, T.base⟩

/-- The one-sided lemma, with the run of the observer on the left instead of a target that misses the first copy. -/
theorem one_side_left [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v)
    {L₀ : Line O} {q : Int} {H : List A} (way : C.Way X.1 L₀) (st : Str O (C.pt a.1) (C.pt c.1) L₀ q 36 H)
    (low : H.length ≤ P.length) (ne : (policy97 C d).lap X.1 b.1 ≠ (policy97 C d).lap X.1 c.1)
    (hm : (m : Int) = s + ((11 * U.length : Nat) : Int)) : ¬ Rch O (C.pt a.1) P w (C.pt c.1) m := by
  intro reach
  have L := T.late
  have base := T.base
  have per := L.per
  have vp := L.v_pos
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have p0 := L₀.p_pos
  have stop : (H.length : Int) + ((36 * L₀.p : Nat) : Int) < P.length + (s - 2 * v) + ((6 * U.length : Nat) : Int) := by
    apply Int.lt_of_not_ge
    intro le
    exact (sp.shift per (-2)).clash d (way.cur X.2) fun i h1 h2 => onWord st reach (by omega) (by omega) (by omega) (by omega)
  have ne := value_ne d ne
  obtain ⟨Tc, wc⟩ := id reach
  have reach_b : Rch O (C.pt a.1) P w (C.pt b.1) m := by
    refine ⟨seg w (0 + (m : Int)) (6 * v - m) ++ D, ?_⟩
    rw [base]
    conv => lhs; rw [show 6 * v = m + (6 * v - m) by omega]
    rw [seg_add]; simp only [List.append_assoc]
  have stb : Str O (C.pt a.1) (C.pt b.1) L₀ q 36 H := st.move reach reach_b (by omega)
  have near_b := view_near d stb low base
  have near_c := view_near d st low wc
  obtain ⟨sn, hsn⟩ : ∃ sn : Nat, (sn : Int) = s := ⟨s.toNat, by omega⟩
  have pw7 : seg w sn (6 * U.length) = wpow U 6 := by rw [hsn]; exact sp.seven
  have eo : ∀ o : Int, o + (m : Int) = o + s + ((11 * U.length : Nat) : Int) := by intro o; omega
  rcases way with way | way
  · -- the observer enters from the deciding end
    subst way
    obtain ⟨o, V⟩ := near_b.sight L (by omega)
    have ag := View.agree L V (near_b.both near_c d sp.cur pw7 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    rw [eo] at ag
    exact visible_case fr d full mv sp x2 y4 V (by omega) ag ne
  · have rl : L₀.rev = C.ln X.1 := by rw [way, Line.rev_rev]
    have sp2 := sp.shift per (-2)
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Nat, (s₀ : Int) = s + -2 * v := ⟨(s + -2 * v).toNat, by omega⟩
    have cl : R.Cur L₀.V := by
      have := (show C.Way X.1 L₀ from .inr way).cur X.2; exact this
    have far_b := view_far fr d full cl sp2 (by omega) hs₀ stb low base (by omega)
    have far_c := view_far fr d full cl sp2 (by omega) hs₀ st low wc (by omega)
    rw [rl] at far_b far_c
    have near := near_b
    rw [way] at near
    have hb : s₀ + 10 * U.length ≤ 2 * v := by omega
    obtain ⟨o, V⟩ := far_b.sight L hb
    have ag := View.agree L V (far_b.both far_c d sp.cur pw7 (by omega) (by omega) (by omega)) hb (by omega) (by omega)
    rw [eo] at ag
    by_cases hid : ∃ r : Nat, (r : Int) = x - 2 * v - 1 ∧ View (C.ln X.1) (C.pt a.1 * S.ev P) w r (6 * v) D (C.pt b.1)
    · obtain ⟨r, hr, vr⟩ := hid
      obtain ⟨o', V'⟩ := vr.sight L (by omega)
      have := same_place L V V' far_b vr hb (by omega)
      rw [← this] at V'
      exact visible_case fr d full mv sp x2 y4 V' (by omega) ag ne
    · obtain ⟨f, fV, fk, fP, _⟩ := sp2.tile d full base hs₀ (by omega)
      have nx := away d (.inr way) sp2 (by omega) hs₀ stb low (by omega) f fV fk fP
      let n₂ : C.Dir X.1 := ⟨f.B.L, f.X.1, f.X.2, distinct nx, f.way⟩
      refine hidden_case fr d full mv sp x2 y4 (by omega) V near far_b (fun r hr vr => hid ⟨r, hr, vr⟩) n₂ fV
        (q₂ := f.B.q) f.B.phase ?_ ag ne
      show f.B.L.vtx f.B.q = _
      rw [f.B.src, fP, S.ev_append, ← mul_assoc, ← sg_eq_seg, Int.zero_add, hs₀]
      congr 3

variable {V : List A} {p q : Nat}

/-- Six laps of one run in the stretch. -/
structure Six6 (O : Old S) (w : Int → A) (v : Nat) (V : List A) (p : Nat) : Prop where
  lap : O.Lap V
  fit : p + 6 * V.length ≤ 6 * v
  pow : seg w p (6 * V.length) = wpow V 6

theorem Six6.first (m : Six6 O w v V p) : seg w p V.length = V := by
  have h := m.pow
  rw [show 6 * V.length = V.length + 5 * V.length by omega, seg_add, wpow_succ] at h
  exact (List.append_inj h (length_seg _ _ _)).1

theorem Six6.last (m : Six6 O w v V p) : seg w ((p + 5 * V.length : Nat) : Int) V.length = V := by
  have h := m.pow
  rw [show 6 * V.length = 5 * V.length + V.length by omega, seg_add, wpow_succ'] at h
  have := (List.append_inj' h (length_seg _ _ _)).2
  rwa [show (p : Int) + ((5 * V.length : Nat) : Int) = ((p + 5 * V.length : Nat) : Int) by omega] at this

private theorem cut_seg {p n k : Nat} (h : p + k ≤ n) : seg w (p : Int) (n - p) = seg w p k ++ seg w ((p + k : Nat) : Int) (n - (p + k)) := by
  conv => lhs; rw [show n - p = k + (n - (p + k)) by omega]
  rw [seg_add]; congr 2

/-- What a place in the stretch means from the right end. -/
theorem Stage.fromRight {g x y : G} (T : Stage R g x P w v D) (h : p ≤ 6 * v) {E : List A}
    (e : O.pref (y⁻¹ * x) = E ++ (seg w p (6 * v - p) ++ D)) : Rch O x (S.winv D) (rv S.bar w) y (6 * v - p) := by
  refine ⟨S.winv E, ?_⟩
  rw [reflect O, e, S.winv_append, S.winv_append, List.append_assoc]
  congr 2
  rw [← rv_copies (S := S) (m := 6) T.late.per (6 * v - p)]; congr 2; omega

theorem Stage.toRight {g x y : G} (T : Stage R g x P w v D) (h : p ≤ 6 * v)
    (e : Rch O x (S.winv D) (rv S.bar w) y (6 * v - p)) : ∃ E, O.pref (y⁻¹ * x) = E ++ (seg w p (6 * v - p) ++ D) := by
  obtain ⟨E, e⟩ := e
  refine ⟨S.winv E, ?_⟩
  rw [reflect O, e, S.winv_append, S.winv_append, S.winv_winv, List.append_assoc]
  rw [← rv_copies (S := S) (m := 6) T.late.per (6 * v - p), S.winv_winv]
  congr 3; omega

/-- The six-lap rule at a run in the stretch, for a path that ends with the stretch. -/
theorem mark_rule (fr : Framed O) (d : O.d = 6) (m : Six6 O w v V p) {g x y : G} {E : List A} {r : Nat} (rp : r ≤ p)
    (base : O.pref (g⁻¹ * x) = E ++ (seg w r (6 * v - r) ++ D)) :
    (∃ T, O.pref (g⁻¹ * y) = E ++ (seg w r (p + V.length - r) ++ T)) ∨
      ∃ E', O.pref (y⁻¹ * x) = E' ++ (seg w ((p + 5 * V.length : Nat) : Int) (6 * v - (p + 5 * V.length)) ++ D) := by
  have f := m.fit
  have split : seg w r (6 * v - r) = seg w r (p - r) ++ (wpow V 6 ++ seg w ((p + 6 * V.length : Nat) : Int) (6 * v - (p + 6 * V.length))) := by
    rw [cut_seg (p := r) (k := p - r) (by omega), show r + (p - r) = p by omega, cut_seg (p := p) (k := 6 * V.length) (by omega), m.pow]
  have b : O.pref ((g⁻¹ * y) * (y⁻¹ * x)) = (E ++ seg w r (p - r)) ++ wpow V 6 ++
      (seg w ((p + 6 * V.length : Nat) : Int) (6 * v - (p + 6 * V.length)) ++ D) := by
    rw [show (g⁻¹ * y) * (y⁻¹ * x) = g⁻¹ * x by group, base, split]
    simp only [List.append_assoc]
  rcases fr V m.lap _ _ _ _ (by rw [d]; exact b) with ⟨c, W', T, hV, hit⟩ | ⟨W', c, T, hV, hit⟩
  · left
    refine ⟨c :: T, ?_⟩
    have e : seg w r (p + V.length - r) = seg w r (p - r) ++ V := by
      rw [show p + V.length - r = (p - r) + V.length by omega, seg_add, show (r : Int) + ((p - r : Nat) : Int) = p by omega, m.first]
    rw [hit, e]; simp only [List.append_assoc]
  · right
    refine ⟨T ++ [c], ?_⟩
    rw [hit, cut_seg (p := p + 5 * V.length) (k := V.length) (by omega), m.last,
      show p + 5 * V.length + V.length = p + 6 * V.length by omega]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem Stage.either (fr : Framed O) (d : O.d = 6) {g x : G} (T : Stage R g x P w v D) (m : Six6 O w v V p) (y : G) :
    Rch O g P w y (p + V.length) ∨ Rch O x (S.winv D) (rv S.bar w) y (6 * v - (p + 5 * V.length)) := by
  have f := m.fit
  rcases mark_rule fr d m (y := y) (Nat.zero_le p) (E := P) (g := g) (x := x) (D := D) (by rw [T.base]; rfl) with ⟨E, e⟩ | ⟨E, e⟩
  · exact .inl ⟨E, e⟩
  · exact .inr (T.fromRight (by omega) e)

end Paths.Scene.Measure
