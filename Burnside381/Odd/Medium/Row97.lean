import Burnside381.Odd.Medium.Side97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # The third copy is not in the chain of b, and which lines start early

The theorems of `Case97` and `Hide97` once more, with the chain as the hypothesis in place of a misread point (`third_visible`, `third_hidden`), and the early lines on their own
(`hidden_only`). -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Words (Per)
open Clock
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int} {g : G} {β : Nat} {φ : Int → Int}

local notation "𝕋" => tree X.property
local notation "Go" => Gates.Good (tree X.property) Gates.law97.law

/-- The three lines, if the third one is in the chain. -/
theorem third_lines [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {o : Int}
    (V : ClockSight X.2 (address X b) w v o β g) (vis : β ≤ x - v - 1)
    (hin : ∀ n : C.Dir X.1, n.1.V = U → (𝕋).a n = o + s → (𝕋).agree (address X b) ((𝕋).e n) (o + s + ((k * U.length : Nat) : Int)) → ∃ k f, Gates.Chain (𝕋) Gates.law97.law (address X b) k f ∧ (f k).line = n) :
    ∃ n₁ n : C.Dir X.1, (𝕋).p n₁ = U.length ∧ (𝕋).p n = U.length ∧ (𝕋).a n₁ = o + s - v ∧ (𝕋).a n = o + s ∧
      Go (address X b) (o + β) (o + 5 * v) v n₁ ∧ move (lapStep S w v g) n₁ = n ∧
      (𝕋).σ n₁ = o + x - v ∧ (𝕋).agree (address X b) ((𝕋).e n) (o + s + ((k * U.length : Nat) : Int)) ∧
      (∃ q, n₁.1.V = U ∧ n₁.1.Phase q ∧ n₁.1.vtx q = g * S.ev (sg w 0 (s - v)) ∧ (n₁.run X.2).s ≤ q ∧ (n₁.run X.2).q = q) ∧
      ∃ k f, Gates.Chain (𝕋) Gates.law97.law (address X b) k f ∧ (f k).line = n := by
  have per := V.late.per
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have sp1 := sp.shift per (-1)
  obtain ⟨n, hV, ha, hσ, ⟨q, ph, vt, hs, hq⟩, on⟩ := sp.dir V d full (by omega) (by omega)
  obtain ⟨n₁, hV₁, ha₁, hσ₁, ⟨q₁, ph₁, vt₁, hs₁, hq₁⟩, on₁⟩ := sp1.dir V d full (by omega) (by omega)
  have p : (𝕋).p n = U.length := by show (n.1.p : Int) = _; rw [← n.1.length_V, hV]
  have p₁ : (𝕋).p n₁ = U.length := by show (n₁.1.p : Int) = _; rw [← n₁.1.length_V, hV₁]
  have d7 : (𝕋).d = 6 := by change (O.d : Int) = 6; omega
  have L19 : ∀ m, Gates.L (𝕋) Gates.law97.law m = (𝕋).a m + 16 * (𝕋).p m := by
    intro m; rfl
  have c13 : (𝕋).cut n 11 = o + s + ((11 * U.length : Nat) : Int) := by unfold Tree.cut; rw [ha, p]; omega
  have g₁ : Go (address X b) (o + β) (o + 5 * v) v n₁ := by
    refine ⟨by rw [hσ₁]; omega, Gates.down on₁ (by show Gates.L (𝕋) Gates.law97.law n₁ ≤ _; rw [L19, ha₁, p₁]; omega), ?_⟩
    show Gates.L (𝕋) Gates.law97.law n₁ + v ≤ _
    rw [L19, ha₁, p₁]; omega
  have hm := (lap_moves mv per (hV.trans hV₁.symm) (y := s + -1 * v) (by omega) ph₁ ph vt₁
    (by rw [show s + -1 * (v : Int) + v = s by omega]; exact vt)).1
  have onL : (𝕋).agree (address X b) ((𝕋).e n) (Gates.L (𝕋) Gates.law97.law n) := Gates.down on (by rw [L19, ha, p]; omega)
  have r := hin n hV ha on
  exact ⟨n₁, n, p₁, p, by rw [ha₁]; omega, ha, g₁, hm, by rw [hσ₁]; omega, on,
    ⟨q₁, hV₁, ph₁, by rw [vt₁]; congr 3; omega, hs₁, hq₁⟩, r⟩

/-- The third copy is not in the chain, if the first one is visible. -/
theorem third_visible [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {o : Int}
    (V : ClockSight X.2 (address X b) w v o β g) (vis : β ≤ x - 2 * v - 1)
    (hin : ∀ n : C.Dir X.1, n.1.V = U → (𝕋).a n = o + s → (𝕋).agree (address X b) ((𝕋).e n) (o + s + ((k * U.length : Nat) : Int)) → ∃ k f, Gates.Chain (𝕋) Gates.law97.law (address X b) k f ∧ (f k).line = n) : False := by
  have vp := V.late.v_pos
  have per := V.late.per
  obtain ⟨n₁, n, p₁, p, ha₁, ha, g₁, hm, hσ₁, on, ⟨q₁, hV₁, ph₁, vt₁, hs₁, hq₁⟩, l, f, ch, last⟩ :=
    third_lines fr d full mv sp x2 y4 V (by omega) hin
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have sp2 := sp.shift per (-2)
  obtain ⟨n₂, hV₂, ha₂, hσ₂, ⟨q₂, ph₂, vt₂, hs₂, hq₂⟩, on₂⟩ := sp2.dir V d full (by omega) (by omega)
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p : Int) = _; rw [← n₂.1.length_V, hV₂]
  have d7 : (𝕋).d = 6 := by change (O.d : Int) = 6; omega
  have L19 : ∀ m, Gates.L (𝕋) Gates.law97.law m = (𝕋).a m + 16 * (𝕋).p m := by
    intro m; rfl
  have g₂ : Go (address X b) (o + β) (o + 5 * v) v n₂ := by
    refine ⟨by rw [hσ₂]; omega, Gates.down on₂ (by show Gates.L (𝕋) Gates.law97.law n₂ ≤ _; rw [L19, ha₂, p₂]; omega), ?_⟩
    show Gates.L (𝕋) Gates.law97.law n₂ + v ≤ _
    rw [L19, ha₂, p₂]; omega
  have hm₂ := (lap_moves mv per (hV₁.trans hV₂.symm) (y := s + -2 * v) (by omega) ph₂ ph₁ vt₂
    (by rw [show s + -2 * (v : Int) + v = s - v by omega]; exact vt₁)).1
  haveI := Gates.good97 (T := 𝕋) (d97 d X.2)
  have W := lag97 (C := C) d X.2
  obtain ⟨i₁, l₁, e₁⟩ := ch.initial W g₁.2.1 l (Nat.le_refl _) (by
    rw [last]; show Gates.L (𝕋) Gates.law97.law n₁ ≤ _; rw [L19, L19, ha₁, ha, p₁, p]; omega)
  obtain ⟨i₂, l₂, e₂⟩ := ch.initial W g₂.2.1 l (Nat.le_refl _) (by
    rw [last]; show Gates.L (𝕋) Gates.law97.law n₂ ≤ _; rw [L19, L19, ha₂, ha, p₂, p]; omega)
  exact ch.rounds W (sharp97 (C := C) d X.2) (LapD.shift V (K := 16) (by omega) rfl (by show (O.d : Int) ≤ 26; omega) full mv) (LapD.twin V (K := 16) (A₀ := Gates.law97) (by omega) rfl (by show (O.d : Int) ≤ 26; omega) full mv) (by omega) (i₀ := i₂) (i₁ := i₁) (i₂ := l)
    (Nat.le_refl _) (by rw [e₂]; exact g₂) (by rw [e₁]; exact g₁) (by rw [e₂, e₁]; exact hm₂) (by rw [e₁, last]; exact hm)
    (by rw [last, L19, ha, p]; omega) l₁ l₂

/-- The early lines, if the first copy is partly hidden. -/
theorem hidden_only [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {o : Int}
    (hβ : (β : Int) = s - 2 * v + ((10 * U.length : Nat) : Int))
    (V : ClockSight X.2 (address X b) w v o β g)
    (near : View (C.ln X.1).rev g w 0 (6 * v) D (C.pt b.1))
    (vw : View (C.ln X.1) g w β (6 * v) D (C.pt b.1))
    (hid : ∀ r : Nat, (r : Int) = x - 2 * v - 1 → ¬ View (C.ln X.1) g w r (6 * v) D (C.pt b.1))
    (n₂ : C.Dir X.1) (hV₂ : n₂.1.V = U) {q₂ : Int} (ph₂ : n₂.1.Phase q₂)
    (vt₂ : n₂.1.vtx q₂ = g * S.ev (sg w 0 (s - 2 * v))) :
    ∃ i : Nat, (𝕋).cut n₂ i = o + (s - 2 * v) + ((10 * U.length : Nat) : Int) ∧
      (𝕋).agree (address X b) ((𝕋).e n₂) (o + (s - 2 * v) + ((k * U.length : Nat) : Int)) ∧
      ∀ R₀, (𝕋).agree (address X b) ((𝕋).e R₀) (Gates.L 𝕋 Gates.law97.law R₀) → Gates.L 𝕋 Gates.law97.law R₀ ≤ o + 5 * v → R₀ ≠ n₂ → o + β < (𝕋).σ R₀ := by
  have L := V.late
  have vp := L.v_pos
  have per := L.per
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have ku : ∀ i : Nat, (((i * U.length : Nat)) : Int) = i * U.length := fun i => Int.natCast_mul _ _
  have sp2 := sp.shift per (-2)
  have sp1 := sp.shift per (-1)
  have np₂ : n₂.1.p = U.length := by rw [← n₂.1.length_V, hV₂]
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p : Int) = _; rw [np₂]
  have d7 : (𝕋).d = 6 := by change (O.d : Int) = 6; omega
  have L19 : ∀ m, Gates.L 𝕋 Gates.law97.law m = (𝕋).a m + 16 * (𝕋).p m := by
    intro m; rfl
  -- the visible part of the hidden line
  have vt₂' : n₂.1.vtx q₂ = g * S.ev (sg w 0 (s + -2 * v)) := by
    rw [vt₂, show s - 2 * (v : Int) = s + -2 * v by omega]
  have ph12 : n₂.1.Phase (q₂ + ((10 * U.length : Nat) : Int)) := by
    have := ph₂.add 10
    rwa [np₂, show (10 : Int) * (U.length : Int) = ((10 * U.length : Nat) : Int) by omega] at this
  have vt12 : n₂.1.vtx (q₂ + ((10 * U.length : Nat) : Int)) = g * S.ev (sg w 0 β) := by
    have := sp2.vertices hV₂ ph₂ (by omega) vt₂' (j := β) (by omega) (by omega)
    rw [← this]; congr 1; omega
  have hk12 : ((((k - 10) * U.length : Nat)) : Int) = ((k * U.length : Nat) : Int) - ((10 * U.length : Nat) : Int) := by
    have := Nat.add_mul 10 (k - 10) U.length
    rw [show 10 + (k - 10) = k by omega] at this
    omega
  have k127 := Nat.mul_le_mul_right U.length (show 6 ≤ k - 10 by omega)
  obtain ⟨hs₂, at₂, on₂⟩ := ClockSight.sit V n₂ ph12 vt12 (j := k - 10) (by
      rw [np₂, hV₂]
      have := sp2.part (i := 10) (j := k - 10) (by omega)
      rw [← this]; congr 1) (by omega) (Int.le_refl _) (by rw [np₂]; omega)
  have on₂ : (𝕋).agree (address X b) ((𝕋).e n₂) (o + (s - 2 * v) + ((k * U.length : Nat) : Int)) := by
    have e : (n₂.run X.2).at (q₂ + ((10 * U.length : Nat) : Int) + ((k - 10 : Nat) : Int) * n₂.1.p) =
        o + (s - 2 * v) + ((k * U.length : Nat) : Int) := by
      rw [np₂, ← Int.natCast_mul]; unfold Line.Run.at at *; omega
    show Line.Agree _ _ _ _
    rw [← e]; exact on₂
  obtain ⟨i, hi⟩ := first_lap (hX := X.2) n₂ ph12 hs₂
  rw [at₂, np₂] at hi
  have ip : (0 : Int) ≤ (i : Int) * U.length := Int.mul_nonneg (by omega) (by omega)
  have ea₂ : (𝕋).a n₂ = (n₂.run X.2).at (n₂.run X.2).q := rfl
  have i24 : i ≤ 20 := by
    apply Nat.le_of_not_gt
    intro gt
    have m := Int.mul_le_mul_of_nonneg_right (show (21 : Int) ≤ i by omega) (show (0 : Int) ≤ U.length by omega)
    have hq0 : (n₂.run X.2).q ≤ q₂ - ((11 * U.length : Nat) : Int) := by
      rw [ea₂] at hi; unfold Line.Run.at at *; omega
    have qge := (n₂.run X.2).q_ge
    apply hid (x - 2 * v - 1).toNat (by omega)
    refine share fr d L near vw (by omega) V n₂ (q₀ := q₂ - ((11 * U.length : Nat) : Int)) (N := 21) (by decide) ?_ (by omega) ?_ (by omega) ?_
    · have := ph₂.add (-11)
      rwa [np₂, show q₂ + -11 * (U.length : Int) = q₂ - ((11 * U.length : Nat) : Int) by omega] at this
    · refine Line.Agree.mono on₂ ?_
      rw [np₂]; unfold Line.Run.at at *; omega
    · rw [np₂]; unfold Line.Run.at at *; omega
  refine ⟨i, by unfold Tree.cut; rw [p₂]; omega, on₂, ?_⟩
  intro R₀ onR hiR neR
  apply Int.lt_of_not_ge
  intro le
  have pR0 := R₀.1.p_pos
  have eR : (𝕋).a R₀ = (R₀.run X.2).at (R₀.run X.2).q := rfl
  have pR : (𝕋).p R₀ = R₀.1.p := rfl
  have qge := (R₀.run X.2).q_ge
  rw [L19, pR] at onR hiR
  have onR' : ∀ {t : Int}, t ≤ (R₀.run X.2).q + 16 * R₀.1.p →
      Line.Agree (C.ln X.1) (address X b).1 R₀.e.1 ((R₀.run X.2).at t) := by
    intro t ht
    refine Line.Agree.mono onR ?_
    rw [eR]; unfold Line.Run.at; omega
  by_cases c1 : (𝕋).a R₀ + 10 * R₀.1.p ≤ o + (x - 2 * v - 1)
  · -- then the beginning of the first run is visible
    apply hid (x - 2 * v - 1).toNat (by omega)
    refine share fr d L near vw (by omega) V R₀ (q₀ := (R₀.run X.2).q) (N := 16) (by decide) (R₀.run X.2).q_phase qge
      (onR' (by omega)) (by omega) ?_
    rw [eR] at c1; unfold Line.Run.at at *; omega
  by_cases c2 : o + (s - 2 * v) + ((16 * U.length : Nat) : Int) ≤ (𝕋).a R₀ + 16 * R₀.1.p
  · -- then the two lines share seven laps
    refine (𝕋).only n₂ R₀ (o + (s - 2 * v) + ((16 * U.length : Nat) : Int)) i (Ne.symm neR)
      (Gates.swap (Gates.down on₂ (by omega)) (Gates.down onR c2)) (by omega) ?_ ?_
    · rw [p₂]; omega
    · rw [d7, p₂, Int.add_mul]; omega
  · -- seven laps of the line lie in the first run
    obtain ⟨r, hr⟩ : ∃ r : Nat, (r : Int) = (𝕋).a R₀ + 10 * R₀.1.p - o := ⟨((𝕋).a R₀ + 10 * R₀.1.p - o).toNat, by omega⟩
    obtain ⟨β', le', V'⟩ : ∃ β' : Nat, β' ≤ r ∧ ClockSight X.2 (address X b) w v o β' g := by
      by_cases c3 : r ≤ β
      · have vw' := share fr d L near vw (by omega) V R₀ (q₀ := (R₀.run X.2).q) (N := 16) (by decide) (R₀.run X.2).q_phase qge
          (onR' (by omega)) (r := r) (by omega) (by rw [eR] at hr; unfold Line.Run.at at *; omega)
        obtain ⟨o', V'⟩ := vw'.sight L (by omega)
        have := same_place L V V' vw vw' (by omega) (by omega)
        exact ⟨r, Nat.le_refl _, by rw [this]; exact V'⟩
      · exact ⟨β, by omega, V⟩
    have atr : (R₀.run X.2).at ((R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) = o + r := by
      rw [eR] at hr; unfold Line.Run.at at *; omega
    have rd := (V'.read R₀ (x := (R₀.run X.2).q + ((16 * R₀.1.p : Nat) : Int)) (by omega) (onR' (by omega))
      (by rw [eR] at hiR; unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)).2.1
    have rv := (V'.read R₀ (x := (R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) (by omega) (onR' (by omega))
      (by rw [eR] at hiR; unfold Line.Run.at at *; omega) (by omega)).1
    rw [atr, show o + (r : Int) - o = r by omega] at rv
    have ph7 : R₀.1.Phase ((R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) := by
      have := (R₀.run X.2).q_phase.add 10
      rwa [show (10 : Int) * (R₀.1.p : Int) = ((10 * R₀.1.p : Nat) : Int) by omega] at this
    have words : seg R₀.1.lab ((R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) (6 * R₀.1.p) = seg w r (6 * R₀.1.p) := by
      apply seg_congr
      intro j hj
      rw [rd _ (by omega) (by omega) (by unfold Line.Run.at at *; omega)]
      congr 1; unfold Line.Run.at at *; omega
    have pw : seg w r (6 * R₀.1.V.length) = wpow R₀.1.V 6 := by
      rw [R₀.1.length_V, ← words, ← R₀.1.sg_phase ph7 6 rfl,
        show (R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int) + ((6 : Nat) : Int) * R₀.1.p =
          (R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int) + ((6 * R₀.1.p : Nat) : Int) by omega, sg_eq_seg]
    have lr : R₀.1.V.length = R₀.1.p := R₀.1.length_V
    have on2 : ∀ j : Int, (r : Int) ≤ j → j < r + ((6 * R₀.1.p : Nat) : Int) → w j = n₂.1.lab (q₂ + (j - (s + -2 * v))) :=
      fun j h1 h2 => sp2.letters hV₂ ph₂ (by omega) (by omega)
    refine R.no_mark_on R₀.cur n₂.cur (fun t sh => ?_) ph7 (c' := q₂ + (r - (s + -2 * v))) ⟨?_, ?_⟩
    · obtain ⟨Y, lY, _, wY⟩ := R₀.2
      obtain ⟨Y', lY', _, wY'⟩ := n₂.2
      exact neR (Subtype.ext (way_eq lY lY' wY wY' sh))
    · rw [rv]
      exact (sp2.vertices hV₂ ph₂ (by omega) vt₂' (by omega) (by omega)).symm
    · rw [d, words]
      apply seg_congr
      intro j hj
      rw [on2 (r + j) (by omega) (by omega)]; congr 1; omega

/-- The third copy is not in the chain, if the first one is partly hidden. -/
theorem third_hidden [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {o : Int}
    (hβ : (β : Int) = s - 2 * v + ((10 * U.length : Nat) : Int))
    (V : ClockSight X.2 (address X b) w v o β g)
    (near : View (C.ln X.1).rev g w 0 (6 * v) D (C.pt b.1))
    (vw : View (C.ln X.1) g w β (6 * v) D (C.pt b.1))
    (hid : ∀ r : Nat, (r : Int) = x - 2 * v - 1 → ¬ View (C.ln X.1) g w r (6 * v) D (C.pt b.1))
    (n₂ : C.Dir X.1) (hV₂ : n₂.1.V = U) {q₂ : Int} (ph₂ : n₂.1.Phase q₂)
    (vt₂ : n₂.1.vtx q₂ = g * S.ev (sg w 0 (s - 2 * v)))
    (hin : ∀ n : C.Dir X.1, n.1.V = U → (𝕋).a n = o + s → (𝕋).agree (address X b) ((𝕋).e n) (o + s + ((k * U.length : Nat) : Int)) → ∃ k f, Gates.Chain (𝕋) Gates.law97.law (address X b) k f ∧ (f k).line = n) : False := by
  have L := V.late
  have vp := L.v_pos
  have per := L.per
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have ku : ∀ i : Nat, (((i * U.length : Nat)) : Int) = i * U.length := fun i => Int.natCast_mul _ _
  obtain ⟨n₁, n, p₁, p, ha₁, ha, g₁, hm, hσ₁, on, ⟨q₁, hV₁, ph₁, vt₁, hs₁, hq₁⟩, l, f, ch, last⟩ :=
    third_lines fr d full mv sp x2 y4 V (by omega) hin
  have sp2 := sp.shift per (-2)
  have sp1 := sp.shift per (-1)
  have np₂ : n₂.1.p = U.length := by rw [← n₂.1.length_V, hV₂]
  have np₁ : n₁.1.p = U.length := by rw [← n₁.1.length_V, hV₁]
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p : Int) = _; rw [np₂]
  have d7 : (𝕋).d = 6 := by change (O.d : Int) = 6; omega
  have L19 : ∀ m, Gates.L 𝕋 Gates.law97.law m = (𝕋).a m + 16 * (𝕋).p m := by
    intro m; rfl
  -- the visible part of the hidden line
  have vt₂' : n₂.1.vtx q₂ = g * S.ev (sg w 0 (s + -2 * v)) := by
    rw [vt₂, show s - 2 * (v : Int) = s + -2 * v by omega]
  have ph12 : n₂.1.Phase (q₂ + ((10 * U.length : Nat) : Int)) := by
    have := ph₂.add 10
    rwa [np₂, show (10 : Int) * (U.length : Int) = ((10 * U.length : Nat) : Int) by omega] at this
  have vt12 : n₂.1.vtx (q₂ + ((10 * U.length : Nat) : Int)) = g * S.ev (sg w 0 β) := by
    have := sp2.vertices hV₂ ph₂ (by omega) vt₂' (j := β) (by omega) (by omega)
    rw [← this]; congr 1; omega
  have hk12 : ((((k - 10) * U.length : Nat)) : Int) = ((k * U.length : Nat) : Int) - ((10 * U.length : Nat) : Int) := by
    have := Nat.add_mul 10 (k - 10) U.length
    rw [show 10 + (k - 10) = k by omega] at this
    omega
  have k127 := Nat.mul_le_mul_right U.length (show 6 ≤ k - 10 by omega)
  obtain ⟨hs₂, at₂, on₂⟩ := ClockSight.sit V n₂ ph12 vt12 (j := k - 10) (by
      rw [np₂, hV₂]
      have := sp2.part (i := 10) (j := k - 10) (by omega)
      rw [← this]; congr 1) (by omega) (Int.le_refl _) (by rw [np₂]; omega)
  have on₂ : (𝕋).agree (address X b) ((𝕋).e n₂) (o + (s - 2 * v) + ((k * U.length : Nat) : Int)) := by
    have e : (n₂.run X.2).at (q₂ + ((10 * U.length : Nat) : Int) + ((k - 10 : Nat) : Int) * n₂.1.p) =
        o + (s - 2 * v) + ((k * U.length : Nat) : Int) := by
      rw [np₂, ← Int.natCast_mul]; unfold Line.Run.at at *; omega
    show Line.Agree _ _ _ _
    rw [← e]; exact on₂
  obtain ⟨i, hi⟩ := first_lap (hX := X.2) n₂ ph12 hs₂
  rw [at₂, np₂] at hi
  have ip : (0 : Int) ≤ (i : Int) * U.length := Int.mul_nonneg (by omega) (by omega)
  have ea₂ : (𝕋).a n₂ = (n₂.run X.2).at (n₂.run X.2).q := rfl
  have i24 : i ≤ 20 := by
    apply Nat.le_of_not_gt
    intro gt
    have m := Int.mul_le_mul_of_nonneg_right (show (21 : Int) ≤ i by omega) (show (0 : Int) ≤ U.length by omega)
    have hq0 : (n₂.run X.2).q ≤ q₂ - ((11 * U.length : Nat) : Int) := by
      rw [ea₂] at hi; unfold Line.Run.at at *; omega
    have qge := (n₂.run X.2).q_ge
    apply hid (x - 2 * v - 1).toNat (by omega)
    refine share fr d L near vw (by omega) V n₂ (q₀ := q₂ - ((11 * U.length : Nat) : Int)) (N := 21) (by decide) ?_ (by omega) ?_ (by omega) ?_
    · have := ph₂.add (-11)
      rwa [np₂, show q₂ + -11 * (U.length : Int) = q₂ - ((11 * U.length : Nat) : Int) by omega] at this
    · refine Line.Agree.mono on₂ ?_
      rw [np₂]; unfold Line.Run.at at *; omega
    · rw [np₂]; unfold Line.Run.at at *; omega
  haveI := Gates.good97 (T := 𝕋) (d97 d X.2)
  have W := lag97 (C := C) d X.2
  have S₀ := (LapD.shift V (K := 16) (Γ := Gates.law97.law) (by omega) rfl (by show (O.d : Int) ≤ 26; omega) full mv)
  -- a translate of the hidden line
  obtain ⟨u₂, tr₂⟩ := (lap_moves mv per (hV₁.trans hV₂.symm) (y := s - 2 * v) (by omega) ph₂ ph₁ vt₂
    (by rw [show s - 2 * (v : Int) + v = s - v by omega]; exact vt₁)).2
  have im := Int.mul_le_mul_of_nonneg_right (show (i : Int) ≤ 20 by omega) (show (0 : Int) ≤ U.length by omega)
  have H : Gates.Veiled 𝕋 Gates.law97 (address X b) (o + β) (o + 5 * v) v (move (lapStep S w v g)) n₂ n₁ := by
    refine ⟨fun e => ?_, by rw [p₂, p₁], ⟨10 - i, by show -(10 : Int) ≤ _; omega, by show _ ≤ (10 : Int); omega, ?_⟩, by omega, by rw [ha₁]; omega, ?_, ?_, ?_, ?_⟩
    · rw [e] at ha₁; omega
    · rw [ha₁, p₁, Int.sub_mul]; omega
    · show _ ≤ (𝕋).cut n₁ 10
      unfold Tree.cut; rw [ha₁, p₁]; omega
    · -- the hidden line is left where its translate is left
      intro j j19 h
      have jk : j ≤ k := by
        apply Int.le_of_not_gt
        intro gt
        have m := Int.mul_le_mul_of_nonneg_right (show (k : Int) + 1 ≤ j by omega) (show (0 : Int) ≤ U.length by omega)
        rw [Int.add_mul, Int.one_mul, ← Int.natCast_mul] at m
        have ea₁ : (𝕋).a n₁ = (n₁.run X.2).at (n₁.run X.2).q := rfl
        have hx : (n₁.run X.2).at (q₁ + (y - s) + 1) ≤ (𝕋).cut n₁ j := by
          unfold Tree.cut; rw [ea₁, p₁, hq₁]; unfold Line.Run.at; omega
        have aq : (n₁.run X.2).at q₁ = o + s - v := by rw [← ha₁, ea₁, hq₁]
        have r := (V.read n₁ (x := q₁ + (y - s) + 1) (by omega) (Line.Agree.mono h hx)
          (by unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)).2.1
        apply sp1.right
        have r1 := r (q₁ + (y - s)) (by omega) (by omega) (by unfold Line.Run.at at *; omega)
        have r2 := r (q₁ + (y - s) - U.length) (by omega) (by omega) (by unfold Line.Run.at at *; omega)
        have lp := n₁.1.per (q₁ + (y - s) - U.length)
        rw [np₁, show q₁ + (y - s) - (U.length : Int) + U.length = q₁ + (y - s) by omega] at lp
        rw [show y + -1 * (v : Int) - U.length = (n₁.run X.2).at (q₁ + (y - s) - U.length) - o by unfold Line.Run.at at *; omega,
          show y + -1 * (v : Int) = (n₁.run X.2).at (q₁ + (y - s)) - o by unfold Line.Run.at at *; omega, ← r1, ← r2, lp]
      have m := Int.mul_le_mul_of_nonneg_right jk (show (0 : Int) ≤ U.length by omega)
      rw [← Int.natCast_mul] at m
      refine Gates.down on₂ ?_
      unfold Tree.cut; rw [ha₁, p₁]; omega
    · -- no other line starts before the visible part
      intro R₀ onR hiR neR
      apply Int.lt_of_not_ge
      intro le
      have pR0 := R₀.1.p_pos
      have eR : (𝕋).a R₀ = (R₀.run X.2).at (R₀.run X.2).q := rfl
      have pR : (𝕋).p R₀ = R₀.1.p := rfl
      have qge := (R₀.run X.2).q_ge
      rw [L19, pR] at onR hiR
      have onR' : ∀ {t : Int}, t ≤ (R₀.run X.2).q + 16 * R₀.1.p →
          Line.Agree (C.ln X.1) (address X b).1 R₀.e.1 ((R₀.run X.2).at t) := by
        intro t ht
        refine Line.Agree.mono onR ?_
        rw [eR]; unfold Line.Run.at; omega
      by_cases c1 : (𝕋).a R₀ + 10 * R₀.1.p ≤ o + (x - 2 * v - 1)
      · -- then the beginning of the first run is visible
        apply hid (x - 2 * v - 1).toNat (by omega)
        refine share fr d L near vw (by omega) V R₀ (q₀ := (R₀.run X.2).q) (N := 16) (by decide) (R₀.run X.2).q_phase qge
          (onR' (by omega)) (by omega) ?_
        rw [eR] at c1; unfold Line.Run.at at *; omega
      by_cases c2 : o + (s - 2 * v) + ((16 * U.length : Nat) : Int) ≤ (𝕋).a R₀ + 16 * R₀.1.p
      · -- then the two lines share seven laps
        refine (𝕋).only n₂ R₀ (o + (s - 2 * v) + ((16 * U.length : Nat) : Int)) i (Ne.symm neR)
          (Gates.swap (Gates.down on₂ (by omega)) (Gates.down onR c2)) (by omega) ?_ ?_
        · rw [p₂]; omega
        · rw [d7, p₂, Int.add_mul]; omega
      · -- seven laps of the line lie in the first run
        obtain ⟨r, hr⟩ : ∃ r : Nat, (r : Int) = (𝕋).a R₀ + 10 * R₀.1.p - o := ⟨((𝕋).a R₀ + 10 * R₀.1.p - o).toNat, by omega⟩
        obtain ⟨β', le', V'⟩ : ∃ β' : Nat, β' ≤ r ∧ ClockSight X.2 (address X b) w v o β' g := by
          by_cases c3 : r ≤ β
          · have vw' := share fr d L near vw (by omega) V R₀ (q₀ := (R₀.run X.2).q) (N := 16) (by decide) (R₀.run X.2).q_phase qge
              (onR' (by omega)) (r := r) (by omega) (by rw [eR] at hr; unfold Line.Run.at at *; omega)
            obtain ⟨o', V'⟩ := vw'.sight L (by omega)
            have := same_place L V V' vw vw' (by omega) (by omega)
            exact ⟨r, Nat.le_refl _, by rw [this]; exact V'⟩
          · exact ⟨β, by omega, V⟩
        have atr : (R₀.run X.2).at ((R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) = o + r := by
          rw [eR] at hr; unfold Line.Run.at at *; omega
        have rd := (V'.read R₀ (x := (R₀.run X.2).q + ((16 * R₀.1.p : Nat) : Int)) (by omega) (onR' (by omega))
          (by rw [eR] at hiR; unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)).2.1
        have rv := (V'.read R₀ (x := (R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) (by omega) (onR' (by omega))
          (by rw [eR] at hiR; unfold Line.Run.at at *; omega) (by omega)).1
        rw [atr, show o + (r : Int) - o = r by omega] at rv
        have ph7 : R₀.1.Phase ((R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) := by
          have := (R₀.run X.2).q_phase.add 10
          rwa [show (10 : Int) * (R₀.1.p : Int) = ((10 * R₀.1.p : Nat) : Int) by omega] at this
        have words : seg R₀.1.lab ((R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int)) (6 * R₀.1.p) = seg w r (6 * R₀.1.p) := by
          apply seg_congr
          intro j hj
          rw [rd _ (by omega) (by omega) (by unfold Line.Run.at at *; omega)]
          congr 1; unfold Line.Run.at at *; omega
        have pw : seg w r (6 * R₀.1.V.length) = wpow R₀.1.V 6 := by
          rw [R₀.1.length_V, ← words, ← R₀.1.sg_phase ph7 6 rfl,
            show (R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int) + ((6 : Nat) : Int) * R₀.1.p =
              (R₀.run X.2).q + ((10 * R₀.1.p : Nat) : Int) + ((6 * R₀.1.p : Nat) : Int) by omega, sg_eq_seg]
        have lr : R₀.1.V.length = R₀.1.p := R₀.1.length_V
        have on2 : ∀ j : Int, (r : Int) ≤ j → j < r + ((6 * R₀.1.p : Nat) : Int) → w j = n₂.1.lab (q₂ + (j - (s + -2 * v))) :=
          fun j h1 h2 => sp2.letters hV₂ ph₂ (by omega) (by omega)
        refine R.no_mark_on R₀.cur n₂.cur (fun t sh => ?_) ph7 (c' := q₂ + (r - (s + -2 * v))) ⟨?_, ?_⟩
        · obtain ⟨Y, lY, _, wY⟩ := R₀.2
          obtain ⟨Y', lY', _, wY'⟩ := n₂.2
          exact neR (Subtype.ext (way_eq lY lY' wY wY' sh))
        · rw [rv]
          exact (sp2.vertices hV₂ ph₂ (by omega) vt₂' (by omega) (by omega)).symm
        · rw [d, words]
          apply seg_congr
          intro j hj
          rw [on2 (r + j) (by omega) (by omega)]; congr 1; omega
    · -- the back end keeps its laps
      intro m gm h
      obtain ⟨um, trm⟩ := LapD.good_moves V (K := 16) (Γ := Gates.law97.law) (by omega) rfl full mv m gm
      have at12 : (n₁.run X.2).at (q₁ + ((10 * U.length : Nat) : Int)) =
          (n₂.run X.2).at (q₂ + ((10 * U.length : Nat) : Int)) + v := by
        have ea₁ : (𝕋).a n₁ = (n₁.run X.2).at (n₁.run X.2).q := rfl
        rw [at₂]; rw [ea₁, hq₁] at ha₁; unfold Line.Run.at at *; omega
      have vtm : n₁.1.vtx (q₁ + ((10 * U.length : Nat) : Int)) =
          lapStep S w v g * n₂.1.vtx (q₂ + ((10 * U.length : Nat) : Int)) := by
        rw [vt12, ← lapStep_vtx per g (by omega)]
        have := sp1.vertices hV₁ ph₁ (by omega) (by rw [vt₁]; congr 3; omega) (j := β + v) (by omega) (by omega)
        rw [← this]; congr 1; omega
      have ph1 : n₁.1.Phase (q₁ + ((10 * U.length : Nat) : Int)) := by
        have := ph₁.add 10
        rwa [np₁, show (10 : Int) * (U.length : Int) = ((10 * U.length : Nat) : Int) by omega] at this
      have le31 : (n₂.run X.2).at (q₂ + ((10 * U.length : Nat) : Int) + O.d * n₂.1.p) ≤ (𝕋).cut n₂ 26 := by
        unfold Tree.cut; rw [d, np₂, p₂]; unfold Line.Run.at at *; omega
      have h' : Line.Agree (C.ln X.1) m.rev.e.1 n₂.e.1 ((𝕋).cut n₂ 26) := h
      have r := (Line.splice_marks (ℓ := C.ln X.1) (n₂.run X.2) (n₁.run X.2) ph12 hs₂ ph1 (by omega)
        (hV₁.trans hV₂.symm) vtm at12 (Line.Agree.mono h' le31) (Line.Agree.refl _ _ _) le31).mp h'
      have s1 := (n₁.run X.2).stable tr₂ ((𝕋).cut n₂ 26 + v)
      have s2 := ((move (lapStep S w v g) m).rev.run X.2).stable trm.rev ((𝕋).cut n₂ 26 + v)
      change Line.Agree _ (move (lapStep S w v g) m).rev.e.1 (fun j => _ * m.rev.e.1 j) _ at s2
      change Line.Agree _ n₁.e.1 (fun j => _ * n₂.e.1 j) _ at s1
      exact (s2.trans r).trans s1.symm
  exact ch.veiled W (sharp97 (C := C) d X.2) S₀ (LapD.twin V (K := 16) (A₀ := Gates.law97) (by omega) rfl (by show (O.d : Int) ≤ 26; omega) full mv) (by omega) H g₁ (Nat.le_refl _)
    (by rw [last]; exact hm) (by rw [last, L19, ha, p]; omega)

end Paths.Scene.Measure
