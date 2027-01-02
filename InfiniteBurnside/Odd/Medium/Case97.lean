import InfiniteBurnside.Odd.Medium.Law97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # The deciding end reads two targets alike which agree through lap 11 in the third copy -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Words (Per)
open Clock
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int} {g : G} {β : Nat} {φ : Int → Int}

local notation "𝕋" => tree X.property
local notation "Go" => Gates.Good (tree X.property) Gates.law97.law

/-- Translation by the later lap of a line which is known at one phase. -/
theorem lap_moves (mv : ∀ t, ∃ f, Moves C t f) (per : Per w v) {n n' : C.Dir X.1} (hV : n'.1.V = n.1.V) {q q' y : Int}
    (y0 : 0 ≤ y) (ph : n.1.Phase q) (ph' : n'.1.Phase q') (vt : n.1.vtx q = g * S.ev (sg w 0 y))
    (vt' : n'.1.vtx q' = g * S.ev (sg w 0 (y + v))) :
    move (lapStep S w v g) n = n' ∧ ∃ u, Line.Trans (lapStep S w v g) n.1 n'.1 u := by
  obtain ⟨F, mF⟩ := mv (lapStep S w v g)
  have : n'.1.vtx q' = lapStep S w v g * n.1.vtx q := by rw [vt', vt, lapStep_vtx per g y0]
  obtain ⟨u, tr⟩ := trans_of_vtx mF hV ph ph' this
  exact ⟨move_eq tr, u, tr⟩

/-- A visible line with 15 laps is a run of the later word. -/
theorem window_word {z : C.Dest X.1} {o : Int} (V : ClockSight X.2 z w v o β g) (n : C.Dir X.1)
    (on : (𝕋).agree z ((𝕋).e n) (Gates.L (𝕋) Gates.law97.law n)) (d : O.d = 6) (hi : Gates.L (𝕋) Gates.law97.law n ≤ o + 5 * v) (lo : o + β ≤ (𝕋).a n) :
    (∀ i : Int, (n.run X.2).q ≤ i → i < (n.run X.2).q + ((15 * n.1.p : Nat) : Int) →
      n.1.lab i = w ((n.run X.2).at i - o)) ∧
    n.1.vtx (n.run X.2).q = g * S.ev (sg w 0 ((𝕋).a n - o)) := by
  have hq := (n.run X.2).q_ge
  have np := n.1.p_pos
  have eL : Gates.L (𝕋) Gates.law97.law n = (n.run X.2).at ((n.run X.2).q + ((15 * n.1.p : Nat) : Int)) := by
    show (n.run X.2).at (n.run X.2).q + (15 : Int) * n.1.p = _
    unfold Line.Run.at; omega
  have ea : (𝕋).a n = (n.run X.2).at (n.run X.2).q := rfl
  rw [eL] at on hi
  rw [ea] at lo ⊢
  have r1 := V.read n (x := (n.run X.2).q + ((15 * n.1.p : Nat) : Int)) (by omega) on hi
    (by unfold Line.Run.at at *; omega)
  have mid1 : (n.run X.2).at (n.run X.2).q ≤ (n.run X.2).at ((n.run X.2).q + ((15 * n.1.p : Nat) : Int)) := by
    unfold Line.Run.at; omega
  have r2 := V.read n (x := (n.run X.2).q) hq (Line.Agree.mono on mid1) (by omega) lo
  exact ⟨fun i h1 h2 => r1.2.1 i (by omega) h2 (by unfold Line.Run.at at *; omega), r2.1⟩

theorem window_big {z : C.Dest X.1} {o : Int} (V : ClockSight X.2 z w v o β g) (n : C.Dir X.1)
    (on : (𝕋).agree z ((𝕋).e n) (Gates.L (𝕋) Gates.law97.law n)) (d : O.d = 6) (hi : Gates.L (𝕋) Gates.law97.law n ≤ o + 5 * v) (lo : o + β ≤ (𝕋).a n)
    {p : Nat} (best : Longest R w p) : n.1.p ≤ p := by
  have r := (window_word V n on d hi lo).1
  have := best n.1.V ((𝕋).a n - o) n.cur (by
    rw [n.1.length_V, ← n.1.sg_phase (n.run X.2).q_phase 15 rfl]
    have e : (n.run X.2).q + ((15 : Nat) : Int) * n.1.p = (n.run X.2).q + ((15 * n.1.p : Nat) : Int) := by omega
    rw [e, sg_eq_seg]
    apply seg_congr
    intro i hi'
    rw [r ((n.run X.2).q + i) (by omega) (by omega)]
    congr 1
    show (n.run X.2).at (n.run X.2).q - o + i = _
    unfold Line.Run.at; omega)
  rwa [n.1.length_V] at this

/-- The lines of the largest run in copies two and three, and the chain that reaches the later one. -/
theorem reach_third [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {o : Int}
    (V : ClockSight X.2 (address X b) w v o β g) (vis : β ≤ x - v - 1)
    (ag : (𝕋).agree (address X b) (address X c) (o + s + ((11 * U.length : Nat) : Int)))
    (ne : Gates.value (𝕋) Gates.law97.law φ (address X b) ≠ Gates.value (𝕋) Gates.law97.law φ (address X c)) :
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
  have L19 : ∀ m, Gates.L (𝕋) Gates.law97.law m = (𝕋).a m + 15 * (𝕋).p m := by
    intro m; rfl
  have c13 : (𝕋).cut n 11 = o + s + ((11 * U.length : Nat) : Int) := by unfold Tree.cut; rw [ha, p]; omega
  have g₁ : Go (address X b) (o + β) (o + 5 * v) v n₁ := by
    refine ⟨by rw [hσ₁]; omega, Gates.down on₁ (by show Gates.L (𝕋) Gates.law97.law n₁ ≤ _; rw [L19, ha₁, p₁]; omega), ?_⟩
    show Gates.L (𝕋) Gates.law97.law n₁ + v ≤ _
    rw [L19, ha₁, p₁]; omega
  have hm := (lap_moves mv per (hV.trans hV₁.symm) (y := s + -1 * v) (by omega) ph₁ ph vt₁
    (by rw [show s + -1 * (v : Int) + v = s by omega]; exact vt)).1
  have onL : (𝕋).agree (address X b) ((𝕋).e n) (Gates.L (𝕋) Gates.law97.law n) := Gates.down on (by rw [L19, ha, p]; omega)
  haveI := Gates.good97 (T := 𝕋) (d97 d X.2)
  have W := lag97 (C := C) d X.2
  have r := Gates.reach11 (T := 𝕋) (φ := φ) d7 W (sharp97 (C := C) d X.2) (by rw [c13]; exact ag) onL ne g₁.2.1
    (by show Gates.L (𝕋) Gates.law97.law n₁ < _; rw [c13, L19, ha₁, p₁]; omega) (by
      intro R₀ on₀ le hi
      rw [c13] at hi
      rw [p]
      have lo : o + β ≤ (𝕋).a R₀ := by
        by_cases e : R₀ = n₁
        · rw [e, ha₁]; omega
        have st := (𝕋).start R₀
        apply Int.le_of_not_gt
        intro lt
        refine (𝕋).only n₁ R₀ (Gates.L (𝕋) Gates.law97.law n₁) 0 (Ne.symm e) (Gates.swap g₁.2.1 (Gates.down on₀ le)) (Int.le_refl _) ?_ ?_
        · rw [ha₁]; omega
        · rw [Int.zero_add]; exact Gates.d_le_L _
      have := window_big V R₀ on₀ d (by omega) lo sp.longest
      show (R₀.1.p : Int) ≤ _
      omega)
  exact ⟨n₁, n, p₁, p, by rw [ha₁]; omega, ha, g₁, hm, by rw [hσ₁]; omega, on,
    ⟨q₁, hV₁, ph₁, by rw [vt₁]; congr 3; omega, hs₁, hq₁⟩, r⟩

/-- **The first run is visible, with the letter before it.** -/
theorem visible_case [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {o : Int}
    (V : ClockSight X.2 (address X b) w v o β g) (vis : β ≤ x - 2 * v - 1)
    (ag : (𝕋).agree (address X b) (address X c) (o + s + ((11 * U.length : Nat) : Int)))
    (ne : Gates.value (𝕋) Gates.law97.law φ (address X b) ≠ Gates.value (𝕋) Gates.law97.law φ (address X c)) : False := by
  have vp := V.late.v_pos
  have per := V.late.per
  obtain ⟨n₁, n, p₁, p, ha₁, ha, g₁, hm, hσ₁, on, ⟨q₁, hV₁, ph₁, vt₁, hs₁, hq₁⟩, l, f, ch, last⟩ :=
    reach_third (φ := φ) fr d full mv sp x2 y4 V (by omega) ag ne
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have sp2 := sp.shift per (-2)
  obtain ⟨n₂, hV₂, ha₂, hσ₂, ⟨q₂, ph₂, vt₂, hs₂, hq₂⟩, on₂⟩ := sp2.dir V d full (by omega) (by omega)
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p : Int) = _; rw [← n₂.1.length_V, hV₂]
  have d7 : (𝕋).d = 6 := by change (O.d : Int) = 6; omega
  have L19 : ∀ m, Gates.L (𝕋) Gates.law97.law m = (𝕋).a m + 15 * (𝕋).p m := by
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
  exact ch.rounds W (sharp97 (C := C) d X.2) (LapD.shift V (K := 15) (by omega) rfl (by show (O.d : Int) ≤ 25; omega) full mv) (LapD.twin V (K := 15) (A₀ := Gates.law97) (by omega) rfl (by show (O.d : Int) ≤ 25; omega) full mv) (by omega) (i₀ := i₂) (i₁ := i₁) (i₂ := l)
    (Nat.le_refl _) (by rw [e₂]; exact g₂) (by rw [e₁]; exact g₁) (by rw [e₂, e₁]; exact hm₂) (by rw [e₁, last]; exact hm)
    (by rw [last, L19, ha, p]; omega) l₁ l₂

end Paths.Scene.Measure
