import InfiniteBurnside.Even.Move

/-! A window on a later line fixes the reading: starts, and the lines without long runs. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V : ℤ → S.E} {b b' : Obj S} {s : St S}

/-- A marker that cannot be continued to the left. -/
def Sta (Y : ℤ → S.E) (N : ℕ) (Z : ℤ → S.E) (e : ℤ) : Prop := Mk Y N Z e ∧ Y (e - 1) ≠ Z (e - 1)

theorem Sta.lap {N : ℕ} {e : ℤ} (hY : Lin S Y) (h : Sta Y N Z e) (k : ℤ) :
    ∃ Z', per Z' = per Z ∧ Sta Y N Z' (e + k * per Y) := by
  have hp : per (EB.shf ((sh Y ^ k) • Z) (-(k * per Y))) = per Z := by rw [per_shf, per_smul]
  have key : ∀ q, Y q = EB.shf ((sh Y ^ k) • Z) (-(k * per Y)) q ↔ Y (q - k * per Y) = Z (q - k * per Y) := fun q => by
    simp only [shf_apply, Pi.smul_apply]
    have e1 := hY.sh_zpow k (q - k * per Y)
    rw [sub_add_cancel] at e1
    rw [← e1, ← sub_eq_add_neg]
    exact ⟨fun h => MulAction.injective _ h, fun h => by rw [h]⟩
  refine ⟨_, hp, ⟨(h.1.1.smul _).shf _, fun q h1 h2 => (key q).mpr (h.1.2 _ (by omega) (by rw [hp] at h2; omega))⟩, fun hc => h.2 ?_⟩
  have := (key _).mp hc
  rwa [show e + k * (per Y : ℤ) - 1 - k * per Y = e - 1 by ring] at this

theorem Sta.shf {N : ℕ} {e : ℤ} (h : Sta Y N Z e) (c : ℤ) : Sta (EB.shf Y c) N (EB.shf Z c) (e - c) :=
  ⟨h.1.shf c, by simp only [shf_apply]; rw [show e - c - 1 + c = e - 1 by ring]; exact h.2⟩

/-- There is a start in every lap. -/
theorem sta_at (R : Rules S n) (hY : Ltr Y) {N : ℕ} {e : ℤ} (h : Mk Y N Z e) (w : ℤ) :
    ∃ Z' σ, per Z' = per Z ∧ Sta Y N Z' σ ∧ w < σ ∧ σ ≤ w + per Y := by
  have hp := hY.1.pos
  obtain ⟨a, ⟨h1, h2⟩, hm⟩ := Int.exists_least_of_bdd (P := fun a => a ≤ e ∧ ∀ q, a ≤ q → q < e + N * per Z → Y q = Z q)
    ⟨e + N * per Z - (7 * per Z + per Y), fun a ha => by have := hY.short R h.1 ha.2; omega⟩ ⟨e, le_rfl, h.2⟩
  have h3 : Sta Y N Z a := ⟨⟨h.1, fun q h3 h4 => h2 q h3 (by omega)⟩, fun hc => by
    have := hm (a - 1) ⟨by omega, fun q h3 h4 => by
      by_cases c : q = a - 1
      · rw [c]; exact hc
      · exact h2 q (by omega) h4⟩
    omega⟩
  have e1 := Int.emod_nonneg (a - (w + 1)) (show (per Y : ℤ) ≠ 0 by omega)
  have e2 := Int.emod_lt_of_pos (a - (w + 1)) (show (0 : ℤ) < per Y by omega)
  have e3 := Int.emod_add_mul_ediv (a - (w + 1)) (per Y)
  have e4 : -((a - (w + 1)) / (per Y : ℤ)) * per Y = -((per Y : ℤ) * ((a - (w + 1)) / per Y)) := by ring
  obtain ⟨Z', p, m⟩ := h3.lap hY.1 (-((a - (w + 1)) / per Y))
  exact ⟨Z', _, p, m, by rw [e4]; omega, by rw [e4]; omega⟩

/-- **Contact step.** A current line that contains a piece of `Y` from before a start on ends before its marker does. -/
theorem stp (R : Rules S n) {N : ℕ} {σ : ℤ} (hm : Sta Y N Z σ) (hN : 15 ≤ N) (hV : Cur S V) {g t : ℤ} (hg : g < σ)
    (h : ∀ q, g ≤ q → q < t → Y q = V q) : t < σ + 15 * per Z := by
  by_contra hc
  have p := hm.1.1.1.pos
  have hN' : (15 : ℤ) * per Z ≤ N * per Z := by have := Nat.mul_le_mul_right (per Z) hN; exact_mod_cast this
  have : Z = V := cur_eq R hm.1.1 hV (a := σ) (b := σ + 15 * per Z) (fun q h1 h2 => by
    rw [← hm.1.2 q h1 (by omega), h q (by omega) (by omega)]) (Or.inl le_rfl)
  subst this
  exact hm.2 (h _ (by omega) (by omega))

/-- If the paths to the two ends of `V` separate before the place `P`, then `V` contains what follows later gaps. -/
theorem sepa (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) {P : ℤ} (h : ¬ Cl X (.nd V) (.nd (rvl V)) P)
    {g : ℤ → S.E} (hg : Lin S g) {x d l : ℤ} (hx : P ≤ d)
    (hc : x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + 15 * per g ∧ l ≤ x + 15 * per g)
    (hon : On (Pi X (.nd V)) g x (x + 15 * per g)) : ∃ s, ∀ q ≥ l, Pi X (.nd V) q = some (V (q + s)) := by
  have p := hg.pos
  have o : Off X (.nd V) := off_nd nV
  have hz : (Obj.nd V).ok := hV.1
  have h0 := Pi_some (hon x le_rfl (by omega))
  have oX : Off V (.nd (rvl X)) := off_x nV
  have oX' : Off V (.nd (rvl (rvl X))) := off_x (fun h' => nV (sl_rvl_left h'))
  obtain ⟨b₁, d1⟩ := bf_exists R (u := .nd (rvl X)) hX.1.rvl hV.1 oX
  obtain ⟨b₂, d2⟩ := bf_exists R (u := .nd (rvl (rvl X))) hX.1.rvl.rvl hV.1 oX'
  have : b₁ < cw X (.nd V) + P ∨ b₂ < cw (rvl X) (.nd V) + P := by
    by_contra hc
    exact h ⟨fun q hq => (d1.1 q (by omega)).symm, fun q hq => (d2.1 q (by omega)).symm⟩
  rcases this with c | c
  · obtain ⟨s, hs⟩ := after_g R (u := .nd (rvl X)) hX.1.rvl hV.1 oX (hg.shf (- cw X (.nd V))) d1 (x := cw X (.nd V) + x)
      (d := cw X (.nd V) + d) (l := cw X (.nd V) + l) (by omega) (by rw [per_shf]; omega)
      ((hon.pth (by omega)).mono le_rfl (by rw [per_shf]; omega))
    refine ⟨cw X (.nd V) + s, fun q hq => ?_⟩
    rw [Pi_nn (by omega)]; unfold pth; rw [hs _ (by omega)]; congr 2; ring
  · have hon' : On (Pi (rvl X) (.nd V)) g x (x + 15 * per g) := by rw [Pi_rvl R hX.1 hz o]; exact hon
    obtain ⟨s, hs⟩ := after_g R (u := .nd (rvl (rvl X))) hX.1.rvl.rvl hV.1 oX' (hg.shf (- cw (rvl X) (.nd V))) d2
      (x := cw (rvl X) (.nd V) + x) (d := cw (rvl X) (.nd V) + d) (l := cw (rvl X) (.nd V) + l) (by omega) (by rw [per_shf]; omega)
      ((hon'.pth (by omega)).mono le_rfl (by rw [per_shf]; omega))
    refine ⟨cw (rvl X) (.nd V) + s, fun q hq => ?_⟩
    rw [← Pi_rvl R hX.1 hz o, Pi_nn (by omega)]; unfold pth; rw [hs _ (by omega)]; congr 2; ring

/-- The common end of `b` runs on the later line `Y` from the place `max 0 w` to the place `E`, and `σ` is the first start after `w`. -/
structure Wi (X : ℤ → S.E) (b : Obj S) (Y Z : ℤ → S.E) (N : ℕ) (w σ E : ℤ) : Prop where
  hY : Ltr Y
  st : Sta Y N Z σ
  hN : 15 ≤ N
  on : On (Pi X b) Y (max 0 w) E
  lo : w < σ
  h0 : 0 ≤ σ + per Y + 11 * per Z
  hL : Lv X b < cw X b + σ + 15 * per Z

theorem Wi.rs (R : Rules S n) {N : ℕ} {w σ E : ℤ} (h : Wi X b Y Z N w σ E) : 8 * (per Z : ℤ) < per Y ∧ 0 < per Z := by
  have := (h.st.1.mono h.hN).bound R h.hY; push_cast at this
  exact ⟨by omega, h.st.1.1.1.pos⟩

/-- If every line of both chains is left before `E`, the readings agree. -/
theorem rd_same (R : Rules S n) {E : ℤ} (ht : ∀ q < E, Pi X b' q = Pi X b q) (hb : bt X b' = bt X b)
    (c : ∀ s, Ch X b s → ¬ On (Pi X b) s.f s.a E) (c' : ∀ s, Ch X b' s → ¬ On (Pi X b') s.f s.a E) {v : ℤ} (h : Rd X b v) : Rd X b' v := by
  have sm : ∀ {b}, (∀ s, Ch X b s → ¬ On (Pi X b) s.f s.a E) → ∀ s, Ch X b s → s.a + 34 * per s.f ≤ E := fun c s hs => by
    by_contra hc; exact c s hs (hs.sg.2.2.1.mono le_rfl (by omega))
  rcases h with ⟨s, h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · have h3 := h1.tr R ht (sm c s h1)
    have ep : ps (Pi X b') s ↔ ps (Pi X b) s := by
      have key : ∀ {b b' : Obj S}, (∀ q < E, Pi X b' q = Pi X b q) → ¬ On (Pi X b) s.f s.a E → ps (Pi X b) s → ps (Pi X b') s := by
        intro b b' ht hc hp q h3 h4
        have : s.a + s.g * per s.f ≤ E := by by_contra h5; exact hc (On.mono hp le_rfl (by omega))
        rw [ht q (by omega)]; exact hp q h3 h4
      exact ⟨key (fun q hq => (ht q hq).symm) (c' s h3), key ht (c s h1)⟩
    refine Or.inl ⟨s, h3, fun a f h4 h5 => ?_, by unfold St.v; simp only [ep]⟩
    have h6 := sm c' _ (Ch.nxt s a f h3 h4 h5)
    refine h2 a f (h4.tr R (fun q hq => (ht q hq).symm) h6) ?_
    unfold Lk at h5 ⊢; rwa [ep] at h5
  · refine Or.inr ⟨fun s hs => ?_, by rw [hb]⟩
    obtain ⟨s', h2⟩ := ch_go R hs
    have h3 := go_ini h2
    exact h1 _ (Ch.ini _ _ (h2.2.tr R (fun q hq => (ht q hq).symm) (sm c' _ h2.1)) h3.1)

/-- A line without 34 laps on it, and a line `V` that is followed beyond `E`: both ends of `V` agree with `b` for a while. -/
theorem Wi.late (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {w σ E : ℤ} (W : Wi X b Y Z 15 w σ E)
    (hE : σ + 4 * per Y + 15 * per Z ≤ E) {a : ℤ} (hV : Sg X (Pi X b) V a) (h : On (Pi X b) V a E) :
    Cl X (.nd V) (.nd (rvl V)) (σ + 2 * per Y + 10 * per Z) := by
  by_contra hc
  obtain ⟨r1, r2⟩ := W.rs R
  have lo := W.lo
  have h0 := W.h0
  have pV := hV.1.1.pos
  obtain ⟨_, f1, _, _⟩ := front R hX hb o hV.1 hV.2.1 (a := a) (y := max E (a + 34 * per V)) (by omega) (fun q h1 h2 => by
    by_cases c : q < E
    · exact h q h1 c
    · exact hV.2.2.1 q h1 (by omega))
  obtain ⟨Z₃, p, m⟩ := W.st.lap W.hY.1 3
  obtain ⟨Z₄, p4, m4⟩ := W.st.lap W.hY.1 4
  obtain ⟨s, hs⟩ := sepa R hX hV.1 hV.2.1 hc m.1.1.1 (x := σ + 3 * per Y) (d := max (σ + 3 * per Y) (σ + 2 * per Y + 10 * per Z))
    (l := σ + 3 * per Y + 8 * per Z) (by omega) (by rw [p]; omega) (fun q h1 h2 => by
      rw [p] at h2
      rw [f1 q (by omega), W.on q (by omega) (by omega), m.1.2 q h1 (by rw [p]; push_cast; exact h2)])
  have := stp R m4 le_rfl (hV.1.shf s) (g := σ + 3 * per Y + 8 * per Z) (t := E) (by omega) (fun q h1 h2 => by
    have e1 := hs q h1
    rw [f1 q (by omega), W.on q (by omega) h2] at e1; exact Option.some.inj e1)
  rw [p4] at this; omega

/-- No run of 34 laps on `Y`: all lines of the chain are left before `E`. -/
theorem Wi.one (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {w σ E : ℤ} (W : Wi X b Y Z 15 w σ E)
    (hE : σ + 4 * per Y + 15 * per Z ≤ E) (h34 : ¬ Has Y 34) : ∀ s, Ch X b s → ¬ On (Pi X b) s.f s.a E := by
  obtain ⟨r1, r2⟩ := W.rs R
  have lo := W.lo
  have h0 := W.h0
  have hL := W.hL
  obtain ⟨Z₂, p2, m2⟩ := W.st.lap W.hY.1 2
  have arc : On (Pi X b) Z₂ (σ + 2 * per Y + 3 * per Z) (σ + 2 * per Y + 3 * per Z + 7 * per Z₂) := fun q h3 h4 => by
    rw [p2] at h4; rw [W.on q (by omega) (by omega), m2.1.2 q (by omega) (by rw [p2]; push_cast; omega)]
  intro s hs
  induction hs with
  | ini a V h h1 =>
    intro h2
    have cl := W.late R hX hb o hE h.1 h2
    have pV := h.1.1.1.pos
    obtain ⟨c1, f1, _, _⟩ := front R hX hb o h.1.1 h.1.2.1 (a := a) (y := max E (a + 34 * per V)) (by omega) (fun q h3 h4 => by
      by_cases c : q < E
      · exact h2 q h3 c
      · exact h.1.2.2.1 q h3 (by omega))
    have hz : (Obj.nd V).ok := h.1.1.1
    have hz' : (Obj.nd (rvl V)).ok := h.1.1.1.rvl
    have oV := off_nd h.1.2.1
    have oV' : Off X (.nd (rvl V)) := off_nd (fun h' => h.1.2.1 h'.rvl_right)
    have l1 : Lv X (.nd V) = Lv X b := ((Lv_spec R hX.1 hb o).agree (e := cw X b + E) (by omega) (fun q hq => c1.1 q (by omega))).eq
    have w1 := (c1.cw R hX.1 hb o hz oV m2.1.1.1 (by rw [p2]; omega) arc).1
    have cc := cl.cw R hX.1 hz oV hz' oV' m2.1.1.1 (x := σ + 2 * per Y + 3 * per Z) (by rw [p2]; omega) (fun q h3 h4 => by
      rw [f1 q (by rw [p2] at h4; omega)]; exact arc q h3 h4)
    exact h1 (cl.bt R hX.1 hz oV hz' oV' cc (by omega) (Or.inl (by omega))).symm
  | nxt s a V h h1 h2 ih =>
    intro h3
    have cl := W.late R hX hb o hE h1.1 h3
    have pV := h1.1.1.1.pos
    have ps' := h.sg.1.1.pos
    obtain ⟨_, f1, _, _⟩ := front R hX hb o h1.1.1 h1.1.2.1 (a := a) (y := max E (a + 34 * per V)) (by omega) (fun q h3' h4 => by
      by_cases c : q < E
      · exact h3 q h3' c
      · exact h1.1.2.2.1 q h3' (by omega))
    -- the place where the line before is left
    have ex : ∃ x, s.a ≤ x ∧ x < E ∧ Pi X b x ≠ some (s.f x) ∧ On (Pi X b) s.f s.a x := by
      have : ∃ x, s.a ≤ x ∧ x < E ∧ Pi X b x ≠ some (s.f x) := by
        by_contra hc; push_neg at hc; exact ih (fun q h4 h5 => hc q h4 h5)
      obtain ⟨x, ⟨x1, x2, x3⟩, hm⟩ := Int.exists_least_of_bdd (P := fun x => s.a ≤ x ∧ x < E ∧ Pi X b x ≠ some (s.f x)) ⟨s.a, fun x hx => hx.1⟩ this
      refine ⟨x, x1, x2, x3, fun q h4 h5 => ?_⟩
      by_contra hc
      have := hm q ⟨h4, by omega, hc⟩; omega
    obtain ⟨x, x1, x2, x3, x4⟩ := ex
    have x5 : s.a + 34 * per s.f ≤ x := by
      by_contra hc; exact x3 (h.sg.2.2.1 x x1 (by omega))
    have hz : (Obj.nd V).ok := h1.1.1.1
    have hz' : (Obj.nd (rvl V)).ok := h1.1.1.1.rvl
    have oV := off_nd h1.1.2.1
    have oV' : Off X (.nd (rvl V)) := off_nd (fun h' => h1.1.2.1 h'.rvl_right)
    -- it starts before `Y`, and both ends of `V` leave it at the same place
    have x7 : x < σ + 2 * per Y + 10 * per Z := by
      have nn := h.sg.nn
      by_cases hc' : max 0 w ≤ s.a
      · exact absurd ⟨s.f, s.a, h.sg.1, fun q h4 h5 => by
          push_cast at h5
          have e1 := W.on q (by omega) (by omega)
          rw [x4 q h4 (by omega)] at e1; exact (Option.some.inj e1).symm⟩ h34
      · have := stp R W.st le_rfl h.sg.1 (g := max 0 w) (t := x) (by omega) (fun q h4 h5 => by
          have e1 := W.on q (by omega) (by omega)
          rw [x4 q (by omega) h5] at e1; exact (Option.some.inj e1).symm)
        omega
    have ag : ∀ q < σ + 2 * per Y + 10 * per Z, Pi X (.nd (rvl V)) q = Pi X b q := fun q hq => by
      rw [cl.pi R hX.1 hz oV hz' oV' h.sg.1.1 (x := s.a) (by omega) (fun q h4 h5 => by rw [f1 q (by omega)]; exact x4 q h4 (by omega)) q hq,
        f1 q (by omega)]
    have same : ∀ m, On (Pi X (.nd (rvl V))) s.f s.a m ↔ On (Pi X b) s.f s.a m := fun m => by
      have le : ∀ t : ℤ → Option S.E, t x ≠ some (s.f x) → On t s.f s.a m → m ≤ x := fun t ht hm => by
        by_contra hc; exact ht (hm x x1 (by omega))
      constructor
      · intro hm
        have := le _ (by rw [ag x x7]; exact x3) hm
        exact x4.mono le_rfl this
      · intro hm q h4 h5
        have := le _ x3 hm
        rw [ag q (by omega)]; exact hm q h4 h5
    unfold Lk ps lp at h2
    rw [same, same] at h2
    rcases h2 with h2 | h2
    · exact h2.1 h2.2
    · exact h2.1 h.sg.2.2.1

end EB
