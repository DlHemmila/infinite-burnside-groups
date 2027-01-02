import InfiniteBurnside.Even.Both

/-! A run of 53 laps fixes the reading. The reading is close to the position. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X : ℤ → S.E} {f U : ℤ → S.E} {a : ℤ} {z : Obj S} {s : St S}

/-- A long piece of a line belongs to a signal. -/
theorem sg_of {t : ℤ → Option S.E} (ht : ∀ q < 0, t q = none) (hU : Cur S U) (nU : ¬ SL X U) {x y : ℤ} (h : On t U x y)
    (hy : x + 34 * per U ≤ y) : ∃ a ≤ x, Sg X t U a ∧ On t U a y := by
  have p := hU.1.pos
  obtain ⟨a, ⟨h1, h2⟩, hm⟩ := Int.exists_least_of_bdd (P := fun a => a ≤ x ∧ On t U a y) ⟨0, fun a ha => by
    by_contra hc
    have := ha.2 a le_rfl (by omega)
    rw [ht a (by omega)] at this; cases this⟩ ⟨x, le_rfl, h⟩
  refine ⟨a, h1, ⟨hU, nU, h2.mono le_rfl (by omega), fun hc => ?_⟩, h2⟩
  have := hm (a - 1) ⟨by omega, fun q h3 h4 => by
    by_cases e : q = a - 1
    · rw [e]; exact hc
    · exact h2 q (by omega) h4⟩
  omega

theorem long (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) U a)
    (h2 : On (Pi X z) U a (a + 53 * per U)) {v : ℤ} (hv : Rd X (.nd U) v) : Rd X z v := by
  have p := h.1.1.pos
  obtain ⟨_, k1, k2, k3⟩ := front R hX hz o h.1 h.2.1 (y := a + 53 * per U) (by omega) h2
  have k1' : ∀ q < a + 53 * per U, Pi X z q = Pi X (.nd U) q := fun q hq => (k1 q hq).symm
  have hy : Sg X (Pi X (.nd U)) U a := h.loc (by omega) k1
  have le : ∀ f x, Sg X (Pi X (.nd U)) f x → x ≤ a := fun f x hf => by
    by_contra hc
    have := (sg_two R hy hf (by omega) (e := x + 15 * per U) (fun q hq _ => k2 q hq)).1; omega
  have small : ∀ f x, Sg X (Pi X (.nd U)) f x → x + 34 * per f ≤ a + 53 * per U := fun f x hf => by
    rcases lt_or_eq_of_le (le f x hf) with c | c
    · have := (sg_two R hf hy c hf.2.2.1).1
      have := (sg_two R hf hy c hf.2.2.1).2; omega
    · subst c; rw [sg_eq R hf hy]; omega
  have back : ∀ r f x, r < a → Nx X (Pi X z) r x f → Nx X (Pi X (.nd U)) r x f := fun r f x hr hN => by
    have hx := hN.2.2 _ _ h hr
    refine hN.tr R k1 ?_
    rcases lt_or_eq_of_le hx with c | c
    · have := (sg_two R hN.1 h c hN.1.2.2.1).2; omega
    · subst c; rw [sg_eq R hN.1 h]; omega
  rcases hv with ⟨s, h3, h4, rfl⟩ | ⟨h3, h4⟩
  · have h5 := h3.tr R k1' (small _ _ h3.sg)
    rcases lt_or_eq_of_le (le _ _ h3.sg) with c | c
    · have ep : ps (Pi X z) s ↔ ps (Pi X (.nd U)) s := run_tr R k1' h3.sg hy c (by omega) _
      refine Or.inl ⟨s, h5, fun x f hN hL => h4 x f (back _ _ _ c hN) ?_, by unfold St.v; simp only [ep]⟩
      unfold Lk at hL ⊢; rwa [ep] at hL
    · have ef : s.f = U := by have := h3.sg; rw [c] at this; exact sg_eq R this hy
      have p1 : ps (Pi X z) s := by unfold ps lp; rw [ef, c]; exact h2.mono le_rfl (by have := s.gm; rw [ef] at this; omega)
      have p2 : ps (Pi X (.nd U)) s := by unfold ps lp; rw [ef, c]; exact fun q hq _ => k2 q hq
      refine Or.inl ⟨s, h5, fun x V hN hL => ?_, by unfold St.v; rw [if_pos p1, if_pos p2]⟩
      rcases hL with hL | hL
      · exact hL.1 p1
      · apply hL.1
        unfold lp; rw [ef, c]
        have hV := hN.1
        have pV := hV.1.1.pos
        have l := hN.2.1
        have e1 := (sg_two R h hV (by omega) h2).2
        obtain ⟨_, m1, _, _⟩ := front R hX hz o hV.1 hV.2.1 (y := x + 34 * per V) (by omega) hV.2.2.1
        have on : On (Pi X (.nd V)) U a (a + 53 * per U) := fun q h6 h7 => by rw [m1 q (by omega)]; exact h2 q h6 h7
        have nUV := sg_ne R hX hz o h hV (by omega)
        obtain ⟨b, _, _, b2, _, b4, _⟩ := lag R hX hV.1 hV.2.1 h.1 h.2.1 nUV (on.mono le_rfl (by omega))
        intro q h6 h7
        by_cases hb : a + 34 * per U ≤ b
        · rw [b2 q (by omega)]; exact on q h6 (by omega)
        · have := (b4 U (a + 34 * per U - 1) (a + 53 * per U) h.1 nUV (by omega) (on.mono (by omega) le_rfl)).1; omega
  · refine Or.inr ⟨fun s hs => ?_, by rw [h4, k3]⟩
    obtain ⟨s', h5⟩ := ch_go R hs
    have h6 := back _ _ _ (by have := h.nn; omega) h5.2
    have := go_ini h5
    have := Ch.ini _ _ h6 this.1
    exact h3 _ this

/-- The same for any piece of 53 laps. -/
theorem long' (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hU : Cur S U) (nU : ¬ SL X U) {x : ℤ}
    (h : On (Pi X z) U x (x + 53 * per U)) {v : ℤ} (hv : Rd X (.nd U) v) : Rd X z v := by
  have p := hU.1.pos
  obtain ⟨a, h1, h2, h3⟩ := sg_of (fun q hq => Pi_neg hq) hU nU h (by omega)
  exact long R hX hz o h2 (h3.mono le_rfl (by omega)) hv

theorem bt_ends (R : Rules S n) (hX : Cur S X) (hU : Cur S U) (nU : ¬ SL X U) :
    (bt X (.nd (rvl U)) - bt X (.nd U)).natAbs ≤ 38 * per X := by
  have nU' : ¬ SL X (rvl U) := fun h => nU h.rvl_right
  have hz : (Obj.nd U).ok := hU.1
  have hz' : (Obj.nd (rvl U)).ok := hU.1.rvl
  have e1 := ends' R hX hU nU
  have e2 := ends' R hX hU.rvl nU'
  rw [rvl_rvl] at e2
  have b1 := bt_bd R hX hz (off_nd nU)
  have b2 := bt_bd R hX hz' (off_nd nU')
  omega

theorem ch_near (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Ch X z s) :
    (s.A - 2 * bt X z).natAbs ≤ 38 * per X ∧ (s.B - 2 * bt X z).natAbs ≤ 38 * per X := by
  induction h with
  | ini a f h _ =>
    have p := h.1.1.1.pos
    have e1 := (front R hX hz o h.1.1 h.1.2.1 (by omega) h.1.2.2.1).2.2.2
    have e2 := bt_ends R hX h.1.1 h.1.2.1
    simp only [St.ini]; omega
  | nxt s a f _ _ _ ih => simp only [St.nx]; split <;> exact ⟨by first | exact ih.1 | exact ih.2, by first | exact ih.1 | exact ih.2⟩

theorem rd_near (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) {v : ℤ} (h : Rd X z v) :
    (v - 2 * bt X z).natAbs ≤ 38 * per X := by
  rcases h with ⟨s, h1, _, rfl⟩ | ⟨_, rfl⟩
  · have := ch_near R hX hz o h1
    unfold St.v; split
    · exact this.1
    · exact this.2
  · simp

end EB
