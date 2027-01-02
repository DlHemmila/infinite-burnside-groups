import InfiniteBurnside.Even.Both

/-! A run of 46 laps fixes the reading. The reading is close to the position. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X : ℤ → S.E} {f U V : ℤ → S.E} {a b s m v : ℤ} {z : Obj S}

/-- A long piece of a line belongs to a signal. -/
theorem sg_of {t : ℤ → Option S.E} (ht : ∀ q < 0, t q = none) (hU : Cur S U) (nU : ¬ SL X U) {x y : ℤ} (h : On t U x y)
    (hy : x + 27 * per U ≤ y) : ∃ a ≤ x, Sg X t U a ∧ On t U a y := by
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

/-- The back end of a line loses at most 19 laps of a run that the front end sees, and at most 12 if the line has no larger period. So it still sees a signal. -/
theorem back_sees (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) (h : Sg X (Pi X (.nd V)) U a) (ne : ¬ SL U V)
    (hm : On (Pi X (.nd V)) U a (a + m)) (hm' : 46 * per U ≤ m ∨ (39 * per U ≤ m ∧ per V ≤ per U)) : Cs X V U a := by
  have p := h.1.1.pos
  obtain ⟨b, b1, _, _, b2, _, b4, _⟩ := lag R hX hV nV h.1 h.2.1 ne h.2.2.1
  refine ⟨h, h.1, h.2.1, fun q h1 h2 => ?_, by rw [b2 _ (by omega)]; exact h.2.2.2⟩
  by_cases hb : a + 27 * per U ≤ b
  · rw [b2 q (by omega)]; exact h.2.2.1 q h1 h2
  · exfalso
    have := b4 U (a + 27 * per U - 1) (a + m) h.1 ne (by omega) (hm.mono (by omega) le_rfl)
    rcases hm' with h' | ⟨h', h''⟩
    · have := this.1; omega
    · have := this.2 h''; omega

theorem long_vl (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) U a) (h2 : On (Pi X z) U a (a + 46 * per U))
    (hv : Vl X U v) : Rd X z v := by
  have p := h.1.1.pos
  refine inh_rd R hX hz o hv (ps_46 h h2) (fun _ _ => True) (fun _ _ _ _ => trivial) (fun V b hV hb _ => ⟨?_, fun _ _ _ _ => trivial⟩)
  have pV := hV.1.1.pos
  have F := fr_of R hX hz o hV
  have l := (sg_two R h hV hb h2).2
  have sU := (F.sg U a hb.le).mpr h
  have on : On (Pi X (.nd V)) U a (a + 46 * per U) := fun q h3 h4 => by rw [F.ag q (by omega)]; exact h2 q h3 h4
  exact ⟨back_sees R hX hV.1 hV.2.1 sU (sg_ne R hX hz o h hV hb) on (Or.inl le_rfl), Or.inl (ps_46 sU on)⟩

theorem long (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) U a)
    (h2 : On (Pi X z) U a (a + 46 * per U)) {v : ℤ} (hv : Rd X (.nd U) v) : Rd X z v :=
  long_vl R hX hz o h h2 ((rd_end R hX h.1 h.2.1).mp hv)

/-- The same for any piece of 46 laps. -/
theorem long' (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hU : Cur S U) (nU : ¬ SL X U) {x : ℤ}
    (h : On (Pi X z) U x (x + 46 * per U)) {v : ℤ} (hv : Rd X (.nd U) v) : Rd X z v := by
  have p := hU.1.pos
  obtain ⟨a, h1, h2, h3⟩ := sg_of (fun q hq => Pi_neg hq) hU nU h (by omega)
  exact long_vl R hX hz o h2 (h3.mono le_rfl (by omega)) ((rd_end R hX hU nU).mp hv)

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

theorem rd_near (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) {v : ℤ} (h : Rd X z v) : (v - 2 * bt X z).natAbs ≤ 38 * per X := by
  rcases rd_ini R hX hz o h with rfl | ⟨W, a, h1, h2, rfl⟩
  · simp
  · have := bt_ends R hX h1.1 h1.2.1
    rw [h2] at this; omega

end EB
