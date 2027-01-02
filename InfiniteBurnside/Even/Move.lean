import InfiniteBurnside.Even.Long

/-! Readings and symmetries. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X X₂ : ℤ → S.E} {f U : ℤ → S.E} {a : ℤ} {z z₂ : Obj S} {s : St S}

/-- A symmetry: it moves lines by `g`, and positions by `u ↦ ε u + κ`. -/
structure Mv (X : ℤ → S.E) (z : Obj S) (X₂ : ℤ → S.E) (z₂ : Obj S) (g : G) (ε κ : ℤ) : Prop where
  ne : ε ≠ 0
  pi : ∀ q, Pi X₂ z₂ q = (Pi X z q).map (fun e => g • e)
  bz : bt X₂ z₂ = ε * bt X z + κ
  sl : ∀ f, SL X₂ (g • f) ↔ SL X f
  pf : ∀ f, Cur S f → ¬ SL X f → ∀ q, Pi X₂ (.nd (g • f)) q = (Pi X (.nd f) q).map (fun e => g • e)
  bf : ∀ f, Cur S f → ¬ SL X f → bt X₂ (.nd (g • f)) = ε * bt X (.nd f) + κ

def St.mv (s : St S) (g : G) (ε κ : ℤ) : St S := ⟨s.h, s.a, g • s.f, ε * s.A + 2 * κ, ε * s.B + 2 * κ⟩

theorem on_mv {t t₂ : ℤ → Option S.E} {g : G} (h : ∀ q, t₂ q = (t q).map (fun e => g • e)) (x y : ℤ) :
    On t₂ (g • f) x y ↔ On t f x y := by
  unfold On
  refine forall_congr' (fun q => forall_congr' (fun _ => forall_congr' (fun _ => ?_)))
  rw [h q, Pi.smul_apply]
  constructor
  · intro h1; rcases ht : t q with _ | e
    · rw [ht] at h1; cases h1
    · rw [ht] at h1; rw [MulAction.injective g (Option.some.inj h1)]
  · intro h1; rw [h1]; rfl

variable {g : G} {ε κ : ℤ}

theorem Mv.sg (m : Mv X z X₂ z₂ g ε κ) : Sg X₂ (Pi X₂ z₂) (g • f) a ↔ Sg X (Pi X z) f a := by
  unfold Sg
  rw [m.sl, per_smul, on_mv m.pi, m.pi, Pi.smul_apply]
  have h1 : Cur S (g • f) ↔ Cur S f := ⟨fun h => h.of_smul, fun h => h.smul g⟩
  rw [h1]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => not_congr ?_)))
  constructor
  · intro h2; rcases ht : Pi X z (a - 1) with _ | e
    · rw [ht] at h2; cases h2
    · rw [ht] at h2; rw [MulAction.injective g (Option.some.inj h2)]
  · intro h2; rw [h2]; rfl

theorem Mv.nx (m : Mv X z X₂ z₂ g ε κ) {r : ℤ} : Nx X₂ (Pi X₂ z₂) r a (g • f) ↔ Nx X (Pi X z) r a f := by
  unfold Nx; rw [m.sg]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ⟨fun h f' a' h1 => h (g • f') a' (m.sg.mpr h1), fun h f' a' h1 => ?_⟩))
  rw [← smul_inv_smul g f', m.sg] at h1
  exact h _ a' h1

theorem Mv.lk (m : Mv X z X₂ z₂ g ε κ) (hf : Cur S f) (nf : ¬ SL X f) :
    Lk (Pi X₂ z₂) (Pi X₂ (.nd (rvl (g • f)))) (s.mv g ε κ) ↔ Lk (Pi X z) (Pi X (.nd (rvl f))) s := by
  have h := m.pf (rvl f) hf.rvl (fun h => nf h.rvl_right)
  have hg : (s.mv g ε κ).g = s.g := by unfold St.g St.mv; simp only [per_smul]
  unfold Lk ps lp; rw [hg, rvl_smul]
  simp only [St.mv, per_smul]
  rw [on_mv m.pi, on_mv h, on_mv h]

theorem Mv.ps (m : Mv X z X₂ z₂ g ε κ) : EB.ps (Pi X₂ z₂) (s.mv g ε κ) ↔ EB.ps (Pi X z) s := by
  have hg : (s.mv g ε κ).g = s.g := by unfold St.g St.mv; simp only [per_smul]
  unfold EB.ps lp; rw [hg]; simp only [St.mv, per_smul]; rw [on_mv m.pi]

theorem Mv.ch (m : Mv X z X₂ z₂ g ε κ) (h : Ch X z s) : Ch X₂ z₂ (s.mv g ε κ) := by
  induction h with
  | ini a f h h1 =>
    have e1 := m.bf f h.1.1 h.1.2.1
    have e2 := m.bf (rvl f) h.1.1.rvl (fun h' => h.1.2.1 h'.rvl_right)
    have := Ch.ini a (g • f) (m.nx.mpr h) (by
      rw [rvl_smul, e1, e2]; intro h3
      exact h1 (mul_left_cancel₀ m.ne (by linarith)))
    convert this using 1
    unfold St.ini St.mv; simp only [rvl_smul, e1, e2]
    congr 1 <;> ring
  | nxt s a f h h1 h2 ih =>
    have := Ch.nxt _ a (g • f) ih (m.nx.mpr h1) ((m.lk h1.1.1 h1.1.2.1).mpr h2)
    convert this using 1
    unfold St.nx; simp only [m.ps]
    unfold St.mv; simp only [per_smul]; split <;> rfl

theorem Mv.ch_inv (m : Mv X z X₂ z₂ g ε κ) {s₂ : St S} (h : Ch X₂ z₂ s₂) : ∃ s, Ch X z s := by
  induction h with
  | ini a f h h1 =>
    rw [← smul_inv_smul g f] at h h1
    have h := m.nx.mp h
    refine ⟨_, Ch.ini a _ h (fun h3 => h1 ?_)⟩
    rw [rvl_smul, m.bf _ h.1.1 h.1.2.1, m.bf _ h.1.1.rvl (fun h' => h.1.2.1 h'.rvl_right), h3]
  | nxt _ _ _ _ _ _ ih => exact ih

theorem Mv.rd (m : Mv X z X₂ z₂ g ε κ) {v : ℤ} (h : Rd X z v) : Rd X₂ z₂ (ε * v + 2 * κ) := by
  rcases h with ⟨s, h1, h2, rfl⟩ | ⟨h1, rfl⟩
  · refine Or.inl ⟨_, m.ch h1, fun a f h3 h4 => ?_, ?_⟩
    · rw [← smul_inv_smul g f] at h3 h4
      have h3 := m.nx.mp h3
      exact h2 _ _ h3 ((m.lk h3.1.1 h3.1.2.1).mp h4)
    · unfold St.v; simp only [m.ps]; split <;> simp only [St.mv]
  · exact Or.inr ⟨fun s hs => by obtain ⟨s', h⟩ := m.ch_inv hs; exact h1 _ h, by rw [m.bz]; ring⟩

/-! The three symmetries. -/
theorem rd_rvl (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) {v : ℤ} (h : Rd X z v) : Rd (rvl X) z (-v) := by
  have m : Mv X z (rvl X) z (1 : G) (-1) 0 := by
    refine ⟨by norm_num, fun q => ?_, by rw [bt_rvl R hX.1 hz o]; ring, fun f => ?_, fun f hf nf q => ?_, fun f hf nf => ?_⟩
    · rw [Pi_rvl R hX.1 hz o]; cases Pi X z q <;> simp
    · rw [one_smul]; exact ⟨sl_rvl_left, fun h => (SL.rvl X).symm.trans h⟩
    · have hk : (Obj.nd f).ok := hf.1
      rw [one_smul, Pi_rvl R hX.1 hk (off_nd nf)]; cases Pi X (.nd f) q <;> simp
    · have hk : (Obj.nd f).ok := hf.1
      rw [one_smul, bt_rvl R hX.1 hk (off_nd nf)]; ring
  have := m.rd h; rwa [show -1 * v + 2 * 0 = -v by ring] at this

theorem pth_shX (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (c q : ℤ) :
    pth (shf X c) z q = pth X z (q + c) := by
  unfold pth; rw [rvl_shf, T_shL R hX.rvl hz o.2]; congr 1; ring

theorem lv_shX (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (c : ℤ) : Lv (shf X c) z = Lv X z - c := by
  have h := Lv_spec R hX hz o
  apply Lvs.eq
  refine ⟨fun q hq => by rw [pth_shX R hX hz o, h.1 _ (by omega)]; rfl, ?_⟩
  rw [pth_shX R hX hz o, shf_apply, show Lv X z - c + c = Lv X z by ring]; exact h.2

theorem Off.shX (o : Off X z) (c : ℤ) : Off (shf X c) z := by
  cases z with
  | pt a => exact ⟨trivial, trivial⟩
  | nd f =>
    refine ⟨fun ⟨d, h⟩ => o.1 ⟨d - c, fun q => ?_⟩, fun ⟨d, h⟩ => o.2 ⟨d + c, fun q => ?_⟩⟩
    · have := h (q - c); simp only [shf_apply] at this
      rw [show q - c + c = q by ring] at this; rw [this]; congr 1; ring
    · have := h (q + c); rw [rvl_shf] at this; simp only [shf_apply] at this
      rw [show q + c + -c = q by ring] at this; rw [this]; congr 1; ring

theorem cw_shX (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (c : ℤ) : cw (shf X c) z = cw X z - c := by
  obtain ⟨s, s', b, h1, h2, h3, e1, e2⟩ := cw_spec R hX hz o
  have hp : Lin S (shf X c) := hX.shf c
  have o₁ : Adm z (.nd X) := o.1.symm
  have o₂ : Adm z (.nd (rvl X)) := o.2.symm
  have k : Com (shf X c) z (s - c - b + 1) (s' + c - b + 1) := by
    refine ⟨s - c, s' + c, b, fun q => ?_, fun q => ?_, ?_, rfl, rfl⟩
    · rw [pth_shX R hX hz o, h1, rvl_shf, T_shR R hX.rvl hz o₂]; congr 2; ring
    · have h2' := h2 (q - c)
      rw [rvl_rvl] at h2'
      rw [rvl_shf, pth_shX R hX.rvl hz o.rvl, ← sub_eq_add_neg, h2', rvl_shf, rvl_rvl, T_shR R hX hz o₁]; congr 2; ring
    · rw [rvl_shf]
      have e1 : T z (.nd (shf X c)) = T z (.nd X) := funext (T_shR R hX hz o₁ c)
      have e2 : T z (.nd (shf (rvl X) (-c))) = T z (.nd (rvl X)) := funext (T_shR R hX.rvl hz o₂ (-c))
      rw [e1, e2]; exact h3
  rw [k.cw R hp hz (o.shX c), e1]; ring

theorem pi_shX (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (c : ℤ) : Pi (shf X c) z = Pi X z := by
  funext q
  by_cases hq : 0 ≤ q
  · rw [Pi_nn hq, Pi_nn hq, cw_shX R hX hz o, pth_shX R hX hz o]; congr 1; ring
  · rw [Pi_neg (by omega), Pi_neg (by omega)]

theorem bt_shX (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (c : ℤ) : bt (shf X c) z = bt X z - 2 * c := by
  have l1 := lv_shX R hX hz o c
  have l2 := lv_shX R hX.rvl hz o.rvl (-c)
  have w1 := cw_shX R hX hz o c
  have w2 := cw_shX R hX.rvl hz o.rvl (-c)
  have hm : md (shf X c) z = md X z := by unfold md; rw [rvl_shf, l1, l2, w1, w2]; congr 2 <;> ring
  have c1 : Lc (shf X c) z = Lc X z - c := by unfold Lc; rw [l1, w1, hm]; omega
  have c2 : Lc (shf (rvl X) (-c)) z = Lc (rvl X) z + c := by
    unfold Lc; rw [l2, w2, ← rvl_shf, md_rvl, hm, md_rvl]; omega
  unfold bt; rw [rvl_shf, c1, c2, l1, l2, per_shf]
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem rd_shX (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (c : ℤ) {v : ℤ} (h : Rd X z v) :
    Rd (shf X c) z (v - 4 * c) := by
  have m : Mv X z (shf X c) z (1 : G) 1 (-2 * c) := by
    refine ⟨by norm_num, fun q => ?_, by rw [bt_shX R hX.1 hz o]; ring, fun f => ?_, fun f hf nf q => ?_, fun f hf nf => ?_⟩
    · rw [pi_shX R hX.1 hz o]; cases Pi X z q <;> simp
    · rw [one_smul]; exact ⟨fun h => (SL.shf X c).trans h, fun h => (SL.shf X c).symm.trans h⟩
    · have hk : (Obj.nd f).ok := hf.1
      rw [one_smul, pi_shX R hX.1 hk (off_nd nf)]; cases Pi X (.nd f) q <;> simp
    · have hk : (Obj.nd f).ok := hf.1
      rw [one_smul, bt_shX R hX.1 hk (off_nd nf)]; ring
  have := m.rd h; rwa [show 1 * v + 2 * (-2 * c) = v - 4 * c by ring] at this

theorem pth_sm (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (g : G) (q : ℤ) :
    pth (g • X) (sm g z) q = (pth X z q).map (fun e => g • e) := by
  unfold pth; rw [rvl_smul]; exact T_smul R (u := .nd (rvl X)) hX.rvl hz o.2 g q

theorem off_sm (o : Off X z) (g : G) : Off (g • X) (sm g z) := by
  refine ⟨adm_sm g o.1, ?_⟩
  rw [rvl_smul]; exact adm_sm g o.2

theorem map_sm_inj {g : G} {x y : Option S.E} (h : x.map (fun e => g • e) = y.map (fun e => g • e)) : x = y :=
  Option.map_injective (MulAction.injective g) h

theorem lv_sm (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (g : G) : Lv (g • X) (sm g z) = Lv X z := by
  have h := Lv_spec R hX hz o
  apply Lvs.eq
  refine ⟨fun q hq => by rw [pth_sm R hX hz o, h.1 _ hq]; rfl, fun hc => h.2 ?_⟩
  rw [pth_sm R hX hz o] at hc
  exact map_sm_inj (g := g) hc

theorem cw_sm (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (g : G) : cw (g • X) (sm g z) = cw X z := by
  obtain ⟨s, s', b, h1, h2, h3, e1, e2⟩ := cw_spec R hX hz o
  have k1 : ∀ q, T (sm g z) (.nd (g • X)) q = (T z (.nd X) q).map (fun e => g • e) :=
    T_smul R (v := .nd X) hz hX o.1.symm g
  have k2 : ∀ q, T (sm g z) (.nd (g • rvl X)) q = (T z (.nd (rvl X)) q).map (fun e => g • e) :=
    T_smul R (v := .nd (rvl X)) hz hX.rvl o.2.symm g
  have cm : ∀ x : Option S.E, (x.map S.inv).map (fun e => g • e) = (x.map (fun e => g • e)).map S.inv := fun x => by
    cases x with
    | none => rfl
    | some e => exact congrArg some (S.smul_inv g e)
  have k : Com (g • X) (sm g z) (cw X z) (cw (rvl X) z) := by
    refine ⟨s, s', b, fun q => ?_, fun q => ?_, ⟨fun q hq => ?_, fun hc => ?_⟩, e1, e2⟩
    · rw [pth_sm R hX hz o, h1, rvl_smul, k2, cm]
    · have := h2 q; rw [rvl_rvl] at this
      rw [rvl_smul, pth_sm R hX.rvl hz o.rvl, this, rvl_smul, rvl_rvl, k1, cm]
    · rw [rvl_smul, k1, k2, h3.1 q hq]
    · rw [rvl_smul, k1, k2] at hc; exact h3.2 (map_sm_inj hc)
  exact k.cw R (hX.smul g) (ok_sm g hz) (off_sm o g)

theorem bt_sm (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (g : G) : bt (g • X) (sm g z) = bt X z := by
  unfold bt Lc md
  rw [rvl_rvl, rvl_smul, rvl_rvl, lv_sm R hX hz o, lv_sm R hX.rvl hz o.rvl, cw_sm R hX hz o, cw_sm R hX.rvl hz o.rvl, per_smul]

theorem pi_sm (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (g : G) (q : ℤ) :
    Pi (g • X) (sm g z) q = (Pi X z q).map (fun e => g • e) := by
  by_cases hq : 0 ≤ q
  · rw [Pi_nn hq, Pi_nn hq, cw_sm R hX hz o, pth_sm R hX hz o]
  · rw [Pi_neg (by omega), Pi_neg (by omega)]; rfl

theorem sl_sm (g : G) {f f' : ℤ → S.E} (h : SL f f') : SL (g • f) (g • f') := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, Or.inl rfl⟩
  · exact ⟨k, Or.inr (by rw [rvl_smul]; rfl)⟩

theorem rd_sm (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (g : G) {v : ℤ} (h : Rd X z v) :
    Rd (g • X) (sm g z) v := by
  have m : Mv X z (g • X) (sm g z) g 1 0 := by
    refine ⟨by norm_num, pi_sm R hX.1 hz o g, by rw [bt_sm R hX.1 hz o]; ring, fun f => ?_, fun f hf nf q => ?_, fun f hf nf => ?_⟩
    · refine ⟨fun h => ?_, sl_sm g⟩
      have := sl_sm g⁻¹ h; rwa [inv_smul_smul, inv_smul_smul] at this
    · have hk : (Obj.nd f).ok := hf.1
      exact pi_sm R hX.1 hk (off_nd nf) g q
    · have hk : (Obj.nd f).ok := hf.1
      have := bt_sm R hX.1 hk (off_nd nf) g; simp only [sm] at this; rw [this]; ring
  have := m.rd h; rwa [show 1 * v + 2 * 0 = v by ring] at this

/-- The reading of an end depends only on the line. -/
theorem rd_shf (R : Rules S n) (hX : Cur S X) (hf : Cur S f) (nf : ¬ SL X f) (c : ℤ) {v : ℤ} (h : Rd X (.nd f) v) :
    Rd X (.nd (shf f c)) v := by
  have m : Mv X (.nd f) X (.nd (shf f c)) (1 : G) 1 0 := by
    refine ⟨by norm_num, fun q => ?_, by rw [bt_shf R hX hf nf]; ring, fun f => by rw [one_smul], fun f _ _ q => ?_, fun f _ _ => ?_⟩
    · rw [pi_shf R hX hf nf]; cases Pi X (.nd f) q <;> simp
    · rw [one_smul]; cases Pi X (.nd f) q <;> simp
    · rw [one_smul]; ring
  have := m.rd h; rwa [show 1 * v + 2 * 0 = v by ring] at this

theorem rd_SL (R : Rules S n) (hX : Cur S X) (hf : Cur S f) (nf : ¬ SL X f) (hs : SL f U) {v : ℤ} (h : Rd X (.nd f) v) :
    Rd X (.nd U) v := by
  obtain ⟨c, rfl | rfl⟩ := hs
  · exact rd_shf R hX hf nf c h
  · obtain ⟨w, h1, h2⟩ := both R hX hf nf
    rw [h.uniq R h1]
    exact rd_shf R hX hf.rvl (fun h => nf h.rvl_right) c h2

end EB
