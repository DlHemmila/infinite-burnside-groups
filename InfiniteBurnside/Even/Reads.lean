import InfiniteBurnside.Even.Newline2

/-! When two paths have the same readings. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- A piece of a later line on a current line is shorter than three laps. -/
theorem short3 (R : Rules S n) {Y V : ℤ → S.E} (hY : Ltr Y) (hV : Cur S V) {x y : ℤ} (h : ∀ q, x ≤ q → q < y → Y q = V q) :
    y < x + 3 * per Y := by
  by_contra hc
  obtain ⟨Z, e, hm⟩ := hY.has R
  obtain ⟨Z', σ, p, m, h1, h2⟩ := sta_at R hY hm x
  have b := m.1.bound R hY
  push_cast at b
  have := own R hY m.1 le_rfl hV h (by omega) (by omega)
  omega

/-- The same for paths that contain the whole run of `X`. -/
theorem same_b (R : Rules S n) {X Y Z : ℤ → S.E} {u b b' : Obj S} (hX : Cur S X) (hY : Ltr Y) (hu : u.ok) (hb : b.ok) (o : Off X b)
    (hb' : b'.ok) (o' : Off X b') (a1 : Adm u b) (a2 : Adm u b') {i w σ D y : ℤ} (hk : KK Y Z w σ D)
    (hrun : On (T u b) X i (i + 7 * per X)) (hiy : i + 7 * per X ≤ y) (hon : On (T u b) Y w y) (hie : i ≤ w)
    (hy : w + D ≤ y) (hag : ∀ q < y, T u b' q = T u b q) {v : ℤ} (hv : Rd X b v) : Rd X b' v := by
  have key : ∀ b : Obj S, b.ok → Off X b → Adm u b → On (T u b) X i (i + 7 * per X) → ∀ q ≥ i, pth X b q = T u b q := by
    intro b hb o a hrun q hq
    have := (T_ex R (u := .nd (rvl X)) (v := .nd X) (u' := u) (v' := b) hX.1.rvl hX.1 hu hb (adm_rev R hX.1) a o.2 hX.1
      (x := i) (c := 0) (m := 7 * per X) le_rfl (fun q _ _ => T_line R hX.1 q)
      (fun q h1 h2 => by simp only [add_zero]; exact hrun q h1 (by push_cast at h2; exact h2))).2 q hq
    rw [add_zero] at this; exact this
  have head : ∀ b : Obj S, b.ok → Off X b → Adm u b → On (T u b) X i (i + 7 * per X) → ∀ q < i, pth X b q = some (X q) := by
    intro b hb o a hrun q hq
    have := (T_ex R (u := .nd (rvl X)) (v := .nd X) (u' := u) (v' := b) hX.1.rvl hX.1 hu hb (adm_rev R hX.1) a o.2 hX.1
      (x := i) (c := 0) (m := 7 * per X) le_rfl (fun q _ _ => T_line R hX.1 q)
      (fun q h1 h2 => by simp only [add_zero]; exact hrun q h1 (by push_cast at h2; exact h2))).1 q (by push_cast; omega)
    unfold pth; rw [this, T_line R hX.1]
  have hrun' : On (T u b') X i (i + 7 * per X) := fun q h1 h2 => by rw [hag q (by omega)]; exact hrun q h1 h2
  refine window R hX hY hb o hb' o' hk (y := y) (fun q h1 h2 => ?_) hy (fun q hq => ?_) hv
  · rw [key b hb o a1 hrun q (by omega)]; exact hon q h1 h2
  · by_cases c : i ≤ q
    · rw [key b hb o a1 hrun q c, key b' hb' o' a2 hrun' q c]; exact hag q hq
    · rw [head b hb o a1 hrun q (by omega), head b' hb' o' a2 hrun' q (by omega)]

/-- A run of 61 laps after `X` has been left fixes the reading. -/
theorem same_long (R : Rules S n) {X V : ℤ → S.E} {u b : Obj S} (hX : Cur S X) (hu : u.ok) (hb : b.ck) (o : Off X b) (a1 : Adm u b)
    (hV : Cur S V) {i x : ℤ} (hrun : On (T u b) X i (i + 7 * per X)) (hon : On (T u b) V x (x + 61 * per V)) (hix : i ≤ x)
    (he : Lv X b < x) : vv X b = vv X (.nd V) := by
  have pV := hV.1.pos
  have key : ∀ q ≥ i, pth X b q = T u b q := by
    intro q hq
    have := (T_ex R (u := .nd (rvl X)) (v := .nd X) (u' := u) (v' := b) hX.1.rvl hX.1 hu hb.ok (adm_rev R hX.1) a1 o.2 hX.1
      (x := i) (c := 0) (m := 7 * per X) le_rfl (fun q _ _ => T_line R hX.1 q)
      (fun q h1 h2 => by simp only [add_zero]; exact hrun q h1 (by push_cast at h2; exact h2))).2 q hq
    rw [add_zero] at this; exact this
  have on : On (pth X b) V x (x + 61 * per V) := fun q h1 h2 => by rw [key q (by omega)]; exact hon q h1 h2
  have nS : ¬ SL X V := not_SL R hX hb.ok o hV he (on.mono le_rfl (by omega))
  have hL := Lv_spec R hX.1 hb.ok o
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, ∀ q ≥ x + 8 * per V, pth (rvl X) b (q + σ) = pth X b q := by
    rcases T_cut R (u := .nd (rvl X)) (v := b) (w := .nd X) hX.1.rvl hb.ok hX.1 o.2 (adm_rev R hX.1) o.1 hV.1 (x := x)
      (m := 15 * per V) le_rfl (d := x + 1) (l := x + 8 * per V) (by push_cast; omega) (fun q h1 h2 => by
        push_cast at h2; exact on q h1 (by omega)) with h | ⟨σ, h⟩
    · exact absurd (by have := h (Lv X b) (by omega); rw [T_line R hX.1] at this; exact this.symm) hL.2
    · exact ⟨σ, fun q hq => by unfold pth; rw [rvl_rvl]; exact h q hq⟩
  have C := cw_spec R hX.1 hb.ok o
  obtain ⟨_, c2⟩ := C.key R hX.1 hb.ok o hV.1 (x := x + 8 * per V) (c := σ) (on.mono (by omega) (by omega)) (fun q h1 h2 => by
    simp only; rw [hσ q h1]; exact on q (by omega) (by omega))
  have kV : (Obj.nd V).ck := hV
  have hv := rd_shf R hX hV nS (cw X b) (vv_rd R hX kV (off_nd nS))
  refine vv_eq R (long' R hX hb.ok o (hV.shf (cw X b)) (fun h => nS (h.trans (SL.shf V _).symm)) (x := x + 8 * per V - cw X b) (fun q h1 h2 => ?_) hv)
  rw [per_shf] at h2
  rw [Pi_nn (by omega), on _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring

theorem rs_a (R : Rules S n) {X Y : ℤ → S.E} {b b' : Obj S} (hX : Cur S X) (hY : Ltr Y) (hb : b.ck) (o : Off X b)
    (hb' : b'.ok) (o' : Off X b') {w y : ℤ} (hon : On (pth X b) Y w y) (hag : ∀ q < y, pth X b' q = pth X b q)
    (h3 : 8 * w + 55 * per Y ≤ 8 * y) : vv X b' = vv X b :=
  vv_eq R (window' R hX hY hb.ok o hb' o' hon h3 hag (vv_rd R hX hb o))

theorem Off.shf {X : ℤ → S.E} {z : Obj S} (h : Off X z) (k : ℤ) : Off (shf X k) z :=
  ⟨(adm_shf h.1.symm k).symm, by rw [rvl_shf]; exact (adm_shf h.2.symm _).symm⟩

theorem sm_one (z : Obj S) : sm (1 : G) z = z := by
  cases z with
  | pt a => exact congrArg _ (one_mul a)
  | nd f => exact congrArg _ (one_smul G f)

theorem mv_one' (k : ℤ) (g : ℤ → S.E) : mv (1 : G) k g = shf g k := one_smul G _

theorem vv_shf (R : Rules S n) {g : ℤ → S.E} {z : Obj S} (hg : Cur S g) (hz : z.ck) (o : Off g z) (k : ℤ) : vv (shf g k) z = vv g z - 4 * k := by
  have := vv_mv R hg hz o 1 k
  rwa [mv_one', sm_one] at this

theorem Lv_shf (R : Rules S n) {g : ℤ → S.E} {z : Obj S} (hg : Cur S g) (hz : z.ok) (o : Off g z) (k : ℤ) : Lv (shf g k) z = Lv g z - k := by
  have := Lv_mv R hg hz o 1 k
  rwa [mv_one', sm_one] at this

/-- Equal readings on any parametrization give equal readings. -/
theorem pp_same (R : Rules S n) (hn : 239 < n) {X : Ln S} {z z' : OO S} (hz : z ≠ .inr X) (hz' : z' ≠ .inr X) {f : ℤ → S.E} (hf : SL (rp X) f)
    (h1 : vv f (toO z') = vv f (toO z)) : (rot R hn).p (.inr X) z' = (rot R hn).p (.inr X) z := by
  have hX := rp_cur X
  have e := h1
  have : vv (rp X) (toO z') = vv (rp X) (toO z) := by
    obtain ⟨k, rfl | rfl⟩ := hf
    · rw [vv_shf R hX (toO_ck z) (off_ne hz), vv_shf R hX (toO_ck z') (off_ne hz')] at e; omega
    · rw [vv_shf R hX.rvl (toO_ck z) (off_ne hz).rvl, vv_shf R hX.rvl (toO_ck z') (off_ne hz').rvl, vv_rvl R hX (toO_ck z) (off_ne hz), vv_rvl R hX (toO_ck z') (off_ne hz')] at e; omega
  show rd _ _ = rd _ _
  rw [this]

theorem seg_blk {Y : ℤ → S.E} (hY : Lin S Y) (c : ℤ) {m : ℕ} (hm : 7 * per Y ≤ m) : Blk S (seg Y c m) := ⟨Y, c, m, hY, rfl, hm⟩

theorem en_tt (u : OO S) : en u true = toO u := by cases u <;> rfl

/-- The reading on a line at the start of a long piece of a later line. -/
theorem rs1 (R : Rules S n) (hn : 239 < n) {X : Ln S} {v v' : OO S} (hv : (.inr X : OO S) ≠ v) (hv' : (.inr X : OO S) ≠ v')
    {Y : ℤ → S.E} (hY : Ltr Y) {c : ℤ} {m : ℕ} (hm : 7 * per Y ≤ m) (h : Gd (.inr X) v (seg Y c m)) (h' : Gd (.inr X) v' (seg Y c m)) :
    (rot R hn).p (.inr X) v' = (rot R hn).p (.inr X) v := by
  have hX := rp_cur X
  obtain ⟨x, hx⟩ := h.1 false true
  obtain ⟨x', hx'⟩ := h'.1 false true
  simp only [TT, en_tt] at hx hx'
  have hx : Pl (pth (rp X) (toO v)) (seg Y c m) x := hx
  have hx' : Pl (pth (rp X) (toO v')) (seg Y c m) x' := hx'
  have o := off_ne (Ne.symm hv)
  have o' := off_ne (Ne.symm hv')
  have s := blk_start R (u := .nd (rvl (rp X))) hX.1.rvl (toO_ok v) (toO_ok v') o.2 o'.2 (seg_blk hY.1 c hm) hx hx'
  rw [length_seg] at s
  have on1 := blk_on hx
  have k := rs_a R hX (hY.shf (c - x)) (toO_ck v) o (toO_ok v') o' (w := x) (y := x + m) on1 s.2 (by rw [per_shf]; omega)
  exact pp_same R hn (Ne.symm hv) (Ne.symm hv') (SL.refl _) k

/-- Half a turn on `X` between `u` and `v'`. The run of `X` ends at least two laps before the end of the piece `W`. -/
def Early (u v' : OO S) (X : Ln S) (W : List S.E) (s : ℤ) : Prop :=
  ∃ (f : ℤ → S.E) (c w : ℤ), Cur S f ∧ (f = rp X ∨ f = rvl (rp X)) ∧ 96 * (per f : ℤ) ≤ Lv f (toO v') - Rv f (toO u) ∧
    (∀ q, Rv f (toO u) ≤ q + c → q + c < Lv f (toO v') → T (toO u) (toO v') q = some (f (q + c))) ∧
    Pl (T (toO u) (toO v')) W w ∧ Lv f (toO v') - c + 2 * s ≤ w + W.length

theorem SL_of {X : Ln S} {f : ℤ → S.E} (h : f = rp X ∨ f = rvl (rp X)) : SL (rp X) f := by
  rcases h with rfl | rfl
  · exact SL.refl _
  · exact SL.rvl _

theorem off_of {X : Ln S} {f : ℤ → S.E} {z : OO S} (h : f = rp X ∨ f = rvl (rp X)) (hz : z ≠ .inr X) : Off f (toO z) := by
  rcases h with rfl | rfl
  · exact off_ne hz
  · exact (off_ne hz).rvl

/-- If the run ends early, the reading at the end is the same for all targets behind `W`. -/
theorem early_same (R : Rules S n) (hn : 239 < n) {u v v' : OO S} (huv : u ≠ v) (huv' : u ≠ v') {X : Ln S} (hu : u ≠ .inr X) (hv' : v' ≠ .inr X)
    {Y : ℤ → S.E} (hY : Ltr Y) {c₀ : ℤ} {m : ℕ} (hm : 7 * per Y ≤ m) (h : Gd u v (seg Y c₀ m))
    (he : Early u v' X (seg Y c₀ m) (per Y)) : v ≠ .inr X ∧ (rot R hn).p (.inr X) v' = (rot R hn).p (.inr X) v := by
  obtain ⟨f, c, w, hf, hfX, h1, h2, h3, h4⟩ := he
  rw [length_seg] at h4
  have hB := seg_blk hY.1 c₀ hm
  obtain ⟨w', hw'⟩ := h.1 true true
  simp only [TT, en_tt] at hw'
  have a1 := adm_toO huv
  have a2 := adm_toO huv'
  have s := blk_start R (toO_ok u) (toO_ok v') (toO_ok v) a2 a1 hB h3 hw'
  rw [length_seg] at s
  have pf := hf.1.pos
  have pY := hY.1.pos
  have on1 := blk_on h3
  have run' : ∀ q, Rv f (toO u) ≤ q + c → q + c < Lv f (toO v') → T (toO u) (toO v) q = some (f (q + c)) := fun q a b => by
    rw [s.2 q (by omega)]; exact h2 q a b
  have hv : v ≠ .inr X := by
    rintro rfl
    have hX := rp_cur X
    rcases hfX with rfl | rfl
    · -- the run would go on until the end
      obtain ⟨q₀, k, hk⟩ := T_tail R (toO_ok u) hX.1 (off_ne hu).1.symm
      have := (T_btw R (toO_ok u) (v := .nd (rp X)) hX.1 (off_ne hu).1.symm (hX.1.shf c) (x := Rv (rp X) (toO u) - c)
        (x' := max (q₀ + k - c) (w + m)) (c := c - k) (m := 7 * per (rp X)) (m' := 7 * per (rp X)) (by rw [per_shf]) (by rw [per_shf])
        (fun q h5 h6 => run' q (by omega) (by push_cast at h6; omega)) (fun q h5 h6 => by
          simp only [shf_apply]; rw [hk _ (by omega)]; congr 2; ring)).2
      have yX : ∀ q, max (Rv (rp X) (toO u) - c) w ≤ q → q < w + m → shf Y (c₀ - w) q = shf (rp X) c q := (fun q h5 h6 => by
        have e1 := on1 q (by omega) h6
        rw [← s.2 q h6] at e1
        have e2 := this q (by omega) (by push_cast; omega)
        exact Option.some.inj (e1.symm.trans e2))
      have sh := short3 R (hY.shf (c₀ - w)) (hX.shf c) yX
      have sh2 := (hY.shf (c₀ - w)).short R (hX.shf c) yX
      rw [per_shf] at sh
      rw [per_shf, per_shf] at sh2
      omega
    · exact tail_norev R hX.1 (toO_ok u) (off_ne hu).1.symm (x := Rv (rvl (rp X)) (toO u) - c) (c := c)
        (fun q h5 h6 => run' q (by omega) (by rw [per_rvl] at h1; omega))
  refine ⟨hv, ?_⟩
  have hf' := hf.shf c
  have o1 := (off_of hfX hv').shf c
  have o2 := (off_of hfX hv).shf c
  have kv' := toO_ck v'
  have kv := toO_ck v
  have lv : Lv (shf f c) (toO v') = Lv f (toO v') - c := Lv_shf R hf (toO_ok v') (off_of hfX hv') c
  have k : vv (shf f c) (toO v) = vv (shf f c) (toO v') := by
    by_cases c1 : Rv f (toO u) - c ≤ w
    · -- the run starts before the piece
      obtain ⟨Z, σ, D, hk, hD⟩ := kk_at R (hY.shf (c₀ - w)) w
      rw [per_shf] at hD
      have hrl : Rv f (toO u) - c + 7 * per f ≤ w + m := by
        by_contra hc
        have := short3 R (hY.shf (c₀ - w)) hf' (x := w) (y := w + m) (fun q h5 h6 => by
          have e1 := on1 q h5 h6
          rw [h2 q (by omega) (by omega)] at e1; exact (Option.some.inj e1).symm)
        rw [per_shf] at this; omega
      exact vv_eq R (same_b R hf' (hY.shf (c₀ - w)) (toO_ok u) (toO_ok v') o1 (toO_ok v) o2 a2 a1 (i := Rv f (toO u) - c) (y := w + m) hk
        (fun q h5 h6 => by rw [per_shf] at h6; exact h2 q (by omega) (by omega)) (by rw [per_shf]; exact hrl)
        on1 c1 (by omega) s.2 (vv_rd R hf' (toO_ck v') o1))
    · -- the run lies inside the piece; the next lap contains a run of a translate
      have yF : ∀ q, Rv f (toO u) - c ≤ q → q < Lv f (toO v') - c → shf Y (c₀ - w) q = shf f c q := fun q h5 h6 => by
        have e1 := on1 q (by omega) (by omega)
        rw [h2 q (by omega) (by omega)] at e1; exact (Option.some.inj e1).symm
      have hY' := hY.shf (c₀ - w)
      have sh := hY'.short R hf' yF
      rw [per_shf, per_shf] at sh
      have cV := cur_tr (Y := shf Y (c₀ - w)) hf' 1
      have pV : per (tr (shf Y (c₀ - w)) 1 (shf f c)) = per f := by rw [per_tr, per_shf]
      have yV : ∀ i, Rv f (toO u) - c + per Y ≤ i → i < Lv f (toO v') - c + per Y → shf Y (c₀ - w) i = tr (shf Y (c₀ - w)) 1 (shf f c) i := fun i h1 h2 => by
        have := (tr_iff (f := shf f c) hY'.1 1 (i - per Y)).mpr (yF _ (by omega) (by omega))
        rwa [one_mul, per_shf, sub_add_cancel] at this
      obtain ⟨x, hx⟩ : ∃ x, x = max (Lv f (toO v') - c + 1) (Rv f (toO u) - c + per Y) := ⟨_, rfl⟩
      have hon : On (T (toO u) (toO v')) (tr (shf Y (c₀ - w)) 1 (shf f c)) x (x + 61 * per (tr (shf Y (c₀ - w)) 1 (shf f c))) := fun i h5 h6 => by
        rw [pV] at h6; rw [on1 i (by omega) (by omega), yV i (by omega) (by omega)]
      have lv2 : Lv (shf f c) (toO v) < x := by
        by_contra hc
        have hL := Lv_spec R hf'.1 (toO_ok v) o2
        have key := T_ex R (u := .nd (rvl (shf f c))) (v := .nd (shf f c)) (u' := toO u) (v' := toO v) hf'.1.rvl hf'.1 (toO_ok u) (toO_ok v)
          (adm_rev R hf'.1) a1 o2.2 hf'.1 (x := Rv f (toO u) - c) (c := 0) (m := 7 * per f) (by rw [per_shf]) (fun q _ _ => T_line R hf'.1 q)
          (fun q h5 h6 => by push_cast at h6; simp only [add_zero]; exact run' q (by omega) (by omega))
        have e1 := key.2 (Lv f (toO v') - c) (by omega)
        have e2 := hL.1 (Lv f (toO v') - c) (by omega)
        unfold pth at e2
        rw [e2, add_zero, s.2 _ (by omega)] at e1
        -- so the run would go on
        have hL' := Lv_spec R hf'.1 (toO_ok v') o1
        have key' := T_ex R (u := .nd (rvl (shf f c))) (v := .nd (shf f c)) (u' := toO u) (v' := toO v') hf'.1.rvl hf'.1 (toO_ok u) (toO_ok v')
          (adm_rev R hf'.1) a2 o1.2 hf'.1 (x := Rv f (toO u) - c) (c := 0) (m := 7 * per f) (by rw [per_shf]) (fun q _ _ => T_line R hf'.1 q)
          (fun q h5 h6 => by push_cast at h6; simp only [add_zero]; exact h2 q (by omega) (by omega))
        have e3 := key'.2 (Lv f (toO v') - c) (by omega)
        rw [add_zero, ← e1] at e3
        have := hL'.2
        rw [lv] at this
        unfold pth at this; exact this e3
      have g1 := same_long R hf' (toO_ok u) kv' o1 a2 cV (i := Rv f (toO u) - c) (x := x)
        (fun q h5 h6 => by rw [per_shf] at h6; exact h2 q (by omega) (by omega)) hon (by omega) (by omega)
      have g2 := same_long R hf' (toO_ok u) kv o2 a1 cV (i := Rv f (toO u) - c) (x := x)
        (fun q h5 h6 => by rw [per_shf] at h6; exact run' q (by omega) (by omega)) (fun i h5 h6 => by
          have h7 := h6
          rw [pV] at h7; rw [s.2 i (by omega)]; exact hon i h5 h6) (by omega) lv2
      exact g2.trans g1.symm
  exact (pp_same R hn hv' hv ((SL_of hfX).trans (SL.shf f c)) k).symm

/-- A run ends early for one of the two directions. -/
theorem early_or (R : Rules S n) (hn : 239 < n) {u v : OO S} (huv : u ≠ v) {X : Ln S} (hu : u ≠ .inr X) (hv : v ≠ .inr X)
    (hd : 2 * n ≤ (rot R hn).d (.inr X) u v) {Y : ℤ → S.E} (hY : Ltr Y) {c₀ : ℤ} {m : ℕ} (hm : 7 * per Y ≤ m) (h : Gd u v (seg Y c₀ m)) :
    Early u v X (seg Y c₀ m) (per Y) ∨ Early v u X (rl (seg Y c₀ m)) (per Y) := by
  have a := adm_toO huv
  have pY := hY.1.pos
  obtain ⟨f, hf, hfX, r1, c, r2⟩ := runs_half R hn hu hv huv hd true true
  obtain ⟨f', hf', hfX', r1', c', r2'⟩ := runs_half R hn hv hu (Ne.symm huv) (by rwa [Rot.d_comm]) true true
  simp only [TT, en_tt] at r1 r2 r1' r2'
  obtain ⟨w, hw⟩ := h.1 true true
  simp only [TT, en_tt] at hw
  obtain ⟨σ, hσ⟩ := T_rev R (toO_ok u) (toO_ok v) a
  have hw' := hw.rl hσ
  rw [length_seg] at hw'
  by_cases c1 : Lv f (toO v) - c + 2 * per Y ≤ w + m
  · exact Or.inl ⟨f, c, w, hf, hfX, r1, r2, hw, by rw [length_seg]; exact c1⟩
  by_cases c2 : Lv f' (toO u) - c' + 2 * per Y ≤ σ - w - m + 1 + m
  · exact Or.inr ⟨f', c', _, hf', hfX', r1', r2', hw', by rw [rl_len, length_seg]; exact c2⟩
  exfalso
  have pf := hf.1.pos
  have pf' := hf'.1.pos
  -- the second run, seen from u
  have back : ∀ q, T (toO u) (toO v) q = (T (toO v) (toO u) (σ - q)).map S.inv := fun q => by
    rw [hσ, Option.map_map, show σ - (σ - q) = q by ring, show S.inv ∘ S.inv = id from funext S.inv_inv, Option.map_id, id]
  have run2 : ∀ q, Rv f' (toO v) ≤ σ - q + c' → σ - q + c' < Lv f' (toO u) → T (toO u) (toO v) q = some (shf (rvl f') (-σ - c' - 1) q) := by
    intro q h1 h2
    rw [back, r2' _ h1 h2, Option.map_some, shf_apply, rvl_apply]; congr 3; ring
  have hs : SL (shf f c) (shf (rvl f') (-σ - c' - 1)) :=
    (((SL_of hfX).trans (SL.shf f c)).symm.trans ((SL_of hfX').trans (SL.rvl f'))).trans (SL.shf _ _)
  have ps : per f' = per f := by
    have := per_SL ((SL_of hfX).symm.trans (SL_of hfX')); exact this
  have e := one_run R (toO_ok u) (toO_ok v) a (hf.1.shf c) ((off_of hfX hu).shf c) hs (x := Rv f (toO u) - c) (x' := σ - Lv f' (toO u) + c' + 1)
    (fun q h1 h2 => by rw [per_shf] at h2; exact r2 q (by omega) (by omega))
    (fun q h1 h2 => by rw [per_shf] at h2; exact run2 q (by omega) (by omega))
  have all := (T_btw R (toO_ok u) (toO_ok v) a (hf.1.shf c) (x := σ - Lv f' (toO u) + c' + 1) (x' := Lv f (toO v) - c - 7 * per f) (c := 0)
    (m := 7 * per f) (m' := 7 * per f) (by rw [per_shf]) (by rw [per_shf])
    (fun q h1 h2 => by push_cast at h2; rw [e]; exact run2 q (by omega) (by omega))
    (fun q h1 h2 => by push_cast at h2; simp only [add_zero]; exact r2 q (by omega) (by omega))).2
  have on1 := blk_on hw
  have sh := short3 R (hY.shf (c₀ - w)) (hf.shf c) (x := max w (σ - Lv f' (toO u) + c' + 1)) (y := min (w + m) (Lv f (toO v) - c)) (fun q h1 h2 => by
    have e1 := on1 q (by omega) (by omega)
    have e2 := all q (by omega) (by push_cast; omega)
    exact Option.some.inj (e1.symm.trans e2))
  rw [per_shf] at sh; omega

end EB
