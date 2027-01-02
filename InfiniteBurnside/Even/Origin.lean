import InfiniteBurnside.Even.Trans

/-! Lines as sets, origins, and rounded readings. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-! Rounding to half-laps. A lap is `4 r`. The result is an even number, or the odd number that is hit exactly. -/
def rd (a : ℤ) (r : ℕ) : ℤ := if (4 * r : ℤ) ∣ a + 2 * r then 2 * ((a + 2 * r) / (4 * r)) - 1 else 2 * ((a + 2 * r) / (4 * r))

theorem rd_spec (a : ℤ) {r : ℕ} (hr : 0 < r) : ∃ q m : ℤ, a + 2 * r = 4 * (r * q) + m ∧ 0 ≤ m ∧ m < 4 * r ∧
    ((m = 0 ∧ rd a r = 2 * q - 1) ∨ (0 < m ∧ rd a r = 2 * q)) := by
  have h1 := Int.emod_nonneg (a + 2 * r) (show (4 * r : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (a + 2 * r) (show (0 : ℤ) < 4 * r by omega)
  have h3 := Int.emod_add_mul_ediv (a + 2 * r) (4 * r)
  refine ⟨(a + 2 * r) / (4 * r), (a + 2 * r) % (4 * r), by rw [← mul_assoc]; omega, h1, h2, ?_⟩
  unfold rd
  by_cases h : (4 * r : ℤ) ∣ a + 2 * r
  · left; exact ⟨Int.emod_eq_zero_of_dvd h, if_pos h⟩
  · right
    refine ⟨lt_of_le_of_ne h1 (fun h' => h (Int.dvd_of_emod_eq_zero h'.symm)), if_neg h⟩

theorem mul_cases (r : ℕ) (k : ℤ) (hr : 0 < r) : (k = 0 ∧ (r : ℤ) * k = 0) ∨ (1 ≤ k ∧ (r : ℤ) ≤ r * k) ∨ (k ≤ -1 ∧ (r : ℤ) * k ≤ -r) := by
  rcases lt_trichotomy k 0 with h | h | h
  · right; right; exact ⟨by omega, by nlinarith⟩
  · left; exact ⟨h, by rw [h]; ring⟩
  · right; left; exact ⟨by omega, by nlinarith⟩

theorem rd_uniq {a : ℤ} {r : ℕ} (hr : 0 < r) {q m : ℤ} (h1 : a + 2 * r = 4 * (r * q) + m) (h2 : 0 ≤ m) (h3 : m < 4 * r) :
    (m = 0 → rd a r = 2 * q - 1) ∧ (0 < m → rd a r = 2 * q) := by
  obtain ⟨q', m', e1, e2, e3, e4⟩ := rd_spec a hr
  have : (r : ℤ) * (q - q') = r * q - r * q' := by ring
  have hq : q = q' := by
    rcases mul_cases r (q - q') hr with h | h | h <;> omega
  subst hq
  constructor
  · intro h; rcases e4 with h' | h' <;> omega
  · intro h; rcases e4 with h' | h' <;> omega

theorem rd_add (a k : ℤ) {r : ℕ} (hr : 0 < r) : rd (a + 4 * (r * k)) r = rd a r + 2 * k := by
  obtain ⟨q, m, e1, e2, e3, e4⟩ := rd_spec a hr
  have := rd_uniq (a := a + 4 * (r * k)) hr (q := q + k) (m := m) (by rw [mul_add]; omega) e2 e3
  rcases e4 with h | h
  · rw [this.1 h.1, h.2]; ring
  · rw [this.2 h.1, h.2]; ring

theorem rd_neg (a : ℤ) {r : ℕ} (hr : 0 < r) : rd (-a) r = - rd a r := by
  obtain ⟨q, m, e1, e2, e3, e4⟩ := rd_spec a hr
  rcases e4 with h | h
  · have := rd_uniq (a := -a) hr (q := 1 - q) (m := 0) (by rw [mul_sub]; omega) le_rfl (by omega)
    rw [this.1 rfl, h.2]; ring
  · have := rd_uniq (a := -a) hr (q := -q) (m := 4 * r - m) (by rw [mul_neg]; omega) (by omega) (by omega)
    rw [this.2 (by omega), h.2]; ring

theorem rn_near (a : ℤ) {r : ℕ} (hr : 0 < r) : (2 * (r * rd a r) - a).natAbs ≤ 2 * r := by
  obtain ⟨q, m, e1, e2, e3, e4⟩ := rd_spec a hr
  rcases e4 with h | h
  · rw [h.2, mul_sub, show (r : ℤ) * (2 * q) = 2 * (r * q) by ring]; omega
  · rw [h.2, show (r : ℤ) * (2 * q) = 2 * (r * q) by ring]; omega

open Classical in
/-- The reading of `z` on `f`, in quarters of an edge. -/
noncomputable def vv (f : ℤ → S.E) (z : Obj S) : ℤ := if h : ∃ v, Rd f z v then h.choose else 0

theorem vv_eq (R : Rules S n) {f : ℤ → S.E} {z : Obj S} {v : ℤ} (h : Rd f z v) : vv f z = v := by
  have ex : ∃ v, Rd f z v := ⟨v, h⟩
  unfold vv; rw [dif_pos ex]; exact ex.choose_spec.uniq R h

theorem vv_rd (R : Rules S n) {f : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hz : z.ck) (o : Off f z) : Rd f z (vv f z) := by
  obtain ⟨v, h⟩ := rd_exists R hf hz o
  rw [vv_eq R h]; exact h

theorem vv_rvl (R : Rules S n) {f : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hz : z.ck) (o : Off f z) : vv (rvl f) z = - vv f z :=
  vv_eq R (rd_rvl R hf hz.ok o (vv_rd R hf hz o))

theorem vv_mv (R : Rules S n) {f : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hz : z.ck) (o : Off f z) (g : G) (c : ℤ) :
    vv (mv g c f) (sm g z) = vv f z - 4 * c :=
  vv_eq R (rd_sm R (hf.shf c) hz.ok (o.shX c) g (rd_shX R hf hz.ok o c (vv_rd R hf hz o)))

theorem SL.rvl_left {f g : ℤ → S.E} (h : SL (EB.rvl f) g) : SL f g := h.symm.rvl_right.symm

theorem vv_SL (R : Rules S n) {X U U' : ℤ → S.E} (hX : Cur S X) (hU : Cur S U) (_ : Cur S U') (hne : ¬ SL X U) (h : SL U U') :
    vv X (.nd U') = vv X (.nd U) := by
  have hk : (Obj.nd U).ck := hU
  exact vv_eq R (rd_SL R hX hU hne h (vv_rd R hX hk (off_nd hne)))

/-- The reading is close to the two places where `z` leaves the line. -/
theorem vv_near (R : Rules S n) {f : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hz : z.ck) (o : Off f z) :
    vv f z ≤ 4 * Lv f z + 46 * per f + 2 ∧ 4 * Rv f z - 46 * per f - 2 ≤ vv f z ∧
      4 * Lv f z - 66 * per f ≤ vv f z ∧ vv f z ≤ 4 * Rv f z + 66 * per f := by
  have h1 := rd_near R hf hz.ok o (vv_rd R hf hz o)
  have h2 := bt_bd R hf hz.ok o
  omega

/-! Lines as sets -/
instance lnSetoid (S : PathSys G) : Setoid {f : ℤ → S.E // Cur S f} where
  r f g := SL f.1 g.1
  iseqv := ⟨fun f => SL.refl f.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Current lines, up to the choice of the origin and the direction. -/
def Ln (S : PathSys G) : Type := Quotient (lnSetoid S)

theorem SL.smul {f f' : ℤ → S.E} (h : SL f f') (g : G) : SL (g • f) (g • f') := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, Or.inl rfl⟩
  · exact ⟨k, Or.inr (by rw [rvl_smul]; rfl)⟩

instance : MulAction G (Ln S) where
  smul g := Quotient.map (fun f => ⟨g • f.1, f.2.smul g⟩) (fun _ _ h => SL.smul h g)
  one_smul := by rintro ⟨f⟩; exact congrArg _ (Subtype.ext (one_smul G f.1))
  mul_smul g h := by rintro ⟨f⟩; exact congrArg _ (Subtype.ext (mul_smul g h f.1))

/-- A chosen parametrization. -/
noncomputable def rp (X : Ln S) : ℤ → S.E := (Quotient.out X).1
theorem rp_cur (X : Ln S) : Cur S (rp X) := (Quotient.out X).2

def mkL (f : ℤ → S.E) (h : Cur S f) : Ln S := Quotient.mk _ ⟨f, h⟩

theorem mkL_eq {f f' : ℤ → S.E} (h : Cur S f) (h' : Cur S f') : mkL f h = mkL f' h' ↔ SL f f' :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩
theorem mkL_rp (X : Ln S) : mkL (rp X) (rp_cur X) = X := Quotient.out_eq X
theorem rp_mkL {f : ℤ → S.E} (h : Cur S f) : SL (rp (mkL f h)) f := (mkL_eq _ h).mp (mkL_rp _)
theorem smul_mkL (g : G) {f : ℤ → S.E} (h : Cur S f) : g • mkL f h = mkL (g • f) (h.smul g) := rfl
theorem rp_smul (g : G) (X : Ln S) : SL (g • rp X) (rp (g • X)) := by
  have : mkL (g • rp X) ((rp_cur X).smul g) = mkL (rp (g • X)) (rp_cur _) := by
    rw [mkL_rp, ← smul_mkL g (rp_cur X), mkL_rp]
  exact (mkL_eq _ _).mp this
theorem rp_ne {X Y : Ln S} (h : X ≠ Y) : ¬ SL (rp X) (rp Y) := fun h' => h (by
  rw [← mkL_rp X, ← mkL_rp Y]; exact (mkL_eq _ _).mpr h')

/-! Origins -/
/-- `f'` with origin `o'` is the image under `g` of `f` with origin `o`, up to full laps. -/
def Cmp (g : G) (f : ℤ → S.E) (o : ℤ) (f' : ℤ → S.E) (o' : ℤ) : Prop :=
  (∃ c : ℤ, f' = mv g c f ∧ (4 * per f : ℤ) ∣ o' - o + 4 * c) ∨ (∃ c : ℤ, f' = mv g c (rvl f) ∧ (4 * per f : ℤ) ∣ o' + o + 4 * c)

theorem mv_mv (g h : G) (c d : ℤ) (f : ℤ → S.E) : mv g c (mv h d f) = mv (g * h) (c + d) f := by
  funext q; simp only [mv_apply, mul_smul]; congr 3; ring
theorem mv_one (f : ℤ → S.E) : mv (1 : G) 0 f = f := by funext q; simp only [mv_apply, one_smul, add_zero]

theorem Cmp.trans {g h : G} {f f' f'' : ℤ → S.E} {o o' o'' : ℤ} (h1 : Cmp g f o f' o') (h2 : Cmp h f' o' f'' o'') :
    Cmp (h * g) f o f'' o'' := by
  have hp : per f' = per f := by
    rcases h1 with ⟨c, e, _⟩ | ⟨c, e, _⟩ <;> rw [e, per_mv]; rw [per_rvl]
  rcases h1 with ⟨c, rfl, d1⟩ | ⟨c, rfl, d1⟩ <;> rcases h2 with ⟨c', rfl, d2⟩ | ⟨c', rfl, d2⟩ <;> rw [hp] at d2
  · exact Or.inl ⟨c' + c, mv_mv .., by have := dvd_add d1 d2; convert this using 1; ring⟩
  · refine Or.inr ⟨c' - c, by rw [rvl_mv, mv_mv]; rfl, by have := dvd_sub d2 d1; convert this using 1; ring⟩
  · exact Or.inr ⟨c' + c, mv_mv .., by have := dvd_add d1 d2; convert this using 1; ring⟩
  · refine Or.inl ⟨c' - c, by rw [rvl_mv, mv_mv, rvl_rvl]; rfl, by have := dvd_sub d2 d1; convert this using 1; ring⟩

theorem Cmp.inv {g : G} {f f' : ℤ → S.E} {o o' : ℤ} (h : Cmp g f o f' o') : Cmp g⁻¹ f' o' f o := by
  rcases h with ⟨c, rfl, d⟩ | ⟨c, rfl, d⟩
  · exact Or.inl ⟨-c, (mv_inv g c f).symm, by rw [per_mv]; have := (dvd_neg).mpr d; convert this using 1; ring⟩
  · refine Or.inr ⟨c, by rw [rvl_mv, mv_mv, rvl_rvl, inv_mul_cancel, add_neg_cancel, mv_one], by rw [per_mv, per_rvl]; convert d using 1; ring⟩

theorem shift_dvd {f : ℤ → S.E} (hf : Lin S f) {g : G} {c : ℤ} (h : ∀ q, g • f q = f (q + c)) : (per f : ℤ) ∣ c := by
  have hp := hf.pos
  have h1 := Int.emod_nonneg c (show (per f : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos c (show (0 : ℤ) < per f by omega)
  have h3 := Int.emod_add_mul_ediv c (per f)
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra hne
  have := per_le (f := f) (s := (c % per f).toNat) (g := sh f ^ (-(c / per f)) * g) (by omega) (fun i => by
    rw [mul_smul, h, hf.sh_zpow]; congr 1
    rw [Int.toNat_of_nonneg h1]
    have : -(c / (per f : ℤ)) * (per f : ℤ) = -((per f : ℤ) * (c / per f)) := by ring
    rw [this]; omega)
  omega

/-- A line that is mapped to itself has an origin that is respected. -/
theorem self_origin {f : ℤ → S.E} (hf : Lin S f) : ∃ o : ℤ, ∀ g : G, SL (g • f) f → Cmp g f o f o := by
  classical
  by_cases h : ∃ (g : G) (c : ℤ), f = mv g c (rvl f)
  · obtain ⟨g₁, c₁, h1⟩ := h
    refine ⟨-2 * c₁, fun g hg => ?_⟩
    obtain ⟨c, h2 | h2⟩ := hg
    · have h2 : f = mv g c f := h2
      refine Or.inl ⟨c, h2, ?_⟩
      have : (per f : ℤ) ∣ -c := shift_dvd hf (g := g) (fun q => by
        have := congrFun h2 (q + -c); rw [mv_apply] at this; rw [this]; congr 2; ring)
      obtain ⟨k, hk⟩ := this
      exact ⟨-k, by rw [show c = -(per f * k) by omega]; ring⟩
    · have h2 : f = mv g c (rvl f) := by rw [rvl_smul] at h2; exact h2
      refine Or.inr ⟨c, h2, ?_⟩
      have h3 : f = mv (g * g₁) (c - c₁) f := by
        calc f = mv g c (rvl f) := h2
          _ = mv g c (rvl (mv g₁ c₁ (rvl f))) := by rw [← h1]
          _ = _ := by rw [rvl_mv, rvl_rvl, mv_mv]; rfl
      have : (per f : ℤ) ∣ -(c - c₁) := shift_dvd hf (g := g * g₁) (fun q => by
        have := congrFun h3 (q + -(c - c₁)); rw [mv_apply] at this; rw [this]; congr 2; ring)
      obtain ⟨k, hk⟩ := this
      exact ⟨-k, by rw [show c = c₁ - per f * k by omega]; ring⟩
  · refine ⟨0, fun g hg => ?_⟩
    obtain ⟨c, h2 | h2⟩ := hg
    · have h2 : f = mv g c f := h2
      refine Or.inl ⟨c, h2, ?_⟩
      have : (per f : ℤ) ∣ -c := shift_dvd hf (g := g) (fun q => by
        have := congrFun h2 (q + -c); rw [mv_apply] at this; rw [this]; congr 2; ring)
      obtain ⟨k, hk⟩ := this
      exact ⟨-k, by rw [show c = -(per f * k) by omega]; ring⟩
    · exact absurd ⟨g, c, by rw [rvl_smul] at h2; exact h2⟩ h

theorem Cmp.exists (g : G) {f f' : ℤ → S.E} (o : ℤ) (h : SL ((g • f : ℤ → S.E)) f') : ∃ o' : ℤ, Cmp (S := S) g f o f' o' := by
  obtain ⟨c, h | h⟩ := h
  · exact ⟨o - 4 * c, Or.inl ⟨c, h, by ring_nf; exact dvd_zero _⟩⟩
  · exact ⟨-o - 4 * c, Or.inr ⟨c, by rw [h, rvl_smul]; rfl, by ring_nf; exact dvd_zero _⟩⟩

/-- Origins on all lines that are respected by the group. -/
theorem origins (S : PathSys G) : ∃ o : Ln S → ℤ, ∀ (g : G) (X : Ln S), Cmp g (rp X) (o X) (rp (g • X)) (o (g • X)) := by
  classical
  let B : Ln S → Ln S := fun X => Quotient.out (Quotient.mk (MulAction.orbitRel G (Ln S)) X)
  have hB : ∀ X : Ln S, ∃ g : G, g • B X = X := fun X => by
    have : (MulAction.orbitRel G (Ln S)) X (B X) := Quotient.exact (Quotient.out_eq _).symm
    exact this
  have hB2 : ∀ (g : G) (X : Ln S), B (g • X) = B X := fun g X => by
    simp only [B]; congr 1
    exact Quotient.sound (⟨g, rfl⟩ : (MulAction.orbitRel G (Ln S)) (g • X) X)
  choose γ hγ using hB
  have h0 : ∀ X : Ln S, ∃ o : ℤ, ∀ g : G, SL (g • rp X) (rp X) → Cmp g (rp X) o (rp X) o := fun X => self_origin (rp_cur X).1
  choose o₀ ho₀ using h0
  have h1 : ∀ X : Ln S, ∃ o' : ℤ, Cmp (γ X) (rp (B X)) (o₀ (B X)) (rp X) o' := fun X => by
    refine Cmp.exists _ _ ?_
    have := rp_smul (γ X) (B X); rwa [hγ] at this
  choose o ho using h1
  refine ⟨o, fun g X => ?_⟩
  have a1 := (ho X).inv
  have a2 := ho (g • X)
  rw [hB2] at a2
  have e : ((γ (g • X))⁻¹ * (g * γ X)) • B X = B X := by
    have h2 := hγ (g • X)
    rw [hB2] at h2
    rw [mul_smul, mul_smul, hγ, inv_smul_eq_iff, h2]
  have a3 := ho₀ (B X) ((γ (g • X))⁻¹ * (g * γ X)) (by
    have := rp_smul ((γ (g • X))⁻¹ * (g * γ X)) (B X)
    rwa [e] at this)
  have := (a1.trans a3).trans a2
  convert this using 1; group

end EB
