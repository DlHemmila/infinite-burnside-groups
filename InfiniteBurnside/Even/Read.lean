import InfiniteBurnside.Even.Proj
import InfiniteBurnside.Even.Kernel
import Mathlib.Algebra.Group.Action.Sum

/-! The readings satisfy (S), (W), (F). This connects the paths with the theory of rotations. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-! ## Quarter laps

`rd` rounds to whole laps and keeps exact halves. Applied to twice the value it rounds to half laps and keeps exact quarters. So two values whose readings differ by `k` quarter laps
differ by more than `k - 2` quarter laps. -/
def rq (a : ℤ) (r : ℕ) : ℤ := rd (2 * a) r

theorem rq_add (a k : ℤ) {r : ℕ} (hr : 0 < r) : rq (a + 4 * (r * k)) r = rq a r + 4 * k := by
  unfold rq
  rw [show 2 * (a + 4 * (r * k)) = 2 * a + 4 * (r * (2 * k)) by ring, rd_add _ _ hr]; ring

theorem rq_neg (a : ℤ) {r : ℕ} (hr : 0 < r) : rq (-a) r = - rq a r := by
  unfold rq; rw [show 2 * -a = -(2 * a) by ring, rd_neg _ hr]

theorem rn_lt (a : ℤ) {r : ℕ} (hr : 0 < r) : (2 * (r * rd a r) - a).natAbs < 2 * r := by
  obtain ⟨q, m, e1, e2, e3, e4⟩ := rd_spec a hr
  rcases e4 with h | h
  · rw [h.2, mul_sub, show (r : ℤ) * (2 * q) = 2 * (r * q) by ring]; omega
  · rw [h.2, show (r : ℤ) * (2 * q) = 2 * (r * q) by ring]; omega

theorem rq_far {a b k : ℤ} {r : ℕ} (hr : 0 < r) (h : k ≤ rq a r - rq b r) : (k - 2) * r < a - b := by
  have h1 := rn_lt (2 * a) hr
  have h2 := rn_lt (2 * b) hr
  have h3 : (r : ℤ) * k ≤ r * rd (2 * a) r - r * rd (2 * b) r := by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left h (by omega)
  have h4 : (k - 2) * (r : ℤ) = r * k - 2 * r := by ring
  omega

/-- Points and current lines. -/
abbrev OO (S : PathSys G) : Type := G ⊕ Ln S

noncomputable def toO : OO S → Obj S
  | .inl a => .pt a
  | .inr X => .nd (rp X)

theorem toO_ok (z : OO S) : (toO z).ok := by cases z; · trivial
                                             · exact (rp_cur _).1

theorem toO_ck (z : OO S) : (toO z).ck := by cases z; · trivial
                                             · exact rp_cur _

theorem off_ne {X : Ln S} {z : OO S} (h : z ≠ .inr X) : Off (rp X) (toO z) := by
  cases z with
  | inl a => exact ⟨trivial, trivial⟩
  | inr U => exact off_nd (rp_ne (fun h' => h (by rw [h'])))

/-- The reading of `z` on `X` in quarter laps. -/
noncomputable def pp (o : Ln S → ℤ) (X z : OO S) : ℤ :=
  match X with
  | .inl _ => 0
  | .inr X => rq (vv (rp X) (toO z) - o X) (per (rp X))

theorem toO_inl (a : G) : toO (S := S) (.inl a) = .pt a := rfl
theorem toO_inr (X : Ln S) : toO (.inr X) = .nd (rp X) := rfl
theorem pp_inr (o : Ln S → ℤ) (X : Ln S) (z : OO S) : pp o (.inr X) z = rq (vv (rp X) (toO z) - o X) (per (rp X)) := rfl

theorem mkL_of {U : Ln S} {f : ℤ → S.E} (hf : Cur S f) (h : SL (rp U) f) : mkL f hf = U :=
  ((mkL_eq hf (rp_cur U)).mpr h.symm).trans (mkL_rp U)

theorem vv_toO (R : Rules S n) {f : ℤ → S.E} (hf : Cur S f) (g : G) (z : OO S) (h : ∀ U, z = .inr U → ¬ SL f (g • rp U)) :
    vv f (toO (g • z)) = vv f (sm g (toO z)) := by
  cases z with
  | inl a => rfl
  | inr U => exact vv_SL R hf ((rp_cur U).smul g) (rp_cur _) (h U rfl) (rp_smul g U)

theorem far_run (R : Rules S n) {f : ℤ → S.E} {x z : Obj S} (hf : Cur S f) (hx : x.ck) (hz : z.ck) (ox : Off f x) (oz : Off f z)
    {M : ℤ} (h : M * per f < vv f z - vv f x) : (M - 92) * per f < 4 * (Lv f z - Rv f x) + 4 := by
  have h1 := vv_near R hf hz oz
  have h2 := vv_near R hf hx ox
  rw [sub_mul]; omega

/-- A line that is long on the paths from both ends of `X` lies on the common end. -/
theorem far_pi (R : Rules S n) {f X : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hX : Cur S X) (hne : ¬ SL X f) (hz : z.ck) (oz : Off f z)
    (o : Off X z) {N : ℤ} (hN : 7 ≤ N) (h1 : N * per f ≤ Lv f z - Rv f (.nd (rvl X))) (h2 : N * per f ≤ Lv f z - Rv f (.nd X)) :
    ∃ c x, On (Pi X z) (shf f c) x (x + N * per f) := by
  have hp := hf.1.pos
  have h19 : 7 * (per f : ℤ) ≤ N * per f := Int.mul_le_mul_of_nonneg_right hN (by omega)
  have ne' : ¬ SL (rvl X) f := fun h => hne h.rvl_left
  have o2 : Off f (.nd X) := by have := off_x ne'; rwa [rvl_rvl] at this
  obtain ⟨c, k1, _⟩ := run_of R hf.1 (u := .nd (rvl X)) (v := z) hX.1.rvl hz.ok o.2 (off_x hne) oz (by omega)
  obtain ⟨c', k2, _⟩ := run_of R hf.1 (u := .nd X) (v := z) hX.1 hz.ok o.1 o2 oz (by omega)
  set m := max (Rv f (.nd (rvl X))) (Rv f (.nd X)) with hm
  have C := cw_spec R hX.1 hz.ok o
  obtain ⟨e1, e2⟩ := C.key R hX.1 hz.ok o (hf.1.shf c) (x := m - c) (c := c - c') (fun q h3 h4 => by
    rw [per_shf] at h4; exact k1 q (by omega) (by omega)) (fun q h3 h4 => by
    rw [per_shf] at h4
    simp only; unfold pth; rw [rvl_rvl, k2 _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring)
  refine ⟨c + cw X z, m - c - cw X z, fun q h3 h4 => ?_⟩
  rw [Pi_nn (by omega)]; unfold pth
  rw [k1 _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring

theorem far_W (R : Rules S n) {f X : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hX : Cur S X) (hne : ¬ SL X f) (hz : z.ck) (oz : Off f z)
    (o : Off X z) (h : 120 * per f < vv f z - vv f (.nd X)) : bt X z = bt X (.nd f) := by
  have hp := hf.1.pos
  have n1 : ¬ SL f X := fun h => hne h.symm
  have k1 : (Obj.nd X).ck := hX
  have k2 : (Obj.nd (rvl X)).ck := hX.rvl
  have a1 := far_run R (x := .nd X) hf k1 hz (off_nd n1) oz h
  have a2 := far_run R (x := .nd (rvl X)) hf k2 hz (off_x hne) oz (by rw [vv_SL R hf hX hX.rvl n1 (SL.rvl _)]; exact h)
  obtain ⟨c, x, h3⟩ := far_pi R hf hX hne hz oz o (N := 7) le_rfl (by omega) (by omega)
  have := front7 R hX hz.ok o (hf.shf c) (fun h => hne (h.trans (SL.shf f c).symm)) (a := x) (by rw [per_shf]; exact h3)
  rw [← this, bt_shf R hX hf hne]

theorem adm_toO {a b : OO S} (h : a ≠ b) : Adm (toO a) (toO b) := by
  cases a with
  | inl a => trivial
  | inr X => exact (off_ne (X := X) (z := b) (Ne.symm h)).1

theorem per_SL {f g : ℤ → S.E} (h : SL f g) : per g = per f := by
  obtain ⟨c, rfl | rfl⟩ := h
  · rw [per_shf]
  · rw [per_shf, per_rvl]

/-- If the readings of `a` and `b` on `f` are far apart, `f` or its reverse has a long run on the path from `a` to `b`. -/
theorem long_run (R : Rules S n) {o : Ln S → ℤ} {a b : OO S} {U : Ln S} (ha : a ≠ .inr U) (hb : b ≠ .inr U) (hab : a ≠ b)
    (h : 239 < (pp o (.inr U) a - pp o (.inr U) b).natAbs) :
    ∃ f, ∃ h : Cur S f, mkL f h = U ∧ ∃ x, On (T (toO a) (toO b)) f x (x + 36 * per f) := by
  have hU := rp_cur U
  have hp := hU.1.pos
  have key : ∀ f, Cur S f → 238 * (per f : ℤ) < vv f (toO b) - vv f (toO a) → Off f (toO a) → Off f (toO b) →
      ∃ c x, On (T (toO a) (toO b)) (shf f c) x (x + 36 * per f) := by
    intro f hf h1 oa ob
    have hp := hf.1.pos
    have h2 := far_run R hf (toO_ck a) (toO_ck b) oa ob h1
    obtain ⟨c, h3, _⟩ := run_of R hf.1 (toO_ok a) (toO_ok b) (adm_toO hab) oa ob (by omega)
    exact ⟨c, Rv f (toO a) - c, fun q h4 h5 => h3 q (by omega) (by omega)⟩
  have oa := off_ne ha
  have ob := off_ne hb
  simp only [pp_inr] at h
  rcases (by omega : 240 ≤ rq (vv (rp U) (toO b) - o U) (per (rp U)) - rq (vv (rp U) (toO a) - o U) (per (rp U)) ∨
    240 ≤ rq (vv (rp U) (toO a) - o U) (per (rp U)) - rq (vv (rp U) (toO b) - o U) (per (rp U))) with h1 | h1
  · have h2 := rq_far hp h1
    obtain ⟨c, x, h3⟩ := key (rp U) hU (by omega) oa ob
    exact ⟨shf (rp U) c, hU.shf c, mkL_of _ (SL.shf _ c), x, by rw [per_shf]; exact h3⟩
  · have h2 := rq_far hp h1
    obtain ⟨c, x, h3⟩ := key (rvl (rp U)) hU.rvl (by rw [vv_rvl R hU (toO_ck b) ob, vv_rvl R hU (toO_ck a) oa, per_rvl]; omega) oa.rvl ob.rvl
    exact ⟨shf (rvl (rp U)) c, hU.rvl.shf c, mkL_of _ ((SL.rvl _).trans (SL.shf _ c)), x, by rw [per_shf]; exact h3⟩

theorem pp_ps (R : Rules S n) (o : Ln S → ℤ) {U X : Ln S} {z : OO S} (hne : U ≠ X) (hU : z ≠ .inr U) (hX : z ≠ .inr X)
    (h : 239 < (pp o (.inr U) (.inr X) - pp o (.inr U) z).natAbs) : pp o (.inr X) z = pp o (.inr X) (.inr U) := by
  have cU := rp_cur U
  have cX := rp_cur X
  have kX : (Obj.nd (rp X)).ck := cX
  have hp := cU.1.pos
  have n1 : ¬ SL (rp X) (rp U) := rp_ne (Ne.symm hne)
  have oU := off_ne hU
  have oX := off_ne hX
  have oUX := off_nd (rp_ne hne)
  have goal : vv (rp X) (toO z) = vv (rp X) (.nd (rp U)) := by
    simp only [pp_inr, toO_inr] at h
    rcases (by omega : 240 ≤ rq (vv (rp U) (toO z) - o U) (per (rp U)) - rq (vv (rp U) (.nd (rp X)) - o U) (per (rp U)) ∨
      240 ≤ rq (vv (rp U) (.nd (rp X)) - o U) (per (rp U)) - rq (vv (rp U) (toO z) - o U) (per (rp U))) with h1 | h1
    · have h2 := rq_far hp h1
      exact far_S R cU cX n1 (toO_ck z) oU oX (by omega)
    · have h2 := rq_far hp h1
      rw [far_S R cU.rvl cX (fun h => n1 h.rvl_right) (toO_ck z) oU.rvl oX
        (by rw [vv_rvl R cU (toO_ck z) oU, vv_rvl R cU kX oUX, per_rvl]; omega)]
      exact vv_SL R cX cU cU.rvl n1 (SL.rvl _)
  simp only [pp_inr, toO_inr]; rw [goal]

theorem pp_pw (R : Rules S n) (o : Ln S → ℤ) {U X : Ln S} {z : OO S} (hne : U ≠ X) (hU : z ≠ .inr U) (hX : z ≠ .inr X)
    (h : 121 < (pp o (.inr U) (.inr X) - pp o (.inr U) z).natAbs) : (pp o (.inr X) (.inr U) - pp o (.inr X) z).natAbs ≤ 77 := by
  have cU := rp_cur U
  have cX := rp_cur X
  have kX : (Obj.nd (rp X)).ck := cX
  have kU : (Obj.nd (rp U)).ck := cU
  have kU' : (Obj.nd (rvl (rp U))).ck := cU.rvl
  have hp := cU.1.pos
  have hp' := cX.1.pos
  have n1 : ¬ SL (rp X) (rp U) := rp_ne (Ne.symm hne)
  have n1' : ¬ SL (rp X) (rvl (rp U)) := fun h => n1 h.rvl_right
  have oU := off_ne hU
  have oX := off_ne hX
  have oUX := off_nd (rp_ne hne)
  have v1 := rd_near R cX (toO_ck z).ok oX (vv_rd R cX (toO_ck z) oX)
  have goal : (vv (rp X) (toO z) - vv (rp X) (.nd (rp U))).natAbs ≤ 76 * per (rp X) := by
    simp only [pp_inr, toO_inr] at h
    rcases (by omega : 122 ≤ rq (vv (rp U) (toO z) - o U) (per (rp U)) - rq (vv (rp U) (.nd (rp X)) - o U) (per (rp U)) ∨
      122 ≤ rq (vv (rp U) (.nd (rp X)) - o U) (per (rp U)) - rq (vv (rp U) (toO z) - o U) (per (rp U))) with h1 | h1
    · have h2 := rq_far hp h1
      have a1 := far_W R cU cX n1 (toO_ck z) oU oX (by omega)
      have v2 := rd_near R cX kU.ok (off_nd n1) (vv_rd R cX kU (off_nd n1))
      omega
    · have h2 := rq_far hp h1
      have a1 := far_W R cU.rvl cX n1' (toO_ck z) oU.rvl oX (by rw [vv_rvl R cU (toO_ck z) oU, vv_rvl R cU kX oUX, per_rvl]; omega)
      have v2 := rd_near R cX kU'.ok (off_nd n1') (vv_rd R cX kU' (off_nd n1'))
      rw [vv_SL R cX cU cU.rvl n1 (SL.rvl _)] at v2
      omega
  by_contra hc
  simp only [pp_inr, toO_inr] at hc
  rcases (by omega : 78 ≤ rq (vv (rp X) (toO z) - o X) (per (rp X)) - rq (vv (rp X) (.nd (rp U)) - o X) (per (rp X)) ∨
      78 ≤ rq (vv (rp X) (.nd (rp U)) - o X) (per (rp X)) - rq (vv (rp X) (toO z) - o X) (per (rp X))) with h1 | h1
  · have := rq_far hp' h1; omega
  · have := rq_far hp' h1; omega

theorem pp_pf (R : Rules S n) (o : Ln S → ℤ) (a b : OO S) :
    {U : OO S | (∃ X, U = .inr X) ∧ U ≠ a ∧ U ≠ b ∧ 239 < (pp o U a - pp o U b).natAbs}.Finite := by
  by_cases hab : a = b
  · subst hab
    refine Set.Finite.subset (Set.finite_empty) (fun U hU => ?_)
    have := hU.2.2.2; simp at this
  have hadm := adm_toO hab
  -- every such line has a run; its first place determines the line
  have h1 : ∀ U ∈ {U : OO S | (∃ X, U = .inr X) ∧ U ≠ a ∧ U ≠ b ∧ 239 < (pp o U a - pp o U b).natAbs},
      ∃ x : ℤ, ∃ f, ∃ h : Cur S f, U = .inr (mkL f h) ∧ On (T (toO a) (toO b)) f x (x + 36 * per f) := by
    rintro U ⟨⟨X, rfl⟩, h1, h2, h3⟩
    obtain ⟨f, hf, h4, x, h5⟩ := long_run R (Ne.symm h1) (Ne.symm h2) hab h3
    exact ⟨x, f, hf, by rw [h4], h5⟩
  -- the places are bounded below
  have low : ∃ L : ℤ, ∀ U ∈ {U : OO S | (∃ X, U = .inr X) ∧ U ≠ a ∧ U ≠ b ∧ 239 < (pp o U a - pp o U b).natAbs},
      ∀ x f, ∀ h : Cur S f, U = .inr (mkL f h) → On (T (toO a) (toO b)) f x (x + 36 * per f) → L ≤ x := by
    cases a with
    | inl a =>
      refine ⟨0, fun U hU x f hf hUf hx => ?_⟩
      by_contra hc
      have := hx x le_rfl (by have := hf.1.pos; omega)
      simp only [toO_inl] at this
      rw [T_pt_neg R a (toO_ok b) (by omega)] at this; cases this
    | inr X =>
      obtain ⟨L, hL⟩ := T_head R (rp_cur X).1 (toO_ok b) hadm
      refine ⟨L - 19 * per (rp X), fun U hU x f hf hUf hx => ?_⟩
      by_contra hc
      have pf := hf.1.pos
      refine cur_ne R (rp_cur X).rvl hf (c := 0) (x := x) (y := min L (x + 36 * per f)) (fun h => hU.2.1 ?_)
        (by rw [per_rvl]; omega) (fun q h3 h4 => ?_)
      · rw [hUf, mkL_of hf h.rvl_left]
      · have e1 := hL q (by omega)
        have e2 := hx q h3 (by omega)
        simp only [toO_inr] at e2
        rw [e1] at e2; rw [add_zero]; exact Option.some.inj e2
  -- and above
  have high : ∃ L : ℤ, ∀ U ∈ {U : OO S | (∃ X, U = .inr X) ∧ U ≠ a ∧ U ≠ b ∧ 239 < (pp o U a - pp o U b).natAbs},
      ∀ x f, ∀ h : Cur S f, U = .inr (mkL f h) → On (T (toO a) (toO b)) f x (x + 36 * per f) → x ≤ L := by
    cases b with
    | inl b =>
      obtain ⟨L, hL⟩ := T_none R (toO_ok a) b
      refine ⟨L, fun U hU x f hf hUf hx => ?_⟩
      by_contra hc
      have := hx x le_rfl (by have := hf.1.pos; omega)
      simp only [toO_inl] at this
      rw [hL x (by omega)] at this; cases this
    | inr X =>
      obtain ⟨L, c, hL⟩ := T_tail R (toO_ok a) (rp_cur X).1 hadm
      refine ⟨L, fun U hU x f hf hUf hx => ?_⟩
      by_contra hc
      have pf := hf.1.pos
      refine cur_ne R hf (rp_cur X) (c := c) (x := x) (y := x + 36 * per f) (fun h => hU.2.2.1 ?_)
        (Or.inl (by omega)) (fun q h3 h4 => ?_)
      · rw [hUf, mkL_of hf h.symm]
      · have e1 := hL q (by omega)
        have e2 := hx q h3 h4
        simp only [toO_inr] at e2
        rw [e1] at e2; exact (Option.some.inj e2).symm
  obtain ⟨L, hL⟩ := low
  obtain ⟨M, hM⟩ := high
  classical
  choose! x hx using h1
  refine Set.Finite.of_injOn (f := x) (t := Set.Icc L M) (fun U hU => ?_) (fun U hU V hV e => ?_) (Set.finite_Icc L M)
  · obtain ⟨f, hf, h2, h3⟩ := hx U hU
    exact ⟨hL U hU _ f hf h2 h3, hM U hU _ f hf h2 h3⟩
  · obtain ⟨f, hf, h2, h3⟩ := hx U hU
    obtain ⟨f', hf', h2', h3'⟩ := hx V hV
    have p := hf.1.pos
    have p' := hf'.1.pos
    have : f = f' := cur_eq R hf hf' (a := x U) (b := min (x U + 36 * per f) (x U + 36 * per f')) (fun q h4 h5 => by
      have e1 := h3 q h4 (by omega)
      rw [h3' q (by omega) (by omega)] at e1; exact (Option.some.inj e1).symm) (by omega)
    subst this
    rw [h2, h2']

theorem sh_conj (R : Rules S n) (g : G) {f f' : ℤ → S.E} (hf : Lin S f) (hf' : Lin S f') (h : SL (g • f) f') :
    g * sh f ^ n * g⁻¹ = sh f' ^ n ∨ g * sh f ^ n * g⁻¹ = (sh f' ^ n)⁻¹ := by
  have hp : per f' = per f := by have := per_SL h; rwa [per_smul] at this
  have h0 : ∀ q, (g * sh f * g⁻¹) • (g • f) q = (g • f) (q + per f) := fun q => by
    simp only [Pi.smul_apply, mul_smul, inv_smul_smul, hf.sh_spec]
  rw [← _root_.conj_pow]
  obtain ⟨c, h1 | h1⟩ := h
  · left
    have h2 : ∀ q, f' q = (g • f) (q + c) := fun q => by rw [h1]; rfl
    have := R.pow hf' (g * sh f * g⁻¹) 1 (fun q => by
      rw [h2, h2, h0, hp]; congr 1; ring)
    rw [this, one_mul, zpow_natCast]
  · right
    have h2 : ∀ q, f' q = S.inv ((g • f) (-1 - (q + c))) := fun q => by rw [h1]; rfl
    have := R.pow hf' (g * sh f * g⁻¹) (-1) (fun q => by
      rw [h2, h2, S.smul_inv, h0, hp]; congr 2; ring)
    rw [this, neg_one_mul, zpow_neg, zpow_natCast]

theorem mkL_shift {f : ℤ → S.E} (hf : Cur S f) (k : ℕ) : sh f ^ k • mkL f hf = mkL f hf := by
  rw [smul_mkL]
  refine ((mkL_eq _ _).mpr ⟨(k * per f : ℕ), Or.inl ?_⟩).symm
  funext q
  have := hf.1.sh_zpow k q
  rw [zpow_natCast] at this
  simp only [Pi.smul_apply, shf_apply]; rw [this]; push_cast; rfl

/-- The rotations of a path system. -/
noncomputable def rot (R : Rules S n) (hn : 239 < n) : Rot G (OO S) (2 * n) where
  L U := ∃ X, U = .inr X
  p := pp (origins S).choose
  ρ := fun X => match X with
    | .inl _ => 1
    | .inr X => sh (rp X) ^ n
  L_smul := by rintro g _ ⟨X, rfl⟩; exact ⟨g • X, rfl⟩
  eqv := by
    rintro g _ ⟨X, rfl⟩
    have hp := (rp_cur X).1.pos
    have key : ∀ z : OO S, z ≠ .inr X → vv (rp (g • X)) (toO (g • z)) = vv (rp (g • X)) (sm g (toO z)) := fun z hz =>
      vv_toO R (rp_cur _) g z (fun U hU h => hz (by
        have h1 : g • X = g • U := by
          rw [← mkL_rp (g • X), ← mkL_rp U, smul_mkL]; exact (mkL_eq _ _).mpr h
        rw [hU, smul_left_cancel g h1]))
    rcases (origins S).choose_spec g X with ⟨c, h1, k, h2⟩ | ⟨c, h1, k, h2⟩
    · refine ⟨1, -k, Or.inl rfl, fun z hz => ?_⟩
      show rq _ _ = _
      have e := key z hz
      simp only [pp]
      rw [e, h1, vv_mv R (rp_cur X) (toO_ck z) (off_ne hz), per_mv,
        show vv (rp X) (toO z) - 4 * c - (origins S).choose (g • X) = vv (rp X) (toO z) - (origins S).choose X + 4 * (per (rp X) * (-k)) by linarith,
        rq_add _ _ hp]; ring
    · refine ⟨-1, -k, Or.inr rfl, fun z hz => ?_⟩
      show rq _ _ = _
      have e := key z hz
      simp only [pp]
      rw [e, h1, vv_mv R (rp_cur X).rvl (toO_ck z) (off_ne hz).rvl, per_mv, per_rvl, vv_rvl R (rp_cur X) (toO_ck z) (off_ne hz),
        show -vv (rp X) (toO z) - 4 * c - (origins S).choose (g • X) = -(vv (rp X) (toO z) - (origins S).choose X) + 4 * (per (rp X) * (-k)) by linarith,
        rq_add _ _ hp, rq_neg _ hp]; ring
  ps := by
    rintro _ _ z ⟨U, rfl⟩ ⟨X, rfl⟩ h1 h2 h3 h4
    exact pp_ps R _ (fun h => h1 (by rw [h])) h2 h3 h4
  pw := by
    rintro _ _ z ⟨U, rfl⟩ ⟨X, rfl⟩ h1 h2 h3 h4
    exact pp_pw R _ (fun h => h1 (by rw [h])) h2 h3 h4
  pf a b := pp_pf R _ a b
  ρ_fix := by
    rintro _ ⟨X, rfl⟩
    have := mkL_shift (rp_cur X) n
    rw [mkL_rp] at this
    exact congrArg Sum.inr this
  ρ_sh := by
    rintro _ z ⟨X, rfl⟩ hz
    have hX := rp_cur X
    have hp := hX.1.pos
    have e0 : mv (sh (rp X) ^ n) (-(n * per (rp X))) (rp X) = rp X := by
      funext q
      have := hX.1.sh_zpow n (q + -(n * per (rp X)))
      rw [zpow_natCast] at this
      rw [mv_apply, this]; congr 1; ring
    have e1 := vv_toO R hX (sh (rp X) ^ n) z (fun U hU h => hz (by
      have h1 : sh (rp X) ^ n • U = X := by
        rw [← mkL_rp U, smul_mkL]
        exact ((mkL_eq _ _).mpr h.symm).trans (mkL_rp X)
      have h2 := mkL_shift hX n
      rw [mkL_rp] at h2
      rw [hU, smul_left_cancel _ (h1.trans h2.symm)]))
    have e2 := vv_mv R hX (toO_ck z) (off_ne hz) (sh (rp X) ^ n) (-(n * per (rp X)))
    rw [e0] at e2
    show rq _ _ = _
    simp only [pp]
    rw [e1, e2, show vv (rp X) (toO z) - 4 * -(n * per (rp X) : ℤ) - (origins S).choose X = vv (rp X) (toO z) - (origins S).choose X + 4 * (per (rp X) * (n : ℤ)) by ring,
      rq_add _ _ hp]
    push_cast; ring
  ρ_conj := by
    rintro g _ ⟨X, rfl⟩
    exact sh_conj R g (rp_cur X).1 (rp_cur (g • X)).1 (rp_smul g X)
  hN := by omega

end EB
