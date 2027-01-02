import InfiniteBurnside.Even.Coord

/-! Objects are points and ends of lines. `T u v` is the path from `u` to `v`. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

inductive Obj (S : PathSys G) | pt (a : G) | nd (f : ℤ → S.E)

/-- Points that approximate an object. -/
noncomputable def ap : Obj S → ℕ → G
  | .pt a, _ => a
  | .nd f, k => sh f ^ k

def Obj.ok : Obj S → Prop
  | .pt _ => True
  | .nd f => Lin S f

/-- `u` and `v` are not the same end. -/
def Adm : Obj S → Obj S → Prop
  | .nd f, .nd g => ¬ ∃ c : ℤ, ∀ q, f q = g (q + c)
  | _, _ => True

open Classical in
noncomputable def offc (f : ℤ → S.E) : ℤ × ℤ :=
  if h : ∃ e p i, IsOut (rvl f) 1 e p i then ((h.choose_spec.choose : ℤ) - h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose) else 0

/-- Offsets, such that the paths that start at an end are aligned with the line. -/
noncomputable def off : Obj S → ℕ → ℤ
  | .pt _, _ => 0
  | .nd f, k => (offc f).1 + k * per f

theorem offc_spec (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) :
    ∃ (e : ℕ → S.E) (p : ℕ), IsOut (rvl f) 1 e p (offc f).2 ∧ (offc f).1 = p - (offc f).2 := by
  have h : ∃ e p i, IsOut (rvl f) 1 e p i := exists_out R hf.rvl 1
  unfold offc; rw [dif_pos h]
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec, rfl⟩

/-- The reference path along `f` backwards from the `k`-th approximation of its positive end. -/
theorem refpath (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) (k : ℕ) (M : ℤ) :
    ∃ b : G, On (fun q => gz (S.path (sh f ^ k) b) (q + off (.nd f) k)) (rvl f) ((offc f).2 - k * per f) M := by
  obtain ⟨e, p, ⟨h1, h2⟩, h3⟩ := offc_spec R hf
  set i := (offc f).2
  obtain ⟨K, hK⟩ := h2 (p + (M - (i - k * per f)).toNat)
  refine ⟨sh f ^ k * sh (rvl f) ^ K, fun q hq hq' => ?_⟩
  have e1 := hK K le_rfl (p + (q - (i - k * per f)).toNat) (by omega)
  have := gz_smul (S := S) (sh f ^ k) 1 (sh (rvl f) ^ K) (q + off (.nd f) k)
  rw [mul_one] at this
  simp only; rw [this]
  have e2 : gz (S.path 1 (sh (rvl f) ^ K)) (q + off (.nd f) k) = some (e (p + (q - (i - k * per f)).toNat)) := by
    have h0 : off (.nd f) k = p - i + k * per f := by simp only [off, h3]
    rw [gz_nn _ (by rw [h0]; omega), ← e1]; congr 1; rw [h0]; omega
  rw [e2, h1, Option.map_some]; congr 1
  have h5 := hf.sh_zpow k
  simp only [rvl_apply, S.smul_inv]; congr 1
  have h6 := h5 (-1 - (i + ((q - (i - k * per f)).toNat : ℕ)))
  rw [zpow_natCast] at h6; rw [h6]; congr 1; omega

/-- Two approximations of a path from an end contain a common piece of the line. -/
theorem heads (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) {v : Obj S} (hv : v.ok) (h : Adm (.nd f) v) :
    ∃ (L : ℤ) (K : ℕ), (offc f).2 - K * per f ≤ L - 15 * per f ∧ ∀ k ≥ K, ∀ l ≥ K,
      On (fun q => gz (S.path (sh f ^ k) (ap v l)) (q + off (.nd f) k)) (rvl f) ((offc f).2 - k * per f) L := by
  have hp := hf.pos
  obtain ⟨e, p, i, h1, h2⟩ := exists_out R hf 1
  -- a place where the paths from 1 differ
  have sep : ∃ (j K : ℕ), ∀ k ≥ K, ∀ l ≥ K, (S.path 1 (sh f ^ k))[j]? ≠ (S.path 1 (ap v l))[j]? := by
    cases v with
    | pt a =>
      obtain ⟨K, hK⟩ := h2 (S.path 1 a).length
      refine ⟨(S.path 1 a).length, K, fun k hk l _ => ?_⟩
      rw [hK k hk _ le_rfl]; simp only [ap]; rw [List.getElem?_eq_none le_rfl]; simp
    | nd g =>
      have hg : Lin S g := hv
      obtain ⟨e', p', i', h1', h2'⟩ := exists_out R hg 1
      have : ∃ j, e j ≠ e' j := by
        by_contra hc; push_neg at hc
        apply h
        have pg := hg.pos
        have c1 : ∀ m : ℕ, f (i + p' + m) = g (i' + p + m) := by
          intro m
          have a1 := h1 (p' + m); have a2 := h1' (p + m)
          rw [show p + (p' + m) = p' + (p + m) by omega, hc, a2] at a1
          rw [show i + p' + (m : ℤ) = i + ((p' + m : ℕ) : ℤ) by push_cast; ring, ← a1]; congr 1; push_cast; ring
        have c2 : f = shf g (i' + p - i - p') := by
          refine R.contact hf (hg.shf _) (a := i + p') (b := i + p' + (7 * per f + per g)) (fun q hq hq' => ?_) (by rw [per_shf]; omega)
          have := c1 (q - (i + p')).toNat
          rw [show i + (p' : ℤ) + ((q - (i + p')).toNat : ℤ) = q by omega] at this
          rw [this]; simp only [shf_apply]; congr 1; omega
        exact ⟨i' + p - i - p', fun q => by rw [c2]; simp only [shf_apply]⟩
      obtain ⟨j, hj⟩ := this
      obtain ⟨K, hK⟩ := h2 j
      obtain ⟨K', hK'⟩ := h2' j
      refine ⟨j, K + K', fun k hk l hl => ?_⟩
      rw [hK k (by omega) j le_rfl]; simp only [ap]; rw [hK' l (by omega) j le_rfl]; simpa using hj
  obtain ⟨j, K₁, hj⟩ := sep
  set P := max p (j + 1) with hP
  -- the block at place P has the first index c
  set c : ℤ := i + ((P - p : ℕ) : ℤ) with hc
  obtain ⟨K₂, hK₂⟩ := h2 (P + 30 * per f)
  set K := K₁ + K₂ + ((offc f).2 + c + 30 * per f).toNat with hK
  have hKr : ((offc f).2 + c + 30 * per f).toNat ≤ K * per f := by nlinarith
  refine ⟨-c - 15 * per f, K, by push_cast; omega, fun k hk l hl => ?_⟩
  have hkr : K * per f ≤ k * per f := Nat.mul_le_mul_right _ hk
  have b1 : On (fun q => gz (S.path 1 (sh f ^ k)) (q + (P - c))) f c (c + 30 * per f) := by
    intro q hq hq'
    have := hK₂ k (by omega) (p + ((P - p) + (q - c).toNat)) (by omega)
    simp only; rw [gz_nn _ (by omega), show (q + (P - c)).toNat = p + ((P - p) + (q - c).toNat) by omega, this, h1]
    congr 2; push_cast; omega
  rcases R.fz (ap v l) hf (m := 15 * per f) le_rfl (b1.mono le_rfl (by push_cast; omega)) with h3 | ⟨o', _, h3⟩
  · exfalso
    have := h3 (c - P + j) (by omega)
    rw [gz_nn _ (by omega), gz_nn _ (by omega), show (c - P + j + (P - c)).toNat = j by omega] at this
    exact hj k (by omega) l (by omega) this.symm
  · have b2 : On (fun q => gz (S.path (ap v l) (sh f ^ k)) (q + o')) f (c + 15 * per f) (c + 30 * per f) := by
      intro q hq hq'
      simp only; rw [h3 q (by push_cast; omega)]; exact b1 q (by omega) hq'
    have b3 := b2.rv
    obtain ⟨b, hb⟩ := refpath R hf k (-c - 15 * per f)
    have b4 := hb.mono (u' := -(c + 30 * per f)) (v' := -(c + 30 * per f) + (15 * per f : ℕ)) (by push_cast at *; omega) (by push_cast; omega)
    obtain ⟨e1, e2⟩ := R.sz hf.rvl (m := 15 * per f) (by rw [per_rvl]; omega) (b3.mono le_rfl (by push_cast; omega)) b4
    rw [e1] at e2
    intro q hq hq'
    simp only; rw [e2 q (by push_cast; omega)]; exact hb q hq hq'

open Classical in
/-- The eventual value of a sequence. -/
noncomputable def lm {E : Type} (s : ℕ → Option E) : Option E :=
  if h : ∃ x, ∃ K, ∀ k ≥ K, s k = x then h.choose else none

theorem lm_eq {E : Type} {s : ℕ → Option E} {x : Option E} {K : ℕ} (h : ∀ k ≥ K, s k = x) : lm s = x := by
  have h1 : ∃ x, ∃ K, ∀ k ≥ K, s k = x := ⟨x, K, h⟩
  unfold lm; rw [dif_pos h1]
  obtain ⟨K', h2⟩ := h1.choose_spec
  rw [← h2 (K + K') (by omega), h (K + K') (by omega)]

/-- The path from `u` to `v`. If `u` is the positive end of `f`, it starts with the reversed line `f`. -/
noncomputable def T (u v : Obj S) (q : ℤ) : Option S.E :=
  lm (fun k => gz (S.path (ap u k) (ap v k)) (q + off u k))

/-- All approximations agree on a finite window. -/
def Apx (u v : Obj S) (t : ℤ → Option S.E) : Prop := ∀ N M : ℤ, ∃ K : ℕ, ∀ k ≥ K, ∀ l ≥ K,
  ∀ q, N ≤ q → q ≤ M → gz (S.path (ap u k) (ap v l)) (q + off u k) = t q

theorem Apx.eq {u v : Obj S} {t : ℤ → Option S.E} (h : Apx u v t) : t = T u v := by
  funext q
  obtain ⟨K, hK⟩ := h q q
  exact (lm_eq (K := K) (fun k hk => hK k hk k hk q le_rfl le_rfl)).symm

/-- Paths from a point converge. -/
theorem conv (R : Rules S n) (a : G) {v : Obj S} (hv : v.ok) : ∃ t : ℤ → Option S.E, (∀ M : ℤ, ∃ K, ∀ l ≥ K, ∀ q ≤ M,
    gz (S.path a (ap v l)) q = t q) ∧ (∀ f, v = .nd f → ∃ q₀ c : ℤ, 0 ≤ q₀ ∧ ∀ q ≥ q₀, t q = some (f (q + c))) := by
  cases v with
  | pt b => exact ⟨gz (S.path a b), fun M => ⟨0, fun l _ q _ => rfl⟩, fun f h => by cases h⟩
  | nd f =>
    have hf : Lin S f := hv
    obtain ⟨e, p, i, h1, h2⟩ := exists_out R hf a
    refine ⟨fun q => if 0 ≤ q then some (e q.toNat) else none, fun M => ?_, fun g hg => ?_⟩
    · obtain ⟨K, hK⟩ := h2 M.toNat
      refine ⟨K, fun l hl q hq => ?_⟩
      by_cases h0 : 0 ≤ q
      · simp only [ap]; rw [if_pos h0, gz_nn _ h0]; exact hK l hl _ (by omega)
      · simp only; rw [if_neg h0, gz_neg _ (by omega)]
    · cases hg
      refine ⟨p, i - p, by omega, fun q hq => ?_⟩
      simp only; rw [if_pos (by omega)]
      have := h1 (q - p).toNat
      rw [show p + (q - p).toNat = q.toNat by omega] at this
      rw [this]; congr 2; omega

theorem apx (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (h : Adm u v) :
    ∃ t, Apx u v t ∧
      (∀ f, u = .nd f → ∃ L : ℤ, ∀ q < L, t q = some (rvl f q)) ∧
      (∀ f, v = .nd f → ∃ q₀ c : ℤ, ∀ q ≥ q₀, t q = some (f (q + c))) := by
  cases u with
  | pt a =>
    obtain ⟨t, h1, h2⟩ := conv R a hv
    refine ⟨t, fun N M => ?_, (fun f h => by cases h), fun f hf => ?_⟩
    · obtain ⟨K, hK⟩ := h1 M
      exact ⟨K, fun k _ l hl q _ hq => by simp only [ap, off, add_zero]; exact hK l hl q hq⟩
    · obtain ⟨q₀, c, _, h3⟩ := h2 f hf; exact ⟨q₀, c, h3⟩
  | nd f =>
    have hf : Lin S f := hu
    have hp := hf.pos
    obtain ⟨L, K₀, h0, h1⟩ := heads R hf hv h
    obtain ⟨t, h2, h3⟩ := conv R (sh f ^ K₀) hv
    refine ⟨fun q => if q < L then some (rvl f q) else t (q + off (.nd f) K₀), fun N M => ?_, ?_, ?_⟩
    · obtain ⟨K₁, hK₁⟩ := h2 (M + off (.nd f) K₀)
      set K := K₀ + K₁ + ((offc f).2 - N).toNat with hK
      have e0 : ((offc f).2 - N).toNat ≤ K * per f := by nlinarith
      refine ⟨K, fun k hk l hl q hq hq' => ?_⟩
      have e1 : K * per f ≤ k * per f := Nat.mul_le_mul_right _ hk
      by_cases hqL : q < L
      · simp only; rw [if_pos hqL]; exact h1 k (by omega) l (by omega) q (by push_cast at *; omega) hqL
      · simp only; rw [if_neg hqL, ← hK₁ l (by omega) _ (by omega)]
        have e2 : K₀ * per f ≤ k * per f := Nat.mul_le_mul_right _ (by omega)
        exact R.ez hf.rvl (x := L - 15 * per f) (m := 15 * per f) (by rw [per_rvl]; omega)
          ((h1 k (by omega) l (by omega)).mono (by push_cast at *; omega) (by push_cast; omega))
          ((h1 K₀ le_rfl l (by omega)).mono (by push_cast at *; omega) (by push_cast; omega)) q (by omega)
    · intro g hg; cases hg
      exact ⟨L, fun q hq => by simp only; rw [if_pos hq]⟩
    · intro g hg
      obtain ⟨q₀, c, _, h4⟩ := h3 g hg
      refine ⟨max L (q₀ - off (.nd f) K₀), off (.nd f) K₀ + c, fun q hq => ?_⟩
      simp only; rw [if_neg (by omega), h4 _ (by omega)]; congr 2; ring

theorem T_apx (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (h : Adm u v) : Apx u v (T u v) := by
  obtain ⟨t, h1, _⟩ := apx R hu hv h; rw [← h1.eq]; exact h1

theorem T_head (R : Rules S n) {f : ℤ → S.E} {v : Obj S} (hu : Lin S f) (hv : v.ok) (h : Adm (.nd f) v) :
    ∃ L : ℤ, ∀ q < L, T (.nd f) v q = some (rvl f q) := by
  obtain ⟨t, h1, h2, _⟩ := apx R (u := .nd f) hu hv h; rw [← h1.eq]; exact h2 f rfl

theorem T_tail (R : Rules S n) {f : ℤ → S.E} {u : Obj S} (hu : u.ok) (hf : Lin S f) (h : Adm u (.nd f)) :
    ∃ q₀ c : ℤ, ∀ q ≥ q₀, T u (.nd f) q = some (f (q + c)) := by
  obtain ⟨t, h1, _, h2⟩ := apx R (v := .nd f) hu hf h; rw [← h1.eq]; exact h2 f rfl

theorem T_pt (a b : G) (q : ℤ) : T (S := S) (.pt a) (.pt b) q = gz (S.path a b) q := by
  unfold T; exact lm_eq (K := 0) (fun k _ => by simp [ap, off])

end EB
