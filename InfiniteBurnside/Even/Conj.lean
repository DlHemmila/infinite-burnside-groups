import InfiniteBurnside.Even.Circ

/-! Two lifts of a finite group are conjugate; rotations have no lifts of finite order. -/
namespace EB
namespace Rot
open Relation
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

theorem pow_D {f u : G} (h : f * u⁻¹ ∈ R.D) (k : ℕ) : f ^ k * (u ^ k)⁻¹ ∈ R.D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := R.D.mul_mem (R.D_normal.conj_mem _ ih f) h
    have e : f ^ (k + 1) * (u ^ (k + 1))⁻¹ = f * (f ^ k * (u ^ k)⁻¹) * f⁻¹ * (f * u⁻¹) := by
      rw [pow_succ', pow_succ]; group
    rw [e]; exact h1

/-- Close points are close on every circle. -/
theorem cd_close {X y y' : O} (hX : R.L X) (hy : ¬ R.L y) (hy' : ¬ R.L y') (h : ∀ Z, R.L Z → R.d Z y y' ≤ err) :
    R.cd X y y' ≤ err := by
  have hN := R.two_strong_lt
  have := cfg.separation
  obtain ⟨δ, h1, h2, _⟩ := R.exists_tight X y
  have n1 : R.Nq X y := R.nq_pt hX hy
  have n2 : R.Nq X y' := R.nq_pt hX hy'
  have h3 : ∀ Z, R.L Z → R.d Z (δ • y) (δ • y') ≤ err := fun Z hZ => by
    have hZ' := R.L_smul δ⁻¹ Z hZ
    have := R.d_smul δ hZ' (a := y) (b := y') (fun h => hy (h ▸ hZ')) (fun h => hy' (h ▸ hZ'))
    rw [smul_inv_smul] at this; rw [this]; exact h _ hZ'
  have c := R.cr_near hX (δ • y') (n2 δ h1) (fun Z hZ z1 z2 => by
    have t1 := h2 Z hZ z1 (fun h => hy ((R.L_smul_iff δ y).mp (h ▸ hZ)))
    have := R.d_tri Z X (δ • y) (δ • y')
    have := h3 Z hZ; omega)
  rw [← R.cd_right hX n2 h1, ← R.cd_left hX n1 h1]
  unfold cd
  have t2 := dvd_sub (R.cr_tight hX h2 (n1 δ h1)) c.2
  have e : R.cr X (δ • y) - R.p X (δ • y) - (R.cr X (δ • y') - R.p X (δ • y')) =
    R.cr X (δ • y) - R.cr X (δ • y') - (R.p X (δ • y) - R.p X (δ • y')) := by ring
  rw [e] at t2
  rw [cn_congr t2]
  exact (cn_abs _ _).trans (h3 X hX)

/-- `U` lies on the side of `y`, seen from `V`. -/
def Sd (y y' U V : O) : Prop := R.cd V U y ≤ err ∧ R.cd U V y' ≤ err

/-- Both distances exceed twice the weak trigger. This does not follow
from exceeding the strong trigger in the quarter-lap configuration. -/
theorem sd_dich {y y' U V : O} (hU : R.L U) (hV : R.L V) (h : R.Nq U V) (uy : R.Nq U y) (uy' : R.Nq U y') (vy : R.Nq V y) (vy' : R.Nq V y')
    (u : 2 * θ + 1 ≤ R.cd U y y') (v : 2 * θ + 1 ≤ R.cd V y y') : R.Sd y y' U V ∨ R.Sd y y' V U := by
  have := cfg.weak
  have t1 := R.cd_tri V y U y'
  have t2 := R.cd_tri U y V y'
  rw [R.cd_comm V y U] at t1
  rw [R.cd_comm U y V] at t2
  by_cases c : θ < R.cd V U y
  · right
    have w1 := R.cd_w hV hU h.symm vy uy c
    have w2 := R.cd_w hU hV h uy' vy' (by omega)
    exact ⟨w1, w2⟩
  · left
    have w1 := R.cd_w hV hU h.symm vy' uy' (by omega)
    have w2 := R.cd_w hU hV h uy vy (by omega)
    exact ⟨w2, w1⟩

private theorem sd_gap {y y' U V W : O} (a : R.Sd y y' U V) (b : R.Sd y y' V W) :
    R.cd V y y' ≤ R.cd V U W + 2 * err := by
  have t1 := R.cd_tri V y U y'
  have t2 := R.cd_tri V U W y'
  rw [R.cd_comm V y U] at t1
  have a1 := a.1; have b2 := b.2
  omega

/-- Put the vertex with the stronger bound in the middle of the cycle. -/
private theorem sd_no_cycle {y y' U V W : O} (hU : R.L U) (hV : R.L V)
    (h1 : R.Nq U V) (h2 : R.Nq V W) (n : R.Nq U W)
    (u : 2 * θ + 1 ≤ R.cd U y y') (v : θ + 1 + 2 * err ≤ R.cd V y y')
    (a : R.Sd y y' U V) (b : R.Sd y y' V W) (c : R.Sd y y' W U) : False := by
  have := cfg.cycle
  have gap := R.sd_gap a b
  have w1 := R.cd_w hV hU h1.symm h2 n (by omega)
  have t3 := R.cd_tri U W V y'
  rw [R.cd_comm U W V] at t3
  have t4 := R.cd_tri U y W y'
  rw [R.cd_comm U y W] at t4
  have a2 := a.2; have c1 := c.1
  omega

theorem sd_trans {y y' U V W : O} (hU : R.L U) (hV : R.L V) (hW : R.L W) (h1 : R.Nq U V) (h2 : R.Nq V W)
    (uy : R.Nq U y) (uy' : R.Nq U y') (wy : R.Nq W y) (wy' : R.Nq W y')
    (u : 2 * θ + 1 ≤ R.cd U y y') (v : 2 * θ + 1 ≤ R.cd V y y') (w : 2 * θ + 1 ≤ R.cd W y y')
    (strong : θ + 1 + 2 * err ≤ R.cd U y y' ∨ θ + 1 + 2 * err ≤ R.cd V y y' ∨ θ + 1 + 2 * err ≤ R.cd W y y')
    (a : R.Sd y y' U V) (b : R.Sd y y' V W) : R.Nq U W ∧ R.Sd y y' U W := by
  have := cfg.weak
  have n : R.Nq U W := by
    intro δ hδ h3
    have e : R.cd V U W = 0 := by
      rw [← h3, R.cd_left hV h2 hδ]; unfold cd; rw [sub_self]; exact cn_zero.mpr (dvd_zero _)
    have := R.sd_gap a b
    omega
  refine ⟨n, (R.sd_dich hU hW n uy uy' wy wy' u w).resolve_right (fun c => ?_)⟩
  rcases strong with hu | hv | hw
  · exact R.sd_no_cycle hW hU n.symm h1 h2.symm w hu c a b
  · exact R.sd_no_cycle hU hV h1 h2 n u hv a b c
  · exact R.sd_no_cycle hV hW h2 n.symm h1.symm v hw b c a

/-- A long line between two small orbits of `f` is preserved by `f`. -/
theorem circle_fix {X y y' : O} {f : G} (hX : R.L X) {m : ℕ} (hm : 0 < m) (hf : f ^ m = 1)
    (ny : ∀ k : ℕ, R.Nq (f ^ k • X) y) (ny' : ∀ k : ℕ, R.Nq (f ^ k • X) y')
    (base : N - err ≤ R.cd X y y')
    (ha : ∀ k : ℕ, 2 * θ + 1 ≤ R.cd (f ^ k • X) y y') (hb : ∀ k : ℕ, R.cd (f ^ k • X) y (f • y) ≤ err) : ∃ δ ∈ R.D, (δ * f) • X = X := by
  by_contra hc
  push_neg at hc
  have n1 : R.Nq X (f • X) := fun δ hδ h => hc δ hδ (by rw [mul_smul]; exact h)
  have nk : ∀ k : ℕ, R.Nq (f ^ k • X) (f ^ (k + 1) • X) := fun k => by
    have := Nq.smul R n1 (f ^ k); rwa [← mul_smul, ← pow_succ] at this
  have hL : ∀ k : ℕ, R.L (f ^ k • X) := fun k => R.L_smul _ _ hX
  have := cfg.cycle
  have bad : ∀ {U}, 2 * θ + 1 ≤ R.cd U y y' → ¬ (R.cd U U y ≤ err ∧ R.cd U U y' ≤ err) := fun {U} h h1 => by
    have := R.cd_tri U y U y'; rw [R.cd_comm U y U] at this; omega
  have z1 : R.Nq X y := by simpa using ny 0
  have z2 : R.Nq X y' := by simpa using ny' 0
  have hN := R.lifts_lt
  have strong : θ + 1 + 2 * err ≤ R.cd X y y' := by omega
  have z3 : 2 * θ + 1 ≤ R.cd X y y' := by omega
  -- the relation is preserved by `f`
  have eqv : ∀ {k l : ℕ}, R.Nq (f ^ k • X) (f ^ l • X) → R.Nq (f ^ (k + 1) • X) (f ^ (l + 1) • X) →
      R.Sd y y' (f ^ k • X) (f ^ l • X) → R.Sd y y' (f ^ (k + 1) • X) (f ^ (l + 1) • X) := by
    intro k l h1 h2 h3
    refine (R.sd_dich (hL _) (hL _) h2 (ny _) (ny' _) (ny _) (ny' _) (ha _) (ha _)).resolve_right (fun h4 => ?_)
    have e := R.cd_smul f (hL l) h1.symm (ny l)
    rw [← mul_smul, ← mul_smul, ← pow_succ', ← pow_succ'] at e
    have t1 := R.cd_tri (f ^ (l + 1) • X) y (f • y) (f ^ (k + 1) • X)
    rw [R.cd_comm _ (f • y)] at t1
    have t2 := R.cd_tri (f ^ (l + 1) • X) y (f ^ (k + 1) • X) y'
    have := ha (l + 1); have := hb (l + 1); have := h3.1; have := h4.2
    omega
  rcases R.sd_dich hX (R.L_smul f X hX) n1 z1 z2 (by simpa using ny 1) (by simpa using ny' 1) z3 (by simpa using ha 1) with h | h
  · have s1 : ∀ k : ℕ, R.Sd y y' (f ^ k • X) (f ^ (k + 1) • X) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => exact eqv (nk k) (nk (k + 1)) ih
    have s2 : ∀ k : ℕ, R.Nq X (f ^ (k + 1) • X) ∧ R.Sd y y' X (f ^ (k + 1) • X) := by
      intro k
      induction k with
      | zero => exact ⟨by simpa using n1, by simpa using h⟩
      | succ k ih => exact R.sd_trans hX (hL _) (hL _) ih.1 (nk _) z1 z2 (ny _) (ny' _) z3 (ha _) (ha _) (Or.inl strong) ih.2 (s1 _)
    have := (s2 (m - 1)).2
    rw [Nat.sub_add_cancel hm, hf, one_smul] at this
    exact bad z3 this
  · have s1 : ∀ k : ℕ, R.Sd y y' (f ^ (k + 1) • X) (f ^ k • X) := by
      intro k
      induction k with
      | zero => simpa using h
      | succ k ih => exact eqv (nk k).symm (nk (k + 1)).symm ih
    have s2 : ∀ k : ℕ, R.Nq (f ^ (k + 1) • X) X ∧ R.Sd y y' (f ^ (k + 1) • X) X := by
      intro k
      induction k with
      | zero => exact ⟨by simpa using n1.symm, by simpa using h⟩
      | succ k ih => exact R.sd_trans (hL _) (hL _) hX (nk _).symm ih.1 (ny _) (ny' _) z1 z2 (ha _) (ha _) z3 (Or.inr (Or.inr strong)) (s1 _) ih.2
    have := (s2 (m - 1)).2
    rw [Nat.sub_add_cancel hm, hf, one_smul] at this
    exact bad z3 this

/-- Powers of half-turns, central in the stabilizer up to the kernel. -/
def Half : Prop := ∀ X, R.L X → ∀ k : ℤ, ∃ h : G, h • X = X ∧ (∀ z, z ≠ X → R.p X (h • z) = R.p X z + N * k) ∧
  (∀ u, u • X = X → h * u * h⁻¹ * u⁻¹ ∈ R.D) ∧ h * h ∈ R.D

theorem d_pt (g : G) {X a b : O} (hX : R.L X) (ha : ¬ R.L a) (hb : ¬ R.L b) : R.d X (g • a) (g • b) = R.d (g⁻¹ • X) a b := by
  have hZ' := R.L_smul g⁻¹ X hX
  have := R.d_smul g hZ' (a := a) (b := b) (fun h => ha (h ▸ hZ')) (fun h => hb (h ▸ hZ'))
  rwa [smul_inv_smul] at this

theorem d_inv (g : G) {X a b : O} (hX : R.L X) (ha : g • a ≠ X) (hb : g • b ≠ X) : R.d X (g • a) (g • b) = R.d (g⁻¹ • X) a b := by
  have hZ' := R.L_smul g⁻¹ X hX
  have := R.d_smul g hZ' (a := a) (b := b) (fun h => ha (by rw [h, smul_inv_smul])) (fun h => hb (by rw [h, smul_inv_smul]))
  rwa [smul_inv_smul] at this

/-! The lines that are almost half a turn long -/
def La (a b : O) : Set O := {Z | R.L Z ∧ Z ≠ a ∧ Z ≠ b ∧ N - err ≤ R.d Z a b}
theorem La_fin (a b : O) : (R.La a b).Finite :=
  (R.pf a b).subset (fun X h => ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; have := R.two_strong_lt; have := cfg.separation; unfold d at *; omega⟩)
theorem La_comm (a b : O) : R.La a b = R.La b a := by
  ext Z
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, by rw [R.d_comm]; exact h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, by rw [R.d_comm]; exact h4⟩⟩

theorem La_sub {a b X : O} (hX : R.L X) (haX : a ≠ X) (hbX : b ≠ X) (h : τ < R.d X a b) : R.La a X ⊆ R.La a b := by
  have hN := R.two_strong_lt
  have := cfg.separation
  rintro Z ⟨h1, h2, h3, h4⟩
  have hb : Z ≠ b := by
    rintro rfl
    have := R.glue_end hX h1 hbX haX h2.symm (by rwa [d_comm])
    unfold d at h4; omega
  have := R.glue_a hX h1 h3.symm haX hbX h2.symm hb.symm h (by omega)
  exact ⟨h1, h2, hb, by unfold d at *; rw [this]; exact h4⟩

theorem La_lt {a b X : O} (h : X ∈ R.La a b) : (R.La a X).ncard < (R.La a b).ncard ∧ (R.La X b).ncard < (R.La a b).ncard := by
  have hN := R.two_strong_lt
  have := cfg.separation
  have one : ∀ {a b : O}, X ∈ R.La a b → (R.La a X).ncard < (R.La a b).ncard := fun {a b} h =>
    Set.ncard_lt_ncard ⟨R.La_sub h.1 h.2.1.symm h.2.2.1.symm (by have := h.2.2.2; omega), fun hc => (hc h).2.2.1 rfl⟩ (R.La_fin a b)
  refine ⟨one h, ?_⟩
  rw [R.La_comm X b, R.La_comm a b]; rw [R.La_comm a b] at h; exact one h

/-- The first long line. -/
theorem La_first {a b : O} (h : R.La a b ≠ ∅) : ∃ X ∈ R.La a b, R.La a X = ∅ := by
  have hN := R.two_strong_lt
  have := cfg.separation
  obtain ⟨X, hX⟩ := Set.nonempty_iff_ne_empty.mpr h
  induction hm : (R.La a X).ncard using Nat.strong_induction_on generalizing X with
  | _ m ih =>
  by_cases c : R.La a X = ∅
  · exact ⟨X, hX, c⟩
  obtain ⟨Z, hZ⟩ := Set.nonempty_iff_ne_empty.mpr c
  exact ih _ (by rw [← hm]; exact (R.La_lt hZ).1) Z (R.La_sub hX.1 hX.2.1.symm hX.2.2.1.symm (by have := hX.2.2.2; omega) hZ) rfl

theorem La_none {a b : O} (h : R.La a b = ∅) {Z : O} (hZ : R.L Z) (h1 : Z ≠ a) (h2 : Z ≠ b) : R.d Z a b < N - err := by
  by_contra hc
  have : Z ∈ (∅ : Set O) := h ▸ (⟨hZ, h1, h2, by omega⟩ : Z ∈ R.La a b)
  exact this

/-- Without ties only turns about `X` itself are possible. -/
theorem only_turns {X c c' : O} {δ : G} (hδ : δ ∈ R.D) (hc : δ • c = c') (h1 : ∀ Z, R.L Z → Z ≠ X → Z ≠ c → R.d Z X c < N) (h2 : R.Tight X c') :
    c' = c ∨ (R.L X ∧ ∃ k : ℤ, c' = R.ρ X ^ k • c) := by
  have fl := R.flips (o := X) (b := c) hδ (fun Z hZ z1 z2 => (h1 Z hZ z1 z2).le) (by rw [hc]; exact h2)
  rw [hc] at fl
  clear hc h2 hδ
  induction fl with
  | refl => exact Or.inl rfl
  | @tail b b' _ h ih =>
    obtain ⟨_, Y, r, hY, hr, rfl, h3⟩ := h
    have key : ∃ s : G, (s = 1 ∨ (R.L X ∧ ∃ k : ℤ, s = R.ρ X ^ k)) ∧ b = s • c ∧ s • X = X := by
      rcases ih with rfl | ⟨h4, k, rfl⟩
      · exact ⟨1, Or.inl rfl, (one_smul _ _).symm, one_smul _ _⟩
      · exact ⟨_, Or.inr ⟨h4, k, rfl⟩, rfl, R.H_fix h4 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)⟩
    obtain ⟨s, s1, rfl, s3⟩ := key
    rcases h3 with rfl | ⟨h3, h4, h5, _⟩
    · right
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
      refine ⟨hY, ?_⟩
      rcases s1 with rfl | ⟨_, l, rfl⟩
      · exact ⟨k, by rw [one_smul]⟩
      · exact ⟨k + l, by rw [zpow_add, mul_smul]⟩
    · exfalso
      have e1 := R.d_inv s (X := Y) (a := X) (b := c) hY (by rw [s3]; exact h3.symm) h4.symm
      rw [s3] at e1
      have := h1 (s⁻¹ • Y) (R.L_smul _ _ hY) (fun h => h3 (by rw [← s3, ← h, smul_inv_smul])) (fun h => h4 (by rw [← h, smul_inv_smul]))
      omega

section lifts
variable (hh : R.Half) {ι : Type}

/-- How an element acts on the readings of a line that it preserves. -/
theorem act_line {X : O} {u : G} (hX : R.L X) (hu : u • X = X) : ∃ ε c : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, z ≠ X → R.p X (u • z) = ε * R.p X z + lap * c := by
  obtain ⟨ε, k, h1, h2⟩ := R.eqv u X hX
  rw [hu] at h2; exact ⟨ε, k, h1, h2⟩

theorem tr_pow {X z : O} {u : G} (hu : u • X = X) {c : ℤ} (h : ∀ z, z ≠ X → R.p X (u • z) = R.p X z + lap * c) (hz : z ≠ X) (m : ℕ) :
    R.p X (u ^ m • z) = R.p X z + lap * (m * c) := by
  have ne : ∀ m : ℕ, u ^ m • z ≠ X := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih => rw [pow_succ', mul_smul]; intro h1; rw [← hu] at h1; exact ih (smul_left_cancel u h1)
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, h _ (ne m), ih]; push_cast; ring

theorem tr_fin {X z : O} {u : G} (hu : u • X = X) {c : ℤ} (h : ∀ z, z ≠ X → R.p X (u • z) = R.p X z + lap * c) (hz : z ≠ X)
    (hf : ∃ m : ℕ, 0 < m ∧ u ^ m = 1) : c = 0 := by
  obtain ⟨m, hm, h1⟩ := hf
  have := R.tr_pow hu h hz m
  rw [h1, one_smul] at this
  have hl : (lap : ℤ) ≠ 0 := by have := cfg.lap_pos; omega
  have h2 : (m : ℤ) * c = 0 := (mul_eq_zero.mp (show (lap : ℤ) * (m * c) = 0 by linarith)).resolve_left hl
  rcases mul_eq_zero.mp h2 with h3 | h3
  · omega
  · exact h3

include hh in
/-- Conjugation by a power of the half-turn corrects all lifts at once. -/
theorem adjust {X w : O} {f : ι → G} {w' : ι → O} {k : ι → ℤ} (hX : R.L X) (hfX : ∀ i, f i • X = X) (hw : w ≠ X)
    (hfin : ∀ i, ∃ m : ℕ, 0 < m ∧ f i ^ m = 1) (hfin2 : ∀ i j, ∃ m : ℕ, 0 < m ∧ (f i * (f j)⁻¹) ^ m = 1)
    (h1 : ∀ i, R.p X (f i • w) = R.p X (w' i) + 2 * (N * k i)) (h2 : ∀ i, (R.p X (w' i) - R.p X w).natAbs ≤ err) :
    ∃ h : G, h • X = X ∧ ∀ i, h * f i * h⁻¹ = R.ρ X ^ (- k i) * f i := by
  have hN := R.lifts_lt
  choose ε c hε hc using fun i => R.act_line hX (hfX i)
  have inv_ne : ∀ {u : G} {z}, u • X = X → z ≠ X → u⁻¹ • z ≠ X := fun {u z} hu hz h => hz (by rw [← hu, ← h, smul_inv_smul])
  -- translations are trivial
  have a1 : ∀ i, ε i = 1 → c i = 0 ∧ k i = 0 := fun i hi => by
    have h3 : c i = 0 := R.tr_fin (hfX i) (fun z hz => by rw [hc i z hz, hi, one_mul]) hw (hfin i)
    refine ⟨h3, ?_⟩
    have h4 := hc i w hw
    rw [h1 i, hi, h3] at h4
    have := h2 i
    rcases mulN N (k i) with h5 | h5
    · exact h5.1
    · omega
  -- all reflections have the same center
  have a2 : ∀ i j, ε i = -1 → ε j = -1 → c i = c j := fun i j hi hj => by
    have h3 : ∀ z, z ≠ X → R.p X ((f i * (f j)⁻¹) • z) = R.p X z + lap * (c i - c j) := fun z hz => by
      have n1 := inv_ne (hfX j) hz
      have e1 := hc j _ n1
      rw [smul_inv_smul] at e1
      rw [mul_smul, hc i _ n1, hi]; rw [hj] at e1; linarith
    have := R.tr_fin (by rw [mul_smul, inv_smul_eq_iff.mpr (hfX j).symm, hfX i]) h3 hw (hfin2 i j)
    omega
  have a3 : ∃ l : ℤ, ∀ i, ε i = -1 → k i = l := by
    by_cases h : ∃ j, ε j = -1
    · obtain ⟨j, hj⟩ := h
      refine ⟨k j, fun i hi => ?_⟩
      have e1 := hc i w hw; have e2 := hc j w hw
      rw [h1 i, hi] at e1; rw [h1 j, hj, ← a2 i j hi hj] at e2
      have := h2 i; have := h2 j
      have e3 : (N : ℤ) * (k i - k j) = N * k i - N * k j := by ring
      rcases mulN N (k i - k j) with h5 | h5
      · omega
      · omega
    · push_neg at h
      exact ⟨0, fun i hi => absurd hi (h i)⟩
  obtain ⟨l, hl⟩ := a3
  obtain ⟨h, b1, b2, b3, _⟩ := hh X hX (-l)
  refine ⟨h, b1, fun i => ?_⟩
  have hD := b3 _ (hfX i)
  have fx : (h * f i * h⁻¹ * (f i)⁻¹) • X = X := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.mpr (hfX i).symm, inv_smul_eq_iff.mpr b1.symm, hfX i, b1]
  have hH : h * f i * h⁻¹ * (f i)⁻¹ ∈ R.H X := by
    rcases R.stab hD (by rw [fx]; exact R.tight_self X) with h3 | h3
    · rw [h3]; exact Subgroup.one_mem _
    · exact h3.2
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hH
  have n1 := inv_ne (hfX i) hw
  have n2 := inv_ne b1 n1
  have n3 : f i • h⁻¹ • (f i)⁻¹ • w ≠ X := fun h => n2 (by rw [← hfX i] at h; exact smul_left_cancel _ h)
  have r1 := R.p_pow hX hw t
  rw [ht] at r1
  have r2 := b2 _ n3
  have r3 := hc i _ n2
  have r4 := b2 _ n2
  have r5 := hc i _ n1
  rw [smul_inv_smul] at r4 r5
  rw [mul_smul, mul_smul, mul_smul] at r1
  have tk : t = - k i := by
    have hm : (N : ℤ) * -l = -(N * l) := by ring
    rw [hm] at r2 r4
    rcases hε i with hi | hi
    · have := (a1 i hi).2
      rw [hi] at r3 r5
      rw [this]
      rcases mulN N t with h5 | h5
      · rw [h5.1]; rfl
      · have e : (2 * N * t : ℤ) = 2 * (N * t) := by ring
        rw [e] at r1; omega
    · rw [hl i hi]
      rw [hi] at r3 r5
      have e : (2 * N * t : ℤ) = 2 * (N * t) := by ring
      rw [e] at r1
      have e3 : (N : ℤ) * (t + l) = N * t + N * l := by ring
      rcases mulN N (t + l) with h5 | h5
      · omega
      · omega
  rw [← tk, ht]; group

include hh in
theorem conj_line (e : ℕ) : ∀ (f f' : ι → G) (X y' : O), (R.La X y').ncard = e → R.L X → R.Tight X y' → ¬ R.L y' →
    (∀ g : G, g • y' = y' → g = 1) → (∀ i, f i • X = X) → (∀ i, f i * (f' i)⁻¹ ∈ R.D) → (∀ i, ∃ m : ℕ, 0 < m ∧ f i ^ m = 1) →
    (∀ i j, ∃ m : ℕ, 0 < m ∧ (f i * (f j)⁻¹) ^ m = 1) → (∀ i (k : ℕ) X, R.L X → R.d X y' (f' i ^ k • y') ≤ err) →
    ∃ b : G, ∀ i, b * f i * b⁻¹ = f' i := by
  have hN := R.two_strong_lt
  have := cfg.separation
  have := R.lifts_lt
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro f f' X y' hE hX ht hy' free hfX hD hfin hfin2 s'
  have npt : ∀ {X z : O}, R.L X → ¬ R.L z → X ≠ z := fun h h1 h2 => h1 (h2 ▸ h)
  have ny' : ∀ g : G, ¬ R.L (g • y') := fun g h => hy' ((R.L_smul_iff g y').mp h)
  by_cases hL : R.La X y' = ∅
  · -- no long line is left
    have b1 : ∀ i, ∀ Z, R.L Z → Z ≠ X → Z ≠ f' i • y' → R.d Z X (f' i • y') < N := fun i Z hZ z1 _ => by
      have := R.d_tri Z X y' (f' i • y')
      have := s' i 1 Z hZ; rw [pow_one] at this
      have := R.La_none hL hZ z1 (npt hZ hy'); omega
    have b2 : ∀ i, R.Tight X (f i • y') := fun i => by have := ht.smul R (f i); rwa [hfX i] at this
    have b3 : ∀ i, ∃ k : ℤ, f i • y' = R.ρ X ^ k • f' i • y' := fun i => by
      rcases R.only_turns (hD i) (by rw [mul_smul, inv_smul_smul]) (b1 i) (b2 i) with h | ⟨_, k, h⟩
      · exact ⟨0, by rw [h, zpow_zero, one_smul]⟩
      · exact ⟨k, h⟩
    choose k hk using b3
    obtain ⟨h, h1, h2⟩ := R.adjust hh (w := y') (w' := fun i => f' i • y') (k := k) hX hfX (npt hX hy').symm hfin hfin2
      (fun i => by rw [hk i, R.p_pow hX (npt hX (ny' _)).symm]; ring)
      (fun i => by have := s' i 1 X hX; rw [pow_one, d_comm] at this; exact this)
    refine ⟨h, fun i => ?_⟩
    rw [h2 i]
    have := free ((f' i)⁻¹ * (R.ρ X ^ (- k i) * f i)) (by rw [mul_smul, mul_smul, hk i, ← mul_smul (R.ρ X ^ (- k i)), ← zpow_add, neg_add_cancel, zpow_zero, one_smul, inv_smul_smul])
    exact (inv_mul_eq_one.mp this).symm
  · -- go to the first long line
    obtain ⟨Y, hY, hY0⟩ := R.La_first hL
    have nt : ∀ Z, R.L Z → Z ≠ X → Z ≠ Y → R.d Z X Y < N := fun Z hZ z1 z2 => by have := R.La_none hY0 hZ z1 z2; omega
    have dY := hY.2.2.2
    have hx' := ht Y hY.1 hY.2.1 hY.2.2.1
    have t := (R.glue_tight hY.1 hY.2.1.symm hY.2.2.1.symm (by omega) hx').mp ht
    have c0 : N - err ≤ R.cd Y X y' := by
      rw [R.cd_tight hY.1 t.1.symm t.2 hY.2.1.symm hY.2.2.1.symm, cn_small (by unfold d at hx'; exact hx')]
      unfold d at dY; exact dY
    have fk : ∀ i (k : ℕ), f i ^ k • X = X := fun i k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hfX i, ih]
    have nY : R.Nq Y X := R.nq_tight t.1.symm hY.2.1.symm
    have fix : ∀ i, ∃ δ ∈ R.D, (δ * f i) • Y = Y := fun i => by
      obtain ⟨m, hm, hm'⟩ := hfin i
      have nYk : ∀ k : ℕ, R.Nq (f i ^ k • Y) X := fun k => by have := Nq.smul R nY (f i ^ k); rwa [fk] at this
      refine R.circle_fix (y := X) (y' := y') hY.1 hm hm' nYk (fun k => R.nq_pt (R.L_smul _ _ hY.1) hy') c0 (fun k => ?_) (fun k => ?_)
      · have hV := R.L_smul (f i ^ k) Y hY.1
        have h1 := R.cd_smul (f i ^ k) hY.1 nY (R.nq_pt hY.1 hy')
        rw [fk] at h1
        have h3 : R.cd (f i ^ k • Y) y' (f i ^ k • y') ≤ err := by
          have h1 := R.cd_close hV hy' (ny' (f' i ^ k)) (fun Z hZ => s' i k Z hZ)
          have h2 : f i ^ k • y' = (f i ^ k * (f' i ^ k)⁻¹) • (f' i ^ k • y') := by rw [mul_smul, inv_smul_smul]
          rw [h2, R.cd_right hV (R.nq_pt hV (ny' _)) (R.pow_D (hD i) k)]; exact h1
        have h5 := R.cd_tri (f i ^ k • Y) X y' (f i ^ k • y')
        omega
      · rw [hfX i]
        have : R.cd (f i ^ k • Y) X X = 0 := by unfold cd; rw [sub_self]; exact cn_zero.mpr (dvd_zero _)
        omega
    have b3 : ∀ i, ∃ k : ℤ, f i • Y = R.ρ X ^ k • Y := fun i => by
      obtain ⟨δ, d1, d2⟩ := fix i
      have tt := t.1.smul R (f i)
      rw [hfX i] at tt
      rcases R.only_turns (R.D.inv_mem d1) (by rw [inv_smul_eq_iff, ← mul_smul]; exact d2.symm) nt tt with h | ⟨_, k, h⟩
      · exact ⟨0, by rw [h, zpow_zero, one_smul]⟩
      · exact ⟨k, h⟩
    choose k hk using b3
    obtain ⟨h, h1, h2⟩ := R.adjust hh (w := Y) (w' := fun _ => Y) (k := k) hX hfX hY.2.1 hfin hfin2
      (fun i => by rw [hk i, R.p_pow hX hY.2.1]; ring) (fun i => by simp)
    have conj2 : ∀ i, h * f i * h⁻¹ * (f' i)⁻¹ ∈ R.D := fun i => by
      rw [h2 i, mul_assoc]; exact R.D.mul_mem (R.H_le_D hX (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)) (hD i)
    obtain ⟨b, hb⟩ := ih _ (by rw [← hE]; exact (R.La_lt hY).2) (fun i => h * f i * h⁻¹) f' Y y' rfl hY.1 t.2 hy' free
      (fun i => by
        show (h * f i * h⁻¹) • Y = Y
        rw [h2 i, mul_smul, hk i, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul])
      conj2 (fun i => by obtain ⟨m, hm, hm'⟩ := hfin i; exact ⟨m, hm, by rw [conj_pow, hm']; group⟩)
      (fun i j => by
        obtain ⟨m, hm, hm'⟩ := hfin2 i j
        refine ⟨m, hm, ?_⟩
        have e : h * f i * h⁻¹ * (h * f j * h⁻¹)⁻¹ = h * (f i * (f j)⁻¹) * h⁻¹ := by group
        rw [e, conj_pow, hm']; group) s'
    refine ⟨b * h, fun i => ?_⟩
    rw [← hb i]; group

include hh in
/-- Two lifts of a finite group with small orbits are conjugate. -/
theorem conj_lifts (f f' : ι → G) {y y' : O} (hy : ¬ R.L y) (hy' : ¬ R.L y')
    (free : ∀ g : G, g • y' = y' → g = 1) (hD : ∀ i, f i * (f' i)⁻¹ ∈ R.D) (hfin : ∀ i, ∃ m : ℕ, 0 < m ∧ f i ^ m = 1)
    (hfin2 : ∀ i j, ∃ m : ℕ, 0 < m ∧ (f i * (f j)⁻¹) ^ m = 1)
    (s : ∀ i (k : ℕ) X, R.L X → R.d X y (f i ^ k • y) ≤ err) (s' : ∀ i (k : ℕ) X, R.L X → R.d X y' (f' i ^ k • y') ≤ err) :
    ∃ b : G, ∀ i, b * f i * b⁻¹ = f' i := by
  have hN := R.two_strong_lt
  have := cfg.separation
  have := R.lifts_lt
  have npt : ∀ {X z : O}, R.L X → ¬ R.L z → X ≠ z := fun h h1 h2 => h1 (h2 ▸ h)
  -- first with a tight pair
  suffices H : ∀ (f' : ι → G) (y' : O), R.Tight y y' → ¬ R.L y' → (∀ g : G, g • y' = y' → g = 1) → (∀ i, f i * (f' i)⁻¹ ∈ R.D) →
      (∀ i (k : ℕ) X, R.L X → R.d X y' (f' i ^ k • y') ≤ err) → ∃ b : G, ∀ i, b * f i * b⁻¹ = f' i by
    obtain ⟨δ, d1, d2, _⟩ := R.exists_tight y y'
    obtain ⟨b, hb⟩ := H (fun i => δ * f' i * δ⁻¹) (δ • y') d2 (fun h => hy' ((R.L_smul_iff _ y').mp h))
      (fun g hg => by
        have := free (δ⁻¹ * g * δ) (by rw [mul_smul, mul_smul, hg, inv_smul_smul])
        rw [mul_assoc, inv_mul_eq_one] at this
        calc g = g * δ * δ⁻¹ := by group
          _ = 1 := by rw [← this]; group)
      (fun i => by
        have a2 := R.D.mul_mem (R.D.mul_mem (hD i) (R.D_normal.conj_mem _ d1 (f' i))) (R.D.inv_mem d1)
        have e : f i * (δ * f' i * δ⁻¹)⁻¹ = f i * (f' i)⁻¹ * (f' i * δ * (f' i)⁻¹) * δ⁻¹ := by group
        rw [e]; exact a2)
      (fun i k Z hZ => by
        have e : (δ * f' i * δ⁻¹) ^ k • δ • y' = δ • (f' i ^ k • y') := by rw [conj_pow, mul_smul, mul_smul, inv_smul_smul]
        rw [e, R.d_pt δ hZ hy' (fun h => hy' ((R.L_smul_iff _ y').mp h))]; exact s' i k _ (R.L_smul _ _ hZ))
    refine ⟨δ⁻¹ * b, fun i => ?_⟩
    have := hb i
    calc δ⁻¹ * b * f i * (δ⁻¹ * b)⁻¹ = δ⁻¹ * (b * f i * b⁻¹) * δ := by group
      _ = f' i := by rw [this]; group
  clear hD s' free hy' f' y'
  intro f' y' ht hy' free hD s'
  have ny : ∀ g : G, ¬ R.L (g • y) := fun g h => hy ((R.L_smul_iff g y).mp h)
  have ny' : ∀ g : G, ¬ R.L (g • y') := fun g h => hy' ((R.L_smul_iff g y').mp h)
  by_cases hL : R.La y y' = ∅
  · refine ⟨1, fun i => ?_⟩
    rw [one_mul, inv_one, mul_one]
    have b1 : ∀ X, R.L X → R.d X y (f' i • y') < N := fun X hX => by
      have := R.d_tri X y y' (f' i • y')
      have := s' i 1 X hX; rw [pow_one] at this
      have := R.La_none hL hX (npt hX hy) (npt hX hy'); omega
    have b2 : ∀ X, R.L X → R.d X y (f i • y') < N := fun X hX => by
      have := R.d_tri X y (f i • y) (f i • y')
      have := s i 1 X hX; rw [pow_one] at this
      have hX' := R.L_smul (f i)⁻¹ X hX
      have := R.La_none hL hX' (npt hX' hy) (npt hX' hy')
      rw [← R.d_pt (f i) hX hy hy'] at this; omega
    have e1 : f i • y' = f' i • y' := by
      rcases R.only_turns (hD i) (by rw [mul_smul, inv_smul_smul]) (fun X hX _ _ => b1 X hX) (fun X hX _ _ => (b2 X hX).le) with h | h
      · exact h
      · exact absurd h.1 hy
    have := free ((f' i)⁻¹ * f i) (by rw [mul_smul, e1, inv_smul_smul])
    exact (inv_mul_eq_one.mp this).symm
  · obtain ⟨X, hX, hX0⟩ := R.La_first hL
    have dX := hX.2.2.2
    have hx' := ht X hX.1 hX.2.1 hX.2.2.1
    have t := (R.glue_tight hX.1 hX.2.1.symm hX.2.2.1.symm (by omega) hx').mp ht
    have c0 : N - err ≤ R.cd X y y' := by
      rw [R.cd_tight hX.1 t.1.symm t.2 hX.2.1.symm hX.2.2.1.symm, cn_small (by unfold d at hx'; exact hx')]
      unfold d at dX; exact dX
    have fix : ∀ i, ∃ δ ∈ R.D, (δ * f i) • X = X := fun i => by
      obtain ⟨m, hm, hm'⟩ := hfin i
      have cl : ∀ (V : O) (k : ℕ), R.L V → R.cd V y (f i ^ k • y) ≤ err := fun V k hV => R.cd_close hV hy (ny _) (fun Z hZ => s i k Z hZ)
      have cl' : ∀ (V : O) (k : ℕ), R.L V → R.cd V y' (f i ^ k • y') ≤ err := fun V k hV => by
        have h1 := R.cd_close hV hy' (ny' (f' i ^ k)) (fun Z hZ => s' i k Z hZ)
        have h2 : f i ^ k • y' = (f i ^ k * (f' i ^ k)⁻¹) • (f' i ^ k • y') := by rw [mul_smul, inv_smul_smul]
        rw [h2, R.cd_right hV (R.nq_pt hV (ny' _)) (R.pow_D (hD i) k)]; exact h1
      refine R.circle_fix (y := y) (y' := y') hX.1 hm hm' (fun k => R.nq_pt (R.L_smul _ _ hX.1) hy) (fun k => R.nq_pt (R.L_smul _ _ hX.1) hy')
        c0 (fun k => ?_) (fun k => by simpa using cl _ 1 (R.L_smul _ _ hX.1))
      have hV := R.L_smul (f i ^ k) X hX.1
      have h1 := R.cd_smul (f i ^ k) hX.1 (R.nq_pt hX.1 hy) (R.nq_pt hX.1 hy')
      have h2 := cl _ k hV
      have h3 := cl' _ k hV
      have h4 := R.cd_tri (f i ^ k • X) (f i ^ k • y) y (f i ^ k • y')
      have h5 := R.cd_tri (f i ^ k • X) y y' (f i ^ k • y')
      rw [R.cd_comm _ (f i ^ k • y) y] at h4
      omega
    have fX : ∀ i, f i • X = X := fun i => by
      obtain ⟨δ, d1, d2⟩ := fix i
      rcases R.only_turns (X := y) (R.D.inv_mem d1) (c := X) (c' := f i • X) (by rw [inv_smul_eq_iff, ← mul_smul]; exact d2.symm)
        (fun Z hZ z1 z2 => by have := R.La_none hX0 hZ z1 z2; omega)
        (fun Z hZ z1 z2 => by
          have a1 := R.d_tri Z y (f i • y) (f i • X)
          have a2 := s i 1 Z hZ; rw [pow_one] at a2
          have a3 := R.d_inv (f i) (X := Z) (a := y) (b := X) hZ (npt hZ (ny _)).symm z2.symm
          have hZ' := R.L_smul (f i)⁻¹ Z hZ
          have a4 := R.La_none hX0 hZ' (npt hZ' hy) (fun h => z2 (by rw [← h, smul_inv_smul]))
          omega) with h | h
      · exact h
      · exact absurd h.1 hy
    exact R.conj_line hh _ f f' X y' rfl hX.1 t.2 hy' free fX hD hfin hfin2 s'

end lifts

/-! Rotations -/
theorem cr_tr {X z : O} {u : G} (hX : R.L X) (hu : u • X = X) {j : ℤ} (hj : ∀ z, z ≠ X → R.p X (u • z) = R.p X z + 2 * j)
    (hz : R.Nq X z) : (2 * N : ℤ) ∣ R.cr X (u • z) - (R.cr X z + 2 * j) := by
  obtain ⟨δ, h1, h2, _⟩ := R.exists_tight X z
  have h3 := hz δ h1
  have e1 := R.cr_eq hX h1 h2 h3
  have e2 : u • δ • z = (u * δ * u⁻¹) • (u • z) := by simp [mul_smul]
  have t := h2.smul R u
  rw [hu] at t
  have h4 : u • δ • z ≠ X := fun h => h3 (by rw [← hu] at h; exact smul_left_cancel u h)
  have e3 := R.cr_eq (X := X) (z := u • z) hX (R.D_normal.conj_mem δ h1 u) (by rw [← e2]; exact t) (by rw [← e2]; exact h4)
  rw [← e2, hj _ h3] at e3
  have := dvd_sub e3 e1
  have e : R.cr X (u • z) - (R.p X (δ • z) + 2 * j) - (R.cr X z - R.p X (δ • z)) = R.cr X (u • z) - (R.cr X z + 2 * j) := by ring
  rwa [e] at this

/-- An element of finite order with a small orbit does not rotate any circle. -/
theorem no_rot_units {X y : O} {f u : G} (hX : R.L X) (hy : ¬ R.L y) (hfu : f * u⁻¹ ∈ R.D) (hu : u • X = X) {j : ℤ}
    (hj : ∀ z, z ≠ X → R.p X (u • z) = R.p X z + 2 * j) (s : ∀ (k : ℕ) Z, R.L Z → R.d Z y (f ^ k • y) ≤ err) : (N : ℤ) ∣ j := by
  have hN := R.lifts_lt
  have npt : ∀ g : G, ¬ R.L (g • y) := fun g h => hy ((R.L_smul_iff _ y).mp h)
  have h1 : ∀ k : ℕ, (2 * N : ℤ) ∣ R.cr X (u ^ k • y) - (R.cr X y + 2 * (k * j)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dvd_add (R.cr_tr hX hu hj (R.nq_pt hX (npt (u ^ k)))) ih
      rw [← mul_smul, ← pow_succ'] at this
      have e : R.cr X (u ^ (k + 1) • y) - (R.cr X (u ^ k • y) + 2 * j) + (R.cr X (u ^ k • y) - (R.cr X y + 2 * (k * j))) =
        R.cr X (u ^ (k + 1) • y) - (R.cr X y + 2 * ((k + 1 : ℕ) * j)) := by push_cast; ring
      rwa [e] at this
  have h2 : ∀ k : ℕ, cn N (2 * (k * j)) ≤ err := by
    intro k
    have a1 := R.cd_close hX hy (npt (f ^ k)) (s k)
    have e : f ^ k • y = (f ^ k * (u ^ k)⁻¹) • (u ^ k • y) := by rw [mul_smul, inv_smul_smul]
    rw [e, R.cd_right hX (R.nq_pt hX (npt _)) (R.pow_D hfu k), R.cd_comm] at a1
    unfold cd at a1
    have e2 : R.cr X (u ^ k • y) - R.cr X y - 2 * (k * j) = R.cr X (u ^ k • y) - (R.cr X y + 2 * (k * j)) := by ring
    have := h1 k; rw [← e2] at this
    rwa [cn_congr this] at a1
  by_contra hc
  obtain ⟨m, hm⟩ := cn_mem N (2 * j)
  have c1 := h2 1
  simp only [Nat.cast_one, one_mul] at c1
  set c := cn N (2 * j) with hcdef
  have c0 : c ≠ 0 := fun h0 => hc (by
    obtain ⟨t, ht⟩ := dvd2 (cn_zero.mp h0)
    exact ⟨t, by linarith⟩)
  have hk := Nat.div_add_mod err c
  have hk2 := Nat.mod_lt err (Nat.pos_of_ne_zero c0)
  have c2 := h2 (err / c + 1)
  have hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 2 * j = s * c + 2 * (N * m) := by
    rcases Int.natAbs_eq (2 * j - 2 * (N * m)) with h | h
    · exact ⟨1, Or.inl rfl, by rw [hm]; linarith⟩
    · exact ⟨-1, Or.inr rfl, by rw [hm]; linarith⟩
  obtain ⟨s, hs, hj2⟩ := hs
  set q := err / c + 1 with hq
  have b1 : q * c = c * (err / c) + c := by rw [hq]; ring
  have e3 : cn N (2 * (q * j)) = q * c := by
    have : cn N (2 * (q * j)) = cn N (s * (q * c : ℕ)) := by
      apply cn_congr
      refine ⟨q * m, ?_⟩
      have : 2 * ((q : ℤ) * j) = q * (2 * j) := by ring
      rw [this, hj2]; push_cast; ring
    rw [this]
    rcases hs with rfl | rfl
    · rw [one_mul, cn_small (by rw [Int.natAbs_natCast]; omega), Int.natAbs_natCast]
    · rw [neg_one_mul, cn_neg, cn_small (by rw [Int.natAbs_natCast]; omega), Int.natAbs_natCast]
  omega

/-- A rotation of a circle preserves no other circle. -/
theorem rot_uniq_units {X Y : O} {u δ : G} (hX : R.L X) (hu : u • X = X) {j : ℤ} (hj : ∀ z, z ≠ X → R.p X (u • z) = R.p X z + 2 * j)
    (hδ : δ ∈ R.D) (hY : (δ * u) • Y = Y) (h : R.Nq X Y) : (N : ℤ) ∣ j := by
  have h1 := R.cr_tr hX hu hj h
  have e : u • Y = δ⁻¹ • Y := by rw [mul_smul] at hY; rw [eq_inv_smul_iff]; exact hY
  rw [e] at h1
  have h2 := dvd_sub (R.cr_D hX h (R.D.inv_mem hδ)) h1
  have e2 : R.cr X (δ⁻¹ • Y) - R.cr X Y - (R.cr X (δ⁻¹ • Y) - (R.cr X Y + 2 * j)) = 2 * j := by ring
  rw [e2] at h2
  obtain ⟨t, ht⟩ := dvd2 h2
  exact ⟨t, by linarith⟩

/-! The preceding divisibility tests use a shift of twice an integer.
In quarter-laps a shift by `j` whole laps has that form with integer `2*j`. -/
section quarters
variable {n : ℕ} [RotParams τ θ err cut 4] (S : Rot G O (2 * n) τ θ err cut 4)

private theorem cancel_two {j : ℤ} (h : ((2 * n : ℕ) : ℤ) ∣ 2 * j) : (n : ℤ) ∣ j := by
  obtain ⟨k, hk⟩ := h
  push_cast at hk
  exact ⟨k, by linarith⟩

/-- A small orbit rules out a nontrivial shift in whole laps modulo `n`. -/
theorem no_rot {X y : O} {f u : G} (hX : S.L X) (hy : ¬ S.L y)
    (hfu : f * u⁻¹ ∈ S.D) (hu : u • X = X) {j : ℤ}
    (hj : ∀ z, z ≠ X → S.p X (u • z) = S.p X z + 4 * j)
    (s : ∀ (k : ℕ) Z, S.L Z → S.d Z y (f ^ k • y) ≤ err) : (n : ℤ) ∣ j :=
  cancel_two (S.no_rot_units hX hy hfu hu (j := 2 * j)
    (fun z hz => by rw [hj z hz]; ring) s)

/-- A shift preserving another circle is trivial modulo the exponent. -/
theorem rot_uniq {X Y : O} {u δ : G} (hX : S.L X) (hu : u • X = X) {j : ℤ}
    (hj : ∀ z, z ≠ X → S.p X (u • z) = S.p X z + 4 * j)
    (hδ : δ ∈ S.D) (hY : (δ * u) • Y = Y) (h : S.Nq X Y) : (n : ℤ) ∣ j :=
  cancel_two (S.rot_uniq_units hX hu (j := 2 * j)
    (fun z hz => by rw [hj z hz]; ring) hδ hY h)

end quarters
end Rot
end EB
