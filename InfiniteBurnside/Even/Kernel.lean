import InfiniteBurnside.Even.Rot
import InfiniteBurnside.Even.Peaks
import Mathlib.Tactic.Group

/-! Orbits, corners, tight pairs, and the kernel. -/
namespace EB
namespace Rot
open Relation
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

theorem mulN (N : ℕ) (k : ℤ) : (k = 0 ∧ (N : ℤ) * k = 0) ∨ (N : ℤ) ≤ N * k ∨ (N : ℤ) * k ≤ -N := by
  rcases lt_trichotomy k 0 with h | h | h
  · right; right; nlinarith
  · left; exact ⟨h, by rw [h]; ring⟩
  · right; left; nlinarith

theorem orb_dich {X : O} (hX : R.L X) {r : G} (hr : r ∈ R.H X) :
    r = 1 ∨ ∀ o c, c ≠ X → 2 * N ≤ R.d X o c + R.d X o (r • c) := by
  obtain ⟨k, hk, h⟩ := R.p_H hX hr
  rcases mulN N k with ⟨h1, _⟩ | h1
  · left; rw [hk, h1, zpow_zero]
  · right; intro o c hc; unfold d; rw [h c hc]; omega

theorem E_H {X c : O} (hX : R.L X) {r : G} (hr : r ∈ R.H X) : R.E X (r • c) = R.E X c := by
  have := R.E_smul r X c; rwa [R.H_fix hX hr] at this

theorem orb_lt {o c X : O} (hX : R.L X) (ho : o ≠ X) (hc : c ≠ X) {r : G} (hr : r ∈ R.H X)
    (h : R.d X o (r • c) < R.d X o c) : R.E o (r • c) < R.E o c := by
  have hN := R.gain_lt
  rcases R.orb_dich hX hr with rfl | h1
  · simp at h
  have h1 := h1 o c hc
  have hc' := R.ne_smul hX hc hr
  have e1 := R.E_split hX ho hc (by omega)
  have e2 := R.E_H (c := c) hX hr
  by_cases h2 : τ < R.d X o (r • c)
  · have e3 := R.E_split hX ho hc' h2; omega
  · have e3 := R.E_near ho hc' (fun _ => by omega); omega

theorem orb_eq {o c X : O} (hX : R.L X) (ho : o ≠ X) (hc : c ≠ X) {r : G} (hr : r ∈ R.H X)
    (h : R.d X o (r • c) = R.d X o c) : R.E o (r • c) = R.E o c := by
  have hN := R.two_strong_lt
  rcases R.orb_dich hX hr with rfl | h1
  · simp
  have h1 := h1 o c hc
  have hc' := R.ne_smul hX hc hr
  have e1 := R.E_split hX ho hc (by omega)
  have e2 := R.E_H (c := c) hX hr
  have e3 := R.E_split hX ho hc' (by omega); omega

theorem orb_iff {o c X : O} (hX : R.L X) (ho : o ≠ X) (hc : c ≠ X) {r : G} (hr : r ∈ R.H X) :
    R.E o (r • c) < R.E o c ↔ R.d X o (r • c) < R.d X o c := by
  refine ⟨fun h => ?_, R.orb_lt hX ho hc hr⟩
  by_contra h1
  rcases Nat.lt_or_ge (R.d X o c) (R.d X o (r • c)) with h2 | h2
  · have := R.orb_lt hX ho (R.ne_smul hX hc hr) (r := r⁻¹) (Subgroup.inv_mem _ hr) (by rwa [inv_smul_smul])
    rw [inv_smul_smul] at this; omega
  · have := R.orb_eq hX ho hc hr (by omega); omega

theorem orb_eq_iff {o c X : O} (hX : R.L X) (ho : o ≠ X) (hc : c ≠ X) {r : G} (hr : r ∈ R.H X)
    (h : R.E o (r • c) = R.E o c) : R.d X o (r • c) = R.d X o c := by
  by_contra h1
  rcases Nat.lt_or_ge (R.d X o c) (R.d X o (r • c)) with h2 | h2
  · have := R.orb_lt hX ho (R.ne_smul hX hc hr) (r := r⁻¹) (Subgroup.inv_mem _ hr) (by rwa [inv_smul_smul])
    rw [inv_smul_smul] at this; omega
  · have := R.orb_lt hX ho hc hr (by omega); omega

theorem orb_end {o c X : O} (hX : R.L X) (ho : o ≠ X) (hc : c ≠ X) (h : (τ + θ) < R.d X o c) :
    R.E o X < R.E o c := by
  have := R.E_split hX ho hc (by omega); omega

theorem orb_exists {o c X : O} (hX : R.L X) (hc : c ≠ X) : ∃ r ∈ R.H X, R.d X o (r • c) ≤ N := by
  have hN := R.hN
  set q : ℤ := (R.p X o - R.p X c + N) / (2 * N) with hq
  refine ⟨R.ρ X ^ q, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
  unfold d; rw [R.p_pow hX hc]
  have h1 := Int.emod_nonneg (R.p X o - R.p X c + N) (show (2 * N : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (R.p X o - R.p X c + N) (show (0 : ℤ) < 2 * N by omega)
  have h3 := Int.emod_add_mul_ediv (R.p X o - R.p X c + N) (2 * N)
  rw [← hq] at h3
  generalize 2 * (N : ℤ) * q = t at *
  omega

theorem corner {o c X Y : O} (hX : R.L X) (hY : R.L Y) (hoX : o ≠ X) (hcX : c ≠ X) (_hoY : o ≠ Y) (hcY : c ≠ Y)
    (hXY : X ≠ Y) (hx : N < R.d X o c) (hy : N < R.d Y o c) (hb : R.Bef o c X Y) {r s : G}
    (hr : r ∈ R.H X) (hs : s ∈ R.H Y) (hu : R.d X o (r • c) ≤ N) (hv : R.d Y o (s • c) ≤ N) :
    R.E o (r • s • c) < R.E o c := by
  have hN := R.gain_lt
  have rX := R.H_fix hX hr
  have hZ : R.L (r • Y) := R.L_smul r Y hY
  have XZ : X ≠ r • Y := fun h => hXY (by rw [← rX] at h; exact smul_left_cancel r h)
  have scY : s • c ≠ Y := R.ne_smul hY hcY hs
  have eZ : r • s • c ≠ r • Y := fun h => scY (smul_left_cancel r h)
  have E1 := R.E_split hX hoX hcX (by omega)
  by_cases eo : r • s • c = o
  · rw [eo, E_self]; omega
  by_cases eX : r • s • c = X
  · rw [eX]; exact R.orb_end hX hoX hcX (by omega)
  by_cases Zo : r • Y = o
  · have h1 : r • s • c = (r * s * r⁻¹) • (r • c) := by simp [mul_smul]
    have h2 := R.H_conj hY hs r
    rw [Zo] at h2
    rw [h1, R.E_H (by rw [← Zo]; exact hZ) h2]
    exact R.orb_lt hX hoX hcX hr (by omega)
  -- the general case
  have dY : R.d Y X c = R.d Y o c := by unfold d; rw [hb.2]
  have E2 := R.E_split hY hXY hcY (by omega : τ < R.d Y X c)
  obtain ⟨k, _, hk⟩ := R.p_H hX hr
  have du : R.d X o (r • Y) = R.d X o (r • c) := by
    unfold d; rw [hk _ hXY.symm, hk _ hcX, hb.1]
  have dv : R.d (r • Y) X (r • s • c) = R.d Y o (s • c) := by
    have := R.d_smul r hY hXY scY
    rw [rX] at this; rw [this]; unfold d; rw [hb.2]
  have E3 : R.E X (r • Y) = R.E X Y := R.E_H hX hr
  have E4 : R.E (r • Y) (r • s • c) = R.E Y c := by rw [E_smul, R.E_H hY hs]
  have x1 : 2 * N ≤ R.d X o c + R.d X o (r • c) := by
    rcases R.orb_dich hX hr with rfl | h1
    · rw [one_smul] at hu; omega
    · exact h1 o c hcX
  have y1 : 2 * N ≤ R.d Y o c + R.d Y o (s • c) := by
    rcases R.orb_dich hY hs with rfl | h1
    · rw [one_smul] at hv; omega
    · exact h1 o c hcY
  rw [← du] at hu x1; rw [← dv] at hv y1
  by_cases cu : τ < R.d X o (r • Y)
  · have e1 : R.p (r • Y) o = R.p (r • Y) X :=
      R.ps X (r • Y) o hX hZ XZ hoX (Ne.symm Zo) (by unfold d at cu; omega)
    have e2 : R.d (r • Y) o (r • s • c) = R.d (r • Y) X (r • s • c) := by unfold d; rw [e1]
    have e3 := R.E_split hX hoX XZ.symm cu
    by_cases cv : τ < R.d (r • Y) X (r • s • c)
    · have e4 := R.E_split hZ (Ne.symm Zo) eZ (by omega : τ < R.d (r • Y) o (r • s • c)); omega
    · have e4 := R.E_near (Ne.symm Zo) eZ (fun _ => by omega : R.L (r • Y) → R.d (r • Y) o (r • s • c) ≤ τ); omega
  by_cases cv : τ < R.d (r • Y) X (r • s • c)
  · have e1 := R.E_split hZ XZ eZ cv
    have e2 : R.p X (r • s • c) = R.p X (r • Y) :=
      R.ps (r • Y) X _ hZ hX XZ.symm eZ eX (by unfold d at cv; exact cv)
    have e3 : R.d X o (r • s • c) = R.d X o (r • Y) := by unfold d; rw [e2]
    have e4 := R.E_near hoX eX (fun _ => by omega : R.L X → R.d X o (r • s • c) ≤ τ)
    omega
  · have e1 := R.E_near XZ eZ (fun _ => by omega : R.L (r • Y) → R.d (r • Y) X (r • s • c) ≤ τ)
    rw [R.e_pos hX XZ (Ne.symm eX)] at e1
    have e2 := R.d_tri X o (r • Y) (r • s • c)
    by_cases cq : τ < R.d X o (r • s • c)
    · have e3 := R.E_split hX hoX eX cq; omega
    · have e3 := R.E_near hoX eX (fun _ => by omega : R.L X → R.d X o (r • s • c) ≤ τ); omega

/-! The graph of rotations -/
/-- One rotation. -/
def Stp (π π' : G) : Prop := ∃ X r, R.L X ∧ r ∈ R.H X ∧ π' = r * π

theorem Stp.symm {π π' : G} (h : R.Stp π π') : R.Stp π' π := by
  obtain ⟨X, r, h1, h2, h3⟩ := h
  exact ⟨X, r⁻¹, h1, Subgroup.inv_mem _ h2, by rw [h3]; group⟩

/-- All distances are at most half a turn. -/
def Tight (a b : O) : Prop := ∀ X, R.L X → X ≠ a → X ≠ b → R.d X a b ≤ N

theorem Tight.symm {a b : O} (h : R.Tight a b) : R.Tight b a := fun X h1 h2 h3 => by
  rw [d_comm]; exact h X h1 h3 h2

theorem Tight.smul {a b : O} (h : R.Tight a b) (g : G) : R.Tight (g • a) (g • b) := fun X h1 h2 h3 => by
  have e1 : g⁻¹ • X ≠ a := fun h' => h2 (by rw [← h', smul_inv_smul])
  have e2 : g⁻¹ • X ≠ b := fun h' => h3 (by rw [← h', smul_inv_smul])
  have := R.d_smul g (X := g⁻¹ • X) (a := a) (b := b) (R.L_smul _ _ h1) e1.symm e2.symm
  rw [smul_inv_smul] at this; rw [this]
  exact h _ (R.L_smul _ _ h1) e1 e2

theorem tight_self (a : O) : R.Tight a a := fun X _ _ _ => by unfold d; omega

theorem nolow_iff {o b : O} {π : G} :
    (∀ π', R.Stp π π' → R.E o (π • b) ≤ R.E o (π' • b)) ↔ R.Tight o (π • b) := by
  constructor
  · intro h X hX h1 h2
    by_contra hc
    obtain ⟨r, hr, h3⟩ := R.orb_exists (o := o) hX h2.symm
    have := R.orb_lt hX h1.symm h2.symm hr (by omega)
    have h4 := h (r * π) ⟨X, r, hX, hr, rfl⟩
    rw [mul_smul] at h4; omega
  · rintro h π' ⟨X, r, hX, hr, rfl⟩
    rw [mul_smul]
    by_cases h1 : X = o
    · subst h1; rw [R.E_H hX hr]
    by_cases h2 : X = π • b
    · rw [← h2, R.H_fix hX hr]
    by_contra hc
    have h3 := (R.orb_iff hX (Ne.symm h1) (Ne.symm h2) hr).mp (by omega)
    have h4 := h X hX h1 h2
    rcases R.orb_dich hX hr with rfl | h5
    · simp at h3
    · have := h5 o (π • b) (Ne.symm h2); omega

theorem condP (o b : O) : ∀ v u u' : G, R.Stp v u → R.Stp v u' → R.E o (u • b) < R.E o (v • b) →
    R.E o (u' • b) < R.E o (v • b) →
    ReflTransGen (Below R.Stp (fun π => R.E o (π • b)) (R.E o (v • b))) u u' := by
  -- first with least rotations
  have main : ∀ (v : G) X Y r s, R.L X → R.L Y → X ≠ Y → r ∈ R.H X → s ∈ R.H Y → o ≠ X → o ≠ Y →
      v • b ≠ X → v • b ≠ Y → N < R.d X o (v • b) → N < R.d Y o (v • b) → R.d X o (r • v • b) ≤ N →
      R.d Y o (s • v • b) ≤ N → R.Bef o (v • b) X Y →
      ReflTransGen (Below R.Stp (fun π => R.E o (π • b)) (R.E o (v • b))) (r * v) (s * v) := by
    intro v X Y r s hX hY hXY hr hs hoX hoY hcX hcY hx hy hu hv hb
    have c1 := R.corner hX hY hoX hcX hoY hcY hXY hx hy hb hr hs hu hv
    have c2 := R.orb_lt hX hoX hcX hr (by omega)
    have c3 := R.orb_lt hY hoY hcY hs (by omega)
    refine .tail (.single (b := r * (s * v)) ⟨⟨r • Y, r * s * r⁻¹, R.L_smul _ _ hY, R.H_conj hY hs r, by group⟩, ?_, ?_⟩)
      ⟨⟨X, r⁻¹, hX, Subgroup.inv_mem _ hr, by group⟩, ?_, ?_⟩
    · simpa [mul_smul] using c2
    · simpa [mul_smul] using c1
    · simpa [mul_smul] using c1
    · simpa [mul_smul] using c3
  rintro v u u' ⟨X, r, hX, hr, rfl⟩ ⟨Y, s, hY, hs, rfl⟩ h1 h2
  rw [mul_smul] at h1 h2
  have hoX : o ≠ X := by rintro rfl; rw [R.E_H hX hr] at h1; omega
  have hoY : o ≠ Y := by rintro rfl; rw [R.E_H hY hs] at h2; omega
  have hcX : v • b ≠ X := by rintro h; rw [h, R.H_fix hX hr] at h1; omega
  have hcY : v • b ≠ Y := by rintro h; rw [h, R.H_fix hY hs] at h2; omega
  by_cases hXY : X = Y
  · subst hXY
    exact .single ⟨⟨X, s * r⁻¹, hX, Subgroup.mul_mem _ hs (Subgroup.inv_mem _ hr), by group⟩,
      by simpa [mul_smul] using h1, by simpa [mul_smul] using h2⟩
  obtain ⟨r₀, hr₀, a1⟩ := R.orb_exists (o := o) hX hcX
  obtain ⟨s₀, hs₀, b1⟩ := R.orb_exists (o := o) hY hcY
  have big : ∀ Z t, R.L Z → t ∈ R.H Z → o ≠ Z → v • b ≠ Z → R.E o (t • v • b) < R.E o (v • b) →
      N < R.d Z o (v • b) := by
    intro Z t hZ ht hoZ hcZ h
    have h3 := (R.orb_iff hZ hoZ hcZ ht).mp h
    rcases R.orb_dich hZ ht with rfl | h5
    · simp at h3
    · have := h5 o _ hcZ; omega
  have hx := big X r hX hr hoX hcX h1
  have hy := big Y s hY hs hoY hcY h2
  have a2 := R.orb_lt hX hoX hcX hr₀ (by omega)
  have b2 := R.orb_lt hY hoY hcY hs₀ (by omega)
  have st1 : ReflTransGen (Below R.Stp (fun π => R.E o (π • b)) (R.E o (v • b))) (r * v) (r₀ * v) :=
    .single ⟨⟨X, r₀ * r⁻¹, hX, Subgroup.mul_mem _ hr₀ (Subgroup.inv_mem _ hr), by group⟩,
      by simpa [mul_smul] using h1, by simpa [mul_smul] using a2⟩
  have st2 : ReflTransGen (Below R.Stp (fun π => R.E o (π • b)) (R.E o (v • b))) (s₀ * v) (s * v) :=
    .single ⟨⟨Y, s * s₀⁻¹, hY, Subgroup.mul_mem _ hs (Subgroup.inv_mem _ hs₀), by group⟩,
      by simpa [mul_smul] using b2, by simpa [mul_smul] using h2⟩
  have hN := R.energy_lt
  refine (st1.trans ?_).trans st2
  rcases R.order hX hY hXY hoX hcX hoY hcY (by omega) (by omega) with hb | hb
  · exact main v X Y r₀ s₀ hX hY hXY hr₀ hs₀ hoX hoY hcX hcY hx hy a1 b1 hb
  · exact Below.symm' (fun _ _ h => Stp.symm R h)
      (main v Y X s₀ r₀ hY hX (Ne.symm hXY) hs₀ hr₀ hoY hoX hcY hcX hy hx b1 a1 hb)

theorem condF (o b : O) : ∀ v v' u : G, R.Stp v v' → R.E o (v • b) = R.E o (v' • b) → R.Stp v u →
    R.E o (u • b) < R.E o (v • b) → ∃ u', R.Stp v' u' ∧ R.E o (u' • b) < R.E o (v • b) ∧
    ReflTransGen (Below R.Stp (fun π => R.E o (π • b)) (R.E o (v • b))) u u' := by
  have hN := R.energy_lt
  rintro v v' u ⟨X, r, hX, hr, rfl⟩ h1 ⟨Y, s, hY, hs, rfl⟩ h2
  rw [mul_smul] at h1 h2
  by_cases hcX : v • b = X
  · have e1 : R.E o ((s * (r * v)) • b) = R.E o (s • v • b) := by
      rw [mul_smul, mul_smul, hcX, R.H_fix hX hr]
    exact ⟨s * (r * v), ⟨Y, s, hY, hs, rfl⟩, by rw [e1]; exact h2,
      .single ⟨⟨s • X, s * r * s⁻¹, R.L_smul _ _ hX, R.H_conj hX hr s, by group⟩,
        by simpa [mul_smul] using h2, by show R.E o _ < _; rw [e1]; exact h2⟩⟩
  by_cases hoX : o = X
  · subst hoX
    have e1 : R.E o ((r * (s * v)) • b) = R.E o (s • v • b) := by
      rw [mul_smul, R.E_H hX hr, mul_smul]
    exact ⟨r * (s * v), ⟨r • Y, r * s * r⁻¹, R.L_smul _ _ hY, R.H_conj hY hs r, by group⟩,
      by rw [e1]; exact h2, .single ⟨⟨o, r, hX, hr, rfl⟩,
        by simpa [mul_smul] using h2, by show R.E o _ < _; rw [e1]; exact h2⟩⟩
  have hd := R.orb_eq_iff hX hoX hcX hr h1.symm
  by_cases c1 : N < R.d X o (v • b)
  · obtain ⟨r₀, hr₀, a1⟩ := R.orb_exists (o := o) hX hcX
    have a2 := R.orb_lt hX hoX hcX hr₀ (by omega)
    refine ⟨r₀ * v, ⟨X, r₀ * r⁻¹, hX, Subgroup.mul_mem _ hr₀ (Subgroup.inv_mem _ hr), by group⟩,
      by rw [mul_smul]; exact a2, ?_⟩
    exact R.condP o b v _ _ ⟨Y, s, hY, hs, rfl⟩ ⟨X, r₀, hX, hr₀, rfl⟩ (by rw [mul_smul]; exact h2)
      (by rw [mul_smul]; exact a2)
  rcases R.orb_dich hX hr with rfl | h3
  · exact ⟨s * v, ⟨Y, s, hY, hs, by group⟩, by rw [mul_smul]; exact h2, .refl⟩
  have h3 := h3 o _ hcX
  have dN : R.d X o (r • v • b) = N := by omega
  have hoY : o ≠ Y := by rintro rfl; rw [R.E_H hY hs] at h2; omega
  have hcY : v • b ≠ Y := by rintro h; rw [h, R.H_fix hY hs] at h2; omega
  have h4 := (R.orb_iff hY hoY hcY hs).mp h2
  have hy : N < R.d Y o (v • b) := by
    rcases R.orb_dich hY hs with rfl | h5
    · simp at h4
    · have := h5 o _ hcY; omega
  have hXY : X ≠ Y := by rintro rfl; omega
  obtain ⟨s₀, hs₀, b1⟩ := R.orb_exists (o := o) hY hcY
  have b2 := R.orb_lt hY hoY hcY hs₀ (by omega)
  have st : ReflTransGen (Below R.Stp (fun π => R.E o (π • b)) (R.E o (v • b))) (s * v) (s₀ * v) :=
    .single ⟨⟨Y, s₀ * s⁻¹, hY, Subgroup.mul_mem _ hs₀ (Subgroup.inv_mem _ hs), by group⟩,
      by simpa [mul_smul] using h2, by simpa [mul_smul] using b2⟩
  have hrX := R.H_fix hX hr
  have hrcX := R.ne_smul hX hcX hr
  obtain ⟨k, _, hk⟩ := R.p_H hX hr
  obtain ⟨l, _, hl⟩ := R.p_H hY hs₀
  rcases R.order hX hY hXY hoX hcX hoY hcY (by omega) (by omega) with hb | hb
  · -- X before Y
    have hZ : R.L (r • Y) := R.L_smul r Y hY
    have XZ : X ≠ r • Y := fun h => hXY (by rw [← hrX] at h; exact smul_left_cancel r h)
    have e1 : R.d X o (r • Y) = N := by
      refine Eq.trans ?_ dN; unfold d; rw [hk _ hXY.symm, hk _ hcX, hb.1]
    have Zo : o ≠ r • Y := by intro h; rw [← h] at e1; unfold d at e1; omega
    have e2 := R.ps X (r • Y) o hX hZ XZ hoX Zo (by unfold d at e1; omega)
    have s0Y := R.ne_smul hY hcY hs₀
    have rcZ : r • v • b ≠ r • Y := fun h => hcY (smul_left_cancel r h)
    have e3 : R.d (r • Y) o (r • v • b) = R.d Y o (v • b) := by
      have := R.d_smul r hY hXY hcY
      rw [hrX] at this
      have e4 : R.d (r • Y) o (r • v • b) = R.d (r • Y) X (r • v • b) := by unfold d; rw [e2]
      rw [e4, this]; unfold d; rw [hb.2]
    have e5 : R.d (r • Y) o (r • s₀ • v • b) = R.d Y o (s₀ • v • b) := by
      have := R.d_smul r hY hXY s0Y
      rw [hrX] at this
      have e4 : R.d (r • Y) o (r • s₀ • v • b) = R.d (r • Y) X (r • s₀ • v • b) := by unfold d; rw [e2]
      rw [e4, this]; unfold d; rw [hb.2]
    have e6 : (r * s₀ * r⁻¹) • (r • v • b) = r • s₀ • v • b := by simp [mul_smul]
    have e7 := R.orb_lt hZ Zo rcZ (R.H_conj hY hs₀ r) (by rw [e6]; omega)
    rw [e6, ← h1] at e7
    refine ⟨r * (s₀ * v), ⟨r • Y, r * s₀ * r⁻¹, hZ, R.H_conj hY hs₀ r, by group⟩, by simpa [mul_smul] using e7,
      st.tail ⟨⟨X, r, hX, hr, rfl⟩, by simpa [mul_smul] using b2, by simpa [mul_smul] using e7⟩⟩
  · -- Y before X
    have e1 : R.d X Y (r • v • b) = N := by refine Eq.trans ?_ dN; unfold d; rw [hb.2]
    have rcY : r • v • b ≠ Y := by intro h; rw [h] at e1; unfold d at e1; omega
    have e2 := R.ps X Y (r • v • b) hX hY hXY hrcX rcY (by unfold d at e1; omega)
    have e3 : R.p Y (r • v • b) = R.p Y (v • b) := by rw [e2, hb.1]
    have e4 : R.d Y o (r • v • b) = R.d Y o (v • b) := by unfold d; rw [e3]
    have e5 : R.d Y o (s₀ • r • v • b) = R.d Y o (s₀ • v • b) := by unfold d; rw [hl _ rcY, hl _ hcY, e3]
    have e7 := R.orb_lt hY hoY rcY hs₀ (by omega)
    rw [← h1] at e7
    refine ⟨s₀ * (r * v), ⟨Y, s₀, hY, hs₀, rfl⟩, by simpa [mul_smul] using e7,
      st.tail ⟨⟨s₀ • X, s₀ * r * s₀⁻¹, R.L_smul _ _ hX, R.H_conj hX hr s₀, by group⟩,
        by simpa [mul_smul] using b2, by simpa [mul_smul] using e7⟩⟩

/-- The group generated by all full turns. -/
def D : Subgroup G := Subgroup.closure {r | ∃ X, R.L X ∧ r = R.ρ X}

theorem H_le_D {X : O} (hX : R.L X) : R.H X ≤ R.D :=
  Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨X, hX, rfl⟩)

theorem D_normal : R.D.Normal := by
  constructor
  intro x hx g
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    exact R.H_le_D (R.L_smul g X hX) (R.H_conj hX (Subgroup.mem_zpowers _) g)
  | one => simp
  | mul x y _ _ h1 h2 => have := R.D.mul_mem h1 h2; simpa [mul_assoc] using this
  | inv x _ h => have := R.D.inv_mem h; simpa [mul_assoc] using this

theorem D_path {δ : G} (h : δ ∈ R.D) : ∀ π, ReflTransGen R.Stp π (δ * π) := by
  have sym : ∀ {x y}, ReflTransGen R.Stp x y → ReflTransGen R.Stp y x := by
    intro x y H
    induction H with
    | refl => exact .refl
    | tail _ h2 ih => exact .head (Stp.symm R h2) ih
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    exact fun π => .single ⟨X, _, hX, Subgroup.mem_zpowers _, rfl⟩
  | one => intro π; rw [one_mul]
  | mul x y _ _ h1 h2 => intro π; rw [mul_assoc]; exact (h2 π).trans (h1 _)
  | inv x _ h => intro π; have := h (x⁻¹ * π); rw [mul_inv_cancel_left] at this; exact sym this

theorem level {o b : O} {δ : G} (h : δ ∈ R.D) (h1 : R.Tight o b) (h2 : R.Tight o (δ • b)) :
    ReflTransGen (Level R.Stp (fun π => R.E o (π • b))) 1 δ := by
  have := peaks (fun _ _ h => Stp.symm R h) (R.condP o b) (R.condF o b) (u := 1) (v := δ)
    (R.nolow_iff.mpr (by simpa using h1)) (R.nolow_iff.mpr h2) (by simpa using R.D_path h 1)
  exact this

/-- A tight pair of objects in one orbit of the kernel is trivial, and stabilizers are as small as possible. -/
theorem stab {b : O} {δ : G} (h : δ ∈ R.D) (h2 : R.Tight b (δ • b)) : δ = 1 ∨ (R.L b ∧ δ ∈ R.H b) := by
  have hN := R.energy_lt
  have H := R.level h (R.tight_self b) h2
  have : δ • b = b ∧ (δ = 1 ∨ (R.L b ∧ δ ∈ R.H b)) := by
    clear h h2
    induction H with
    | refl => exact ⟨one_smul _ _, Or.inl rfl⟩
    | @tail π π' _ h2 ih =>
      obtain ⟨⟨X, r, hX, hr, rfl⟩, h4, _⟩ := h2
      obtain ⟨i1, i2⟩ := ih
      simp only [mul_smul, i1, E_self] at h4
      by_cases hXb : X = b
      · subst hXb
        refine ⟨by rw [mul_smul, i1, R.H_fix hX hr], Or.inr ⟨hX, ?_⟩⟩
        rcases i2 with rfl | ⟨_, i3⟩
        · simpa using hr
        · exact Subgroup.mul_mem _ hr i3
      · rcases R.orb_dich hX hr with rfl | h5
        · simpa using ⟨i1, i2⟩
        · have h6 := h5 b b (Ne.symm hXb)
          have h7 : R.d X b b = 0 := by unfold d; omega
          have := R.E_split hX (Ne.symm hXb) (R.ne_smul hX (Ne.symm hXb) hr) (by omega)
          omega
  exact this.2

theorem exists_tight (o c : O) : ∃ δ ∈ R.D, R.Tight o (δ • c) ∧ R.E o (δ • c) ≤ R.E o c := by
  induction hE : R.E o c using Nat.strong_induction_on generalizing c with
  | _ m ih =>
  by_cases h : R.Tight o c
  · exact ⟨1, Subgroup.one_mem _, by simpa using h, by simp [hE]⟩
  · unfold Tight at h; push_neg at h
    obtain ⟨X, hX, h1, h2, h3⟩ := h
    obtain ⟨r, hr, h4⟩ := R.orb_exists (o := o) hX h2.symm
    have h5 := R.orb_lt hX h1.symm h2.symm hr (by omega)
    obtain ⟨δ, d1, d2, d3⟩ := ih _ (by omega) (r • c) rfl
    exact ⟨δ * r, Subgroup.mul_mem _ d1 (R.H_le_D hX hr), by rwa [mul_smul], by rw [mul_smul]; omega⟩

/-- Rotating `c` by a full turn about a tie, or about `o` itself. -/
def Flp (o c c' : O) : Prop := R.Tight o c ∧ ∃ X r, R.L X ∧ r ∈ R.H X ∧ c' = r • c ∧
  (X = o ∨ (X ≠ o ∧ X ≠ c ∧ R.d X o c = N ∧ R.d X o c' = N))

theorem flips {o b : O} {δ : G} (h : δ ∈ R.D) (h1 : R.Tight o b) (h2 : R.Tight o (δ • b)) :
    ReflTransGen (R.Flp o) b (δ • b) := by
  have H := R.level h h1 h2
  clear h h2
  induction H with
  | refl => rw [one_smul]
  | @tail π π' _ h2 ih =>
    obtain ⟨⟨X, r, hX, hr, rfl⟩, h4, h5⟩ := h2
    have ht := R.nolow_iff.mp h5
    simp only [mul_smul] at h4 ⊢
    by_cases hXo : X = o
    · exact ih.tail ⟨ht, X, r, hX, hr, rfl, Or.inl hXo⟩
    by_cases hXc : X = π • b
    · have := R.H_fix hX hr; rw [hXc] at this; rw [this]; exact ih
    rcases R.orb_dich hX hr with rfl | h6
    · simpa using ih
    have h6 := h6 o _ (Ne.symm hXc)
    have h7 := R.orb_eq_iff hX (Ne.symm hXo) (Ne.symm hXc) hr h4.symm
    have h8 := ht X hX hXo hXc
    exact ih.tail ⟨ht, X, r, hX, hr, rfl, Or.inr ⟨hXo, hXc, by omega, by omega⟩⟩

end Rot
end EB
