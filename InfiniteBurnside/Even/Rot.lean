import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Rotations. All readings are integers and count half-laps; `N` half-laps are half a turn.
Only the properties (S), (W), (F) of readings are used. -/
namespace EB

structure Rot (G O : Type) [Group G] [MulAction G O] (N : ℕ) where
  L : O → Prop
  p : O → O → ℤ
  ρ : O → G
  L_smul : ∀ (g : G) (X : O), L X → L (g • X)
  eqv : ∀ (g : G) (X : O), L X → ∃ ε k : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ z, z ≠ X → p (g • X) (g • z) = ε * p X z + 2 * k
  ps : ∀ U X z, L U → L X → U ≠ X → z ≠ U → z ≠ X → 154 < (p U X - p U z).natAbs → p X z = p X U
  pw : ∀ U X z, L U → L X → U ≠ X → z ≠ U → z ≠ X → 62 < (p U X - p U z).natAbs →
    (p X U - p X z).natAbs ≤ 40
  pf : ∀ a b, {U | L U ∧ U ≠ a ∧ U ≠ b ∧ 154 < (p U a - p U b).natAbs}.Finite
  ρ_fix : ∀ X, L X → ρ X • X = X
  ρ_sh : ∀ X z, L X → z ≠ X → p X (ρ X • z) = p X z + 2 * N
  ρ_conj : ∀ (g : G) (X : O), L X → g * ρ X * g⁻¹ = ρ (g • X) ∨ g * ρ X * g⁻¹ = (ρ (g • X))⁻¹
  hN : 311 < N

namespace Rot
variable {G O : Type} [Group G] [MulAction G O] {N : ℕ} (R : Rot G O N)

def d (X a b : O) : ℕ := (R.p X a - R.p X b).natAbs
def H (X : O) : Subgroup G := Subgroup.zpowers (R.ρ X)

theorem d_comm (X a b : O) : R.d X a b = R.d X b a := by unfold d; omega
theorem d_tri (X a b c : O) : R.d X a c ≤ R.d X a b + R.d X b c := by unfold d; omega

theorem L_smul_iff (g : G) (X : O) : R.L (g • X) ↔ R.L X :=
  ⟨fun h => by simpa using R.L_smul g⁻¹ _ h, R.L_smul g X⟩

theorem d_smul (g : G) {X a b : O} (hX : R.L X) (ha : a ≠ X) (hb : b ≠ X) :
    R.d (g • X) (g • a) (g • b) = R.d X a b := by
  obtain ⟨ε, k, hε, h⟩ := R.eqv g X hX
  unfold d; rw [h a ha, h b hb]
  rcases hε with rfl | rfl <;> omega

theorem H_fix {X : O} (hX : R.L X) {r : G} (hr : r ∈ R.H X) : r • X = X := by
  have : R.ρ X ∈ MulAction.stabilizer G X := R.ρ_fix X hX
  exact (Subgroup.zpowers_le.mpr this) hr

theorem H_conj {X : O} (hX : R.L X) {r : G} (hr : r ∈ R.H X) (g : G) : g * r * g⁻¹ ∈ R.H (g • X) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
  rw [← conj_zpow]
  apply Subgroup.zpow_mem
  rcases R.ρ_conj g X hX with h | h <;> rw [h]
  · exact Subgroup.mem_zpowers _
  · exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)

theorem ne_smul {X z : O} (hX : R.L X) (hz : z ≠ X) {r : G} (hr : r ∈ R.H X) : r • z ≠ X := fun h => by
  apply hz; have := R.H_fix hX hr; rw [← this] at h; exact smul_left_cancel r h

theorem p_pow {X z : O} (hX : R.L X) (hz : z ≠ X) (k : ℤ) :
    R.p X (R.ρ X ^ k • z) = R.p X z + 2 * N * k := by
  have hn : ∀ k : ℕ, R.p X (R.ρ X ^ k • z) = R.p X z + 2 * N * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, R.ρ_sh X _ hX (R.ne_smul hX hz (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k)), ih]
      push_cast; ring
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]; exact hn n
  · have h2 : R.ρ X ^ (-(n : ℤ)) • z ≠ X := R.ne_smul hX hz (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
    have hn2 : ∀ k : ℕ, ∀ y, y ≠ X → R.p X (R.ρ X ^ k • y) = R.p X y + 2 * N * k := by
      intro k y hy
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, R.ρ_sh X _ hX (R.ne_smul hX hy (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k)), ih]
        push_cast; ring
    have := hn2 n _ h2
    rw [← mul_smul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_smul] at this
    rw [this]; ring

theorem p_H {X : O} (hX : R.L X) {r : G} (hr : r ∈ R.H X) : ∃ k : ℤ, r = R.ρ X ^ k ∧
    ∀ z, z ≠ X → R.p X (r • z) = R.p X z + 2 * (N * k) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
  exact ⟨k, rfl, fun z hz => by rw [R.p_pow hX hz k]; ring⟩

/-! Gluing -/
theorem glue_a {a b X Z : O} (hX : R.L X) (hZ : R.L Z) (hXZ : X ≠ Z) (haX : a ≠ X) (hbX : b ≠ X)
    (haZ : a ≠ Z) (hbZ : b ≠ Z) (h : 154 < R.d X a b) (h1 : 154 < R.d Z a X) : R.p Z b = R.p Z X := by
  have e1 := R.ps Z X a hZ hX hXZ.symm haZ haX (by unfold d at h1; omega)
  refine R.ps X Z b hX hZ hXZ hbX hbZ ?_
  unfold d at h; rw [e1] at h; exact h

theorem glue_b {a b X Z : O} (hX : R.L X) (hZ : R.L Z) (hXZ : X ≠ Z) (haX : a ≠ X) (hbX : b ≠ X)
    (haZ : a ≠ Z) (hbZ : b ≠ Z) (h : 154 < R.d X a b) (h1 : 154 < R.d Z X b) : R.p Z a = R.p Z X :=
  R.glue_a hX hZ hXZ hbX haX hbZ haZ (by rwa [d_comm]) (by rwa [d_comm])

theorem glue_c {a b X Z : O} (hX : R.L X) (hZ : R.L Z) (hXZ : X ≠ Z) (haX : a ≠ X) (hbX : b ≠ X)
    (haZ : a ≠ Z) (hbZ : b ≠ Z) (h : 154 < R.d X a b) (h1 : R.d Z a X ≤ 154) (h2 : R.d Z X b ≤ 154) :
    R.d Z a b ≤ 216 := by
  by_contra hc
  have h3 := R.d_tri Z a X b
  have e1 := R.pw Z X a hZ hX hXZ.symm haZ haX (by unfold d at *; omega)
  have e2 := R.pw Z X b hZ hX hXZ.symm hbZ hbX (by unfold d at *; omega)
  unfold d at *; omega

theorem glue_end {a b X : O} (hX : R.L X) (ha : R.L a) (haX : a ≠ X) (hbX : b ≠ X) (hab : b ≠ a)
    (h : 154 < R.d X a b) : R.p a b = R.p a X :=
  R.ps X a b hX ha haX.symm hbX hab (by unfold d at h; exact h)

/-- `X` comes before `Z` on the way from `a` to `b`. -/
def Bef (a b X Z : O) : Prop := R.p X Z = R.p X b ∧ R.p Z X = R.p Z a

theorem order {a b X Z : O} (hX : R.L X) (hZ : R.L Z) (hXZ : X ≠ Z) (haX : a ≠ X) (hbX : b ≠ X)
    (haZ : a ≠ Z) (hbZ : b ≠ Z) (h : 216 < R.d X a b) (h1 : 216 < R.d Z a b) :
    R.Bef a b X Z ∨ R.Bef a b Z X := by
  by_cases h2 : 154 < R.d Z X b
  · left
    have e := R.glue_b hX hZ hXZ haX hbX haZ hbZ (by omega) h2
    exact ⟨(R.ps Z X b hZ hX hXZ.symm hbZ hbX (by unfold d at h2; exact h2)).symm, e.symm⟩
  · by_cases h3 : 154 < R.d Z a X
    · right
      have e := R.glue_a hX hZ hXZ haX hbX haZ hbZ (by omega) h3
      exact ⟨e.symm, (R.ps Z X a hZ hX hXZ.symm haZ haX (by unfold d at h3; omega)).symm⟩
    · have := R.glue_c hX hZ hXZ haX hbX haZ hbZ (by omega) (by omega) (by omega)
      omega

/-! Energy -/
open Classical in
noncomputable def e (a b Y : O) : ℕ := if R.L Y ∧ Y ≠ a ∧ Y ≠ b then R.d Y a b - 216 else 0
noncomputable def E (a b : O) : ℕ := ∑ᶠ Y, R.e a b Y

theorem e_pos {a b Y : O} (h1 : R.L Y) (h2 : Y ≠ a) (h3 : Y ≠ b) : R.e a b Y = R.d Y a b - 216 := by
  unfold e; rw [if_pos ⟨h1, h2, h3⟩]
theorem e_neg {a b Y : O} (h : ¬ (R.L Y ∧ Y ≠ a ∧ Y ≠ b)) : R.e a b Y = 0 := by unfold e; rw [if_neg h]
theorem e_ne {a b Y : O} (h : R.e a b Y ≠ 0) : R.L Y ∧ Y ≠ a ∧ Y ≠ b ∧ 216 < R.d Y a b := by
  by_cases h1 : R.L Y ∧ Y ≠ a ∧ Y ≠ b
  · rw [R.e_pos h1.1 h1.2.1 h1.2.2] at h; exact ⟨h1.1, h1.2.1, h1.2.2, by omega⟩
  · exact absurd (R.e_neg h1) h

theorem e_fin (a b : O) : (Function.support (R.e a b)).Finite := by
  refine (R.pf a b).subset (fun Y hY => ?_)
  have := R.e_ne hY
  exact ⟨this.1, this.2.1, this.2.2.1, by have := this.2.2.2; unfold d at this; omega⟩

theorem E_comm (a b : O) : R.E a b = R.E b a := by
  unfold E; apply finsum_congr; intro Y
  by_cases h : R.L Y ∧ Y ≠ a ∧ Y ≠ b
  · rw [R.e_pos h.1 h.2.1 h.2.2, R.e_pos h.1 h.2.2 h.2.1, d_comm]
  · rw [R.e_neg h, R.e_neg (by tauto)]

theorem E_self (a : O) : R.E a a = 0 := by
  unfold E; rw [← finsum_zero (α := O)]; apply finsum_congr; intro Y
  by_contra h
  have := (R.e_ne h).2.2.2; unfold d at this; omega

theorem e_smul (g : G) (a b Y : O) : R.e (g • a) (g • b) (g • Y) = R.e a b Y := by
  by_cases h : R.L Y ∧ Y ≠ a ∧ Y ≠ b
  · have h1 : g • Y ≠ g • a := fun h' => h.2.1 (smul_left_cancel g h')
    have h2 : g • Y ≠ g • b := fun h' => h.2.2 (smul_left_cancel g h')
    rw [R.e_pos h.1 h.2.1 h.2.2, R.e_pos (R.L_smul g _ h.1) h1 h2, R.d_smul g h.1 h.2.1.symm h.2.2.symm]
  · rw [R.e_neg h, R.e_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨(R.L_smul_iff g Y).mp h1, fun h' => h2 (by rw [h']), fun h' => h3 (by rw [h'])⟩

theorem E_smul (g : G) (a b : O) : R.E (g • a) (g • b) = R.E a b := by
  unfold E
  rw [← finsum_comp_equiv (MulAction.toPerm g)]
  apply finsum_congr; intro Y; exact R.e_smul g a b Y

theorem E_split {a b X : O} (hX : R.L X) (haX : a ≠ X) (hbX : b ≠ X) (h : 154 < R.d X a b) :
    R.E a b = R.E a X + R.E X b + (R.d X a b - 216) := by
  classical
  have hab : b ≠ a := by rintro rfl; unfold d at h; omega
  have key : ∀ Y, R.e a b Y = (R.e a X Y + R.e X b Y) + (if Y = X then R.d X a b - 216 else 0) := by
    intro Y
    by_cases hY : R.L Y
    swap
    · rw [R.e_neg (by tauto), R.e_neg (by tauto), R.e_neg (by tauto), if_neg (by rintro rfl; exact hY hX)]
    by_cases h1 : Y = X
    · subst h1; rw [R.e_pos hY haX.symm hbX.symm, R.e_neg (by tauto), R.e_neg (by tauto), if_pos rfl]; omega
    rw [if_neg h1]
    by_cases h2 : Y = a
    · subst h2
      rw [R.e_neg (by tauto), R.e_neg (by tauto), R.e_pos hY haX hab.symm]
      have := R.glue_end hX hY haX hbX hab h
      unfold d; omega
    by_cases h3 : Y = b
    · subst h3
      rw [R.e_neg (by tauto), R.e_neg (a := X) (by tauto), R.e_pos hY hab hbX]
      have := R.glue_end hX hY hbX haX hab.symm (by rwa [d_comm])
      unfold d; omega
    rw [R.e_pos hY h2 h3, R.e_pos hY h2 h1, R.e_pos hY h1 h3]
    by_cases c1 : 154 < R.d Y a X
    · have := R.glue_a hX hY (Ne.symm h1) haX hbX (Ne.symm h2) (Ne.symm h3) h c1
      unfold d at *; omega
    by_cases c2 : 154 < R.d Y X b
    · have := R.glue_b hX hY (Ne.symm h1) haX hbX (Ne.symm h2) (Ne.symm h3) h c2
      unfold d at *; omega
    have := R.glue_c hX hY (Ne.symm h1) haX hbX (Ne.symm h2) (Ne.symm h3) h (by omega) (by omega)
    omega
  have f1 := R.e_fin a X
  have f2 := R.e_fin X b
  have f3 : (Function.support (fun Y => if Y = X then R.d X a b - 216 else 0)).Finite :=
    (Set.finite_singleton X).subset (fun Y hY => by
      by_contra h'; apply hY; simp only [Set.mem_singleton_iff] at h'; simp [h'])
  have h5 : ∑ᶠ Y, (if Y = X then R.d X a b - 216 else 0) = R.d X a b - 216 := by
    rw [finsum_eq_single _ X (fun Y hY => if_neg hY), if_pos rfl]
  unfold E
  rw [finsum_congr key, finsum_add_distrib ((f1.union f2).subset (Function.support_add _ _)) f3,
    finsum_add_distrib f1 f2, h5]

/-- The excess of `Y` when `(a,b)` is split at `X`, and the interval that contains it. -/
theorem excess {D A B lo hi : ℕ} (h : D ≤ A + B) (h1 : lo = 216 - B) (h2 : hi = min 216 A) :
    D - 216 ≤ (A - 216) + (B - 216) + (hi - lo) := by omega

theorem E_near {a b X : O} (haX : a ≠ X) (hbX : b ≠ X) (h : R.L X → R.d X a b ≤ 154) :
    R.E a b + R.e X b a + R.e a X b ≤ R.E a X + R.E X b + 216 := by
  classical
  by_cases hab : a = b
  · subst hab
    have e1 : R.e X a a = 0 := R.e_neg (by tauto)
    have e2 : R.e a X a = 0 := R.e_neg (by tauto)
    rw [E_self, e1, e2]; omega
  set lo : O → ℕ := fun Y => 216 - R.d Y X b with hlo
  set hi : O → ℕ := fun Y => min 216 (R.d Y a X) with hhi
  -- the finite set of all lines that matter
  set s : Finset O := ((R.e_fin a b).toFinset ∪ (R.e_fin a X).toFinset ∪ (R.e_fin X b).toFinset ∪ {a, b}) with hs
  have sum_eq : ∀ u v, (Function.support (R.e u v)) ⊆ s → R.E u v = ∑ Y ∈ s, R.e u v Y := fun u v h =>
    finsum_eq_sum_of_support_subset _ h
  have s1 := sum_eq a b (fun Y hY => by
    simp only [hs, Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl (Or.inl (Or.inl hY)))
  have s2 := sum_eq a X (fun Y hY => by
    simp only [hs, Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl (Or.inl (Or.inr hY)))
  have s3 := sum_eq X b (fun Y hY => by
    simp only [hs, Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl (Or.inr hY))
  set P : Finset O := s.filter (fun Y => R.L Y ∧ Y ≠ a ∧ Y ≠ b ∧ Y ≠ X ∧ 216 < R.d Y a b ∧ lo Y < hi Y) with hP
  have disj : ∀ Y ∈ P, ∀ Z ∈ P, Y ≠ Z → Disjoint (Finset.Ico (lo Y) (hi Y)) (Finset.Ico (lo Z) (hi Z)) := by
    have one : ∀ Y ∈ P, ∀ Z ∈ P, Y ≠ Z → R.Bef a b Y Z → hi Z ≤ lo Y := by
      intro Y hY Z hZ hYZ hb
      simp only [hP, Finset.mem_filter] at hY hZ
      obtain ⟨_, y1, y2, y3, y4, y5, y6⟩ := hY
      obtain ⟨_, z1, z2, z3, z4, z5, z6⟩ := hZ
      simp only [hlo, hhi] at y6 z6 ⊢
      have eb : R.d Y X b = R.d Y Z X := by unfold d; rw [hb.1]; omega
      have ea : R.d Z a X = R.d Z Y X := by unfold d; rw [hb.2]
      rw [ea] at z6 ⊢; rw [eb] at y6 ⊢
      have c1 : R.d Y Z X ≤ 154 := by
        by_contra hc
        have := R.ps Y Z X y1 z1 hYZ y4.symm z4.symm (by unfold d at hc; omega)
        unfold d at z6; omega
      have c2 : R.d Z Y X ≤ 154 := by
        by_contra hc
        have := R.ps Z Y X z1 y1 hYZ.symm z4.symm y4.symm (by unfold d at hc; omega)
        unfold d at y6; omega
      by_cases c3 : 62 < R.d Y Z X
      · have := R.pw Y Z X y1 z1 hYZ y4.symm z4.symm (by unfold d at c3; exact c3)
        unfold d at *; omega
      by_cases c4 : 62 < R.d Z Y X
      · have := R.pw Z Y X z1 y1 hYZ.symm z4.symm y4.symm (by unfold d at c4; exact c4)
        unfold d at *; omega
      omega
    intro Y hY Z hZ hYZ
    have hY' := hY; have hZ' := hZ
    simp only [hP, Finset.mem_filter] at hY' hZ'
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_Ico] at hx hx'
    rcases R.order hY'.2.1 hZ'.2.1 hYZ hY'.2.2.1.symm hY'.2.2.2.1.symm hZ'.2.2.1.symm hZ'.2.2.2.1.symm
      hY'.2.2.2.2.2.1 hZ'.2.2.2.2.2.1 with hb | hb
    · have := one Y hY Z hZ hYZ hb; omega
    · have := one Z hZ Y hY hYZ.symm hb; omega
  have total : ∑ Y ∈ P, (hi Y - lo Y) ≤ 216 := by
    have h1 : ∑ Y ∈ P, (hi Y - lo Y) = (P.biUnion (fun Y => Finset.Ico (lo Y) (hi Y))).card := by
      rw [Finset.card_biUnion disj]; simp
    rw [h1]
    have h2 : (P.biUnion (fun Y => Finset.Ico (lo Y) (hi Y))) ⊆ Finset.range 216 := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_Ico] at hx
      obtain ⟨Y, _, _, h3⟩ := hx
      simp only [hhi] at h3; simp only [Finset.mem_range]; omega
    simpa using Finset.card_le_card h2
  have key : ∀ Y ∈ s, R.e a b Y + ((if Y = a then R.e X b a else 0) + (if Y = b then R.e a X b else 0)) ≤
      (R.e a X Y + R.e X b Y) + (if Y ∈ P then hi Y - lo Y else 0) := by
    intro Y hYs
    by_cases hY : R.L Y
    swap
    · have n1 : R.e a b Y = 0 := R.e_neg (by tauto)
      have n2 : (if Y = a then R.e X b a else 0) = 0 := by
        by_cases h1 : Y = a
        · rw [if_pos h1]; subst h1; exact R.e_neg (by tauto)
        · rw [if_neg h1]
      have n3 : (if Y = b then R.e a X b else 0) = 0 := by
        by_cases h1 : Y = b
        · rw [if_pos h1]; subst h1; exact R.e_neg (by tauto)
        · rw [if_neg h1]
      omega
    by_cases h1 : Y = X
    · subst h1
      rw [if_neg haX.symm, if_neg hbX.symm, R.e_pos hY haX.symm hbX.symm]
      have := h hY; omega
    by_cases h2 : Y = a
    · subst h2
      rw [if_pos rfl, if_neg hab, R.e_neg (a := Y) (b := b) (by tauto)]; omega
    by_cases h3 : Y = b
    · subst h3
      rw [if_pos rfl, if_neg h2, R.e_neg (a := a) (b := Y) (by tauto)]; omega
    rw [if_neg h2, if_neg h3, R.e_pos hY h2 h3, R.e_pos hY h2 h1, R.e_pos hY h1 h3]
    have ht := R.d_tri Y a X b
    have := excess ht (lo := lo Y) (hi := hi Y) rfl rfl
    by_cases h4 : Y ∈ P
    · rw [if_pos h4]; omega
    · rw [if_neg h4]
      simp only [hP, Finset.mem_filter, not_and] at h4
      by_cases h5 : 216 < R.d Y a b
      · have := h4 hYs hY h2 h3 h1 h5; omega
      · omega
  have sum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← s1, ← s2, ← s3, Finset.sum_ite_eq' s a, Finset.sum_ite_eq' s b, if_pos (by simp [hs]), if_pos (by simp [hs]),
    Finset.sum_ite_mem, hP, Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ← hP] at sum
  omega

end Rot
end EB
