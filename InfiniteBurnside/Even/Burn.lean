import InfiniteBurnside.Even.Ext
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! The structure of finite subgroups that every stage inherits (Lysenok's Burnside structures). -/
namespace EB

/-- Three laws of dihedral groups. -/
def Law {B : Type} [Group B] (n : ℕ) (x w : B) : Prop :=
  x ^ (n / 2) * w = w * x ^ (n / 2) ∧
  (x ^ 3)⁻¹ * w * x ^ 3 = x⁻¹ * w * x * w⁻¹ * ((x ^ 2)⁻¹ * w * x ^ 2) ∧
  (x ^ 4)⁻¹ * w * x ^ 4 = (x ^ 2)⁻¹ * w * x ^ 2 * w⁻¹ * ((x ^ 2)⁻¹ * w * x ^ 2)

namespace Di
open DihedralGroup
variable {n : ℕ}

theorem r_pow' (i : ZMod n) (k : ℕ) : (r i : DihedralGroup n) ^ k = r ((k : ZMod n) * i) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ k ih => rw [pow_succ, ih, r_mul_r]; congr 1; push_cast; ring

theorem sr_sq (i : ZMod n) : (sr i : DihedralGroup n) ^ 2 = 1 := by
  rw [pow_two, sr_mul_sr, sub_self]; rfl

theorem sr_even (i : ZMod n) {k : ℕ} (hk : 2 ∣ k) : (sr i : DihedralGroup n) ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk; rw [pow_mul, sr_sq, one_pow]

theorem inv_r' (i : ZMod n) : (r i : DihedralGroup n)⁻¹ = r (-i) := rfl
theorem inv_sr' (i : ZMod n) : (sr i : DihedralGroup n)⁻¹ = sr i := rfl

theorem pow_n (hn : 2 ∣ n) (x : DihedralGroup n) : x ^ n = 1 := by
  cases x with
  | r i => rw [r_pow', ZMod.natCast_self, zero_mul]; rfl
  | sr i => exact sr_even i hn

theorem half (hn : 4 ∣ n) (x w : DihedralGroup n) : x ^ (n / 2) * w = w * x ^ (n / 2) := by
  cases x with
  | r i =>
    rw [r_pow']
    cases w with
    | r j => rw [r_mul_r, r_mul_r, add_comm]
    | sr j =>
      rw [r_mul_sr, sr_mul_r]; congr 1
      have h : ((n / 2 : ℕ) : ZMod n) * i + ((n / 2 : ℕ) : ZMod n) * i = 0 := by
        rw [← add_mul, ← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self, zero_mul]
      rw [sub_eq_iff_eq_add, add_assoc, h, add_zero]
  | sr i => rw [sr_even i (by omega), one_mul, mul_one]

theorem law (hn : 4 ∣ n) (x w : DihedralGroup n) : Law n x w := by
  refine ⟨half hn x w, ?_, ?_⟩
  · cases x with
    | r i =>
      cases w with
      | r j => simp only [r_pow', inv_r', r_mul_r]; congr 1; ring
      | sr j =>
        simp only [r_pow', inv_r', inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr]
        congr 1; push_cast; ring
    | sr i =>
      rw [pow_succ, sr_sq]
      group
  · cases x with
    | r i =>
      cases w with
      | r j => simp only [r_pow', inv_r', r_mul_r]; congr 1; ring
      | sr j =>
        simp only [r_pow', inv_r', inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr]
        congr 1; push_cast; ring
    | sr i =>
      rw [show 4 = 2 * 2 from rfl, pow_mul, sr_sq]
      simp

end Di

/-- Ranks and complete finite subgroups. `Cp C θ r` says that `C` is complete of rank `r` and acts through `θ` on its circle. -/
structure Brn (B : Type) [Group B] (n : ℕ) where
  L : ℕ
  rk : B → ℕ
  rk_le : ∀ x, rk x ≤ L
  rk_conj : ∀ g x, rk (g * x * g⁻¹) = rk x
  rk_zero : ∀ x, rk x = 0 ↔ x = 1
  Cp : Subgroup B → (B → DihedralGroup n) → ℕ → Prop
  cp_fin : ∀ {C θ r}, Cp C θ r → Finite C
  cp_hom : ∀ {C θ r}, Cp C θ r → HomOn C θ
  cp_base : ∀ {C θ r}, Cp C θ r → ∃ c ∈ C, θ c = .r 1
  cp_top : ∀ {C θ r}, Cp C θ r → ∀ g ∈ C, (rk g = r ↔ ∃ i, i ≠ 0 ∧ θ g = .r i)
  cp_le : ∀ {C θ r}, Cp C θ r → ∀ g ∈ C, rk g ≤ r
  comp : ∀ F : Subgroup B, Finite F → F ≠ ⊥ → ∃ C θ r, Cp C θ r ∧ F ≤ C ∧ ∃ f ∈ F, rk f = r
  ext : ∀ {C θ r}, Cp C θ r → ∀ F ≤ C, (∃ f ∈ F, rk f = r) → ∀ x, (∀ f ∈ F, x⁻¹ * f * x ∈ C) →
    ∃ y ∈ C, ∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y
  ext2 : ∀ {C θ r}, Cp C θ r → ∀ F ≤ C, (∃ f ∈ F, rk f = r) → ∀ x, (∀ f ∈ F, x⁻¹ * f * x ∈ F) → x ^ 2 ∈ F →
    ∃ y ∈ C, (∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y) ∧ y ^ 2 = x ^ 2
  cnj : ∀ {C θ r C' θ'}, Cp C θ r → Cp C' θ' r → ∀ F ≤ C, (∃ f ∈ F, rk f = r) → ∀ x, (∀ f ∈ F, x⁻¹ * f * x ∈ C') →
    ∃ t, (∀ f ∈ F, t⁻¹ * f * t = x⁻¹ * f * x) ∧ ∀ g, g ∈ C ↔ t⁻¹ * g * t ∈ C'
  exp : ∀ x : B, (∃ m : ℕ, 0 < m ∧ x ^ m = 1) → x ^ n = 1
  law : ∀ F : Subgroup B, Finite F → ∀ x ∈ F, ∀ w ∈ F, Law n x w
  sep : ∀ F : Subgroup B, Finite F → ∀ x ∈ F, x ≠ 1 → ∃ φ : B → DihedralGroup n, HomOn F φ ∧ φ x ≠ 1

theorem fin_ord {B : Type} [Group B] {F : Subgroup B} (hF : Finite F) {x : B} (hx : x ∈ F) : ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  have := isOfFinOrder_of_finite (⟨x, hx⟩ : F)
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.mp this
  exact ⟨m, hm, by have := congrArg Subtype.val h; simpa using this⟩

theorem zpowers_fin {B : Type} [Group B] {x : B} (h : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) : Finite (Subgroup.zpowers x) := by
  obtain ⟨m, hm, h⟩ := h
  refine Set.Finite.to_subtype (((Set.finite_Iio m).image (fun i : ℕ => x ^ i)).subset ?_)
  rintro _ ⟨k, rfl⟩
  have h0 : (0 : ℤ) < m := by omega
  refine ⟨(k % m).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos k h0; show _ < m; omega
  · show x ^ (k % m).toNat = x ^ k
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]
    conv_rhs => rw [← Int.emod_add_mul_ediv k m, zpow_add, zpow_mul, zpow_natCast, h, one_zpow, mul_one]

namespace Brn
variable {B : Type} [Group B] {n : ℕ} (b : Brn B n)
include b

/-- Relations in finite subgroups can be checked in dihedral groups. -/
theorem eq_of {F : Subgroup B} (hF : Finite F) {x y : B} (hx : x ∈ F) (hy : y ∈ F) (h : ∀ φ : B → DihedralGroup n, HomOn F φ → φ x = φ y) : x = y := by
  by_contra hc
  obtain ⟨φ, h1, h2⟩ := b.sep F hF (x * y⁻¹) (F.mul_mem hx (F.inv_mem hy)) (fun e => hc (mul_inv_eq_one.mp e))
  exact h2 (by rw [h1 _ hx _ (F.inv_mem hy), h1.inv hy, h φ h1, mul_inv_cancel])

theorem expF {F : Subgroup B} (hF : Finite F) {x : B} (hx : x ∈ F) : x ^ n = 1 := b.exp x (fin_ord hF hx)

/-- A finite group that realizes the normalizer of `F`. -/
theorem hull (F : Subgroup B) (hF : Finite F) : ∃ C : Subgroup B, Finite C ∧ F ≤ C ∧
    (∀ x, (∀ f ∈ F, x⁻¹ * f * x ∈ F) → ∃ y ∈ C, ∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y) ∧
    (∀ x, (∀ f ∈ F, x⁻¹ * f * x ∈ F) → x ^ 2 ∈ F → ∃ y ∈ C, (∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y) ∧ y ^ 2 = x ^ 2) := by
  by_cases h : F = ⊥
  · subst h
    refine ⟨⊥, inferInstance, le_rfl, fun x _ => ⟨1, Subgroup.one_mem _, fun f hf => ?_⟩, fun x _ hx => ⟨1, Subgroup.one_mem _, fun f hf => ?_, ?_⟩⟩
    · rw [Subgroup.mem_bot.mp hf]; group
    · rw [Subgroup.mem_bot.mp hf]; group
    · rw [Subgroup.mem_bot.mp hx, one_pow]
  · obtain ⟨C, θ, r, h1, h2, h3⟩ := b.comp F hF h
    exact ⟨C, b.cp_fin h1, h2, fun x hx => b.ext h1 F h2 h3 x (fun f hf => h2 (hx f hf)), fun x hx hx2 => b.ext2 h1 F h2 h3 x hx hx2⟩

end Brn
end EB
