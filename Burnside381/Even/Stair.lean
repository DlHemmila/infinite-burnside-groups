import Burnside381.Even.Burn
import Mathlib.Tactic.LinearCombination

/-! Killing the top rotation of a finite group without moving a given subgroup (the staircase of Lysenok, as one recursion). -/
namespace EB
open DihedralGroup

theorem HomOn.cj {B B' : Type} [Group B] [Group B'] {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) {x y : B} (hx : x ∈ E) (hy : y ∈ E) :
    φ (x⁻¹ * y * x) = (φ x)⁻¹ * φ y * φ x := by
  rw [h _ (E.mul_mem (E.inv_mem hx) hy) _ hx, h _ (E.inv_mem hx) _ hy, h.inv hx]

theorem Di.r_zpow {n : ℕ} (i : ℤ) : (r 1 : DihedralGroup n) ^ i = r (i : ZMod n) := by
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · rw [zpow_natCast, Di.r_pow', mul_one]; norm_cast
  · rw [zpow_neg, zpow_natCast, Di.r_pow', mul_one, Di.inv_r']; push_cast; rfl
theorem Di.r_eq_one {n : ℕ} {i : ZMod n} : (r i : DihedralGroup n) = 1 ↔ i = 0 := by
  rw [one_def]; exact ⟨fun h => by injection h, fun h => by rw [h]⟩

theorem Di.sr_ne {n : ℕ} {i : ZMod n} : (sr i : DihedralGroup n) ≠ 1 := by rw [one_def]; exact fun h => by injection h

variable {B : Type} [Group B] {n : ℕ}

/-- A complete finite subgroup with its data. -/
structure Cg (b : Brn B n) where
  C : Subgroup B
  θ : B → DihedralGroup n
  r : ℕ
  cp : b.Cp C θ r

namespace Cg
variable {b : Brn B n} (P : Cg b)

theorem hom : HomOn P.C P.θ := b.cp_hom P.cp
def K : Subgroup B where
  carrier := {g | g ∈ P.C ∧ P.θ g = 1}
  mul_mem' := fun {x y} hx hy => ⟨P.C.mul_mem hx.1 hy.1, by rw [P.hom _ hx.1 _ hy.1, hx.2, hy.2, one_mul]⟩
  one_mem' := ⟨P.C.one_mem, P.hom.one⟩
  inv_mem' := fun {x} hx => ⟨P.C.inv_mem hx.1, by rw [P.hom.inv hx.1, hx.2, inv_one]⟩
def St (a : ZMod n) : Subgroup B where
  carrier := {g | g ∈ P.C ∧ (P.θ g = 1 ∨ P.θ g = .sr a)}
  mul_mem' := fun {x y} hx hy => ⟨P.C.mul_mem hx.1 hy.1, by
    rw [P.hom _ hx.1 _ hy.1]
    rcases hx.2 with h | h <;> rcases hy.2 with h' | h' <;> rw [h, h']
    · left; rw [one_mul]
    · right; rw [one_mul]
    · right; rw [mul_one]
    · left; rw [sr_mul_sr, sub_self]; rfl⟩
  one_mem' := ⟨P.C.one_mem, Or.inl P.hom.one⟩
  inv_mem' := fun {x} hx => ⟨P.C.inv_mem hx.1, by
    rw [P.hom.inv hx.1]; rcases hx.2 with h | h <;> rw [h]
    · left; rw [inv_one]
    · right; rfl⟩

theorem K_le (a : ZMod n) : P.K ≤ P.St a := fun _ h => ⟨h.1, Or.inl h.2⟩
theorem St_le (a : ZMod n) : P.St a ≤ P.C := fun _ h => h.1
theorem K_nor {x k : B} (hx : x ∈ P.C) (hk : k ∈ P.K) : x⁻¹ * k * x ∈ P.K :=
  ⟨P.C.mul_mem (P.C.mul_mem (P.C.inv_mem hx) hk.1) hx, by rw [P.hom.cj hx hk.1, hk.2]; group⟩
theorem top {g : B} (hg : g ∈ P.C) {i : ZMod n} (hi : i ≠ 0) (h : P.θ g = .r i) : b.rk g = P.r := (b.cp_top P.cp g hg).mpr ⟨i, hi, h⟩
theorem ex_top {g : B} (hg : g ∈ P.C) (h : b.rk g = P.r) : ∃ i, i ≠ 0 ∧ P.θ g = .r i := (b.cp_top P.cp g hg).mp h
theorem low {g : B} (hg : g ∈ P.C) (h : b.rk g ≠ P.r) : P.θ g = 1 ∨ ∃ j, P.θ g = .sr j := by
  cases h1 : P.θ g with
  | r i =>
    by_cases hi : i = 0
    · left; rw [hi]; rfl
    · exact absurd (P.top hg hi h1) h
  | sr j => exact Or.inr ⟨j, rfl⟩
theorem low_mul {x y : B} (hx : x ∈ P.C) (hy : y ∈ P.C) {i j : ZMod n} (h1 : P.θ x = .sr i) (h2 : P.θ y = .sr j) (h : b.rk (x * y) ≠ P.r) : i = j := by
  by_contra hc
  refine h (P.top (P.C.mul_mem hx hy) (i := j - i) (fun h0 => hc (sub_eq_zero.mp h0).symm) ?_)
  rw [P.hom _ hx _ hy, h1, h2, sr_mul_sr]
/-- A group without elements of maximal rank acts by at most one reflection. -/
theorem low_grp {F : Subgroup B} (hF : F ≤ P.C) (h : ∀ f ∈ F, b.rk f ≠ P.r) {f₀ : B} (h0 : f₀ ∈ F) {j : ZMod n} (hj : P.θ f₀ = .sr j) : F ≤ P.St j := by
  intro f hf
  refine ⟨hF hf, ?_⟩
  rcases P.low (hF hf) (h f hf) with h1 | ⟨i, h1⟩
  · exact Or.inl h1
  · right; rw [h1, P.low_mul (hF hf) (hF h0) h1 hj (h _ (F.mul_mem hf h0))]
theorem sq_low {g : B} (hg : g ∈ P.C) (h : P.θ g = 1 ∨ ∃ j, P.θ g = .sr j) : P.θ (g ^ 2) = 1 := by
  rw [P.hom.pow hg]; rcases h with h | ⟨j, h⟩ <;> rw [h]
  · exact one_pow _
  · exact Di.sr_sq j

noncomputable def c : B := (b.cp_base P.cp).choose
theorem c_mem : P.c ∈ P.C := (b.cp_base P.cp).choose_spec.1
theorem c_θ : P.θ P.c = .r 1 := (b.cp_base P.cp).choose_spec.2
theorem c_pow (k : ℕ) : P.θ (P.c ^ k) = .r (k : ZMod n) := by rw [P.hom.pow P.c_mem, P.c_θ, Di.r_pow', mul_one]
theorem expC {g : B} (hg : g ∈ P.C) : g ^ n = 1 := b.expF (b.cp_fin P.cp) hg
theorem lawC {x w : B} (hx : x ∈ P.C) (hw : w ∈ P.C) : Law n x w := b.law _ (b.cp_fin P.cp) x hx w hw
theorem ne_r {g : B} (hg : g ∈ P.C) (h : P.θ g = 1 ∨ ∃ j, P.θ g = .sr j) : b.rk g ≠ P.r := fun h1 => by
  obtain ⟨i, hi, h2⟩ := P.ex_top hg h1
  rcases h with h | ⟨j, h⟩ <;> rw [h] at h2
  · exact hi (Di.r_eq_one.mp h2.symm)
  · exact absurd h2 (by simp)
end Cg

theorem complete {b : Brn B n} (F : Subgroup B) (hF : Finite F) (h : F ≠ ⊥) : ∃ P : Cg b, F ≤ P.C ∧ ∃ f ∈ F, b.rk f = P.r := by
  obtain ⟨C, θ, r, h1, h2, h3⟩ := b.comp F hF h; exact ⟨⟨C, θ, r, h1⟩, h2, h3⟩

section stair
variable {b : Brn B n}

/-- Extension of normalizing elements along `φ`. -/
def EX (E K : Subgroup B) (φ : B → B) : Prop := ∀ H ≤ E, (∃ h ∈ H, h ∉ K) → ∀ e, (∀ h ∈ H, e⁻¹ * h * e ∈ H) → e ^ 2 ∈ H →
  ∃ e₁, e₁ ^ 2 = φ (e ^ 2) ∧ ∀ h ∈ H, e₁⁻¹ * φ h * e₁ = φ (e⁻¹ * h * e)

variable (P : Cg b) (a : ZMod n) (M : Subgroup B) (μ : ℕ)

def Obs (Q : Cg b) : Prop := M ≤ Q.C ∧ ∀ g ∈ P.St a, g ^ 2 ∈ Q.C ∧ Q.θ (g ^ 2) = 1
def Good (g : B) : Prop := ∃ Q : Cg b, Obs P a M Q ∧ μ < Q.r ∧ b.rk g = Q.r ∧ g ∈ Q.C ∧ ∀ m ∈ M, P.θ m = 1 → Q.θ m = 1

structure Stt (ψ : B → B) : Prop where
  hom : HomOn (P.St a) ψ
  fx : ∀ g ∈ P.C, P.θ g = .sr a → ψ g = g ∨ Good P a M μ g
  sq : ∀ g ∈ P.St a, ψ g ^ 2 = g ^ 2
  ex : EX (P.St a) P.K ψ

def Claim : Prop :=
  (∃ φ, HomOn P.C φ ∧ (∃ r' < P.r, ∀ g ∈ P.C, b.rk (φ g) ≤ r') ∧ Stt P a M μ φ) ∨
  (∃ Q, Obs P a M Q ∧ Q.r = μ ∧ ∀ g ∈ P.C, P.θ g = .sr a → g ∈ Q.C ∨ Good P a M μ g)

variable {P a M μ}

theorem Stt.congr {φ ψ : B → B} (h : Stt P a M μ ψ) (e : ∀ x ∈ P.St a, φ x = ψ x) : Stt P a M μ φ where
  hom x hx y hy := by rw [e _ ((P.St a).mul_mem hx hy), e x hx, e y hy, h.hom x hx y hy]
  fx g hg h1 := by rw [e g ⟨hg, Or.inr h1⟩]; exact h.fx g hg h1
  sq g hg := by rw [e g hg]; exact h.sq g hg
  ex H hH h0 x h1 h2 := by
    obtain ⟨e₁, e2, e3⟩ := h.ex H hH h0 x h1 h2
    exact ⟨e₁, by rw [e _ (hH h2)]; exact e2, fun k hk => by rw [e _ (hH hk), e _ (hH (h1 k hk))]; exact e3 k hk⟩

theorem Stt.fixM {ψ : B → B} (h : Stt P a M μ ψ) (hM : M ≤ P.St a) (hμ : ∀ m ∈ M, b.rk m ≤ μ) {f : B} (hf : f ∈ M) (hfa : P.θ f = .sr a) :
    ∀ m ∈ M, ψ m = m := by
  have one : ∀ m ∈ M, P.θ m = .sr a → ψ m = m := fun m hm h1 => by
    rcases h.fx m (hM hm).1 h1 with h2 | ⟨Q, _, h3, h4, _⟩
    · exact h2
    · have := hμ m hm; omega
  intro m hm
  rcases (hM hm).2 with h1 | h1
  · have h2 : P.θ (m * f) = .sr a := by rw [P.hom _ (hM hm).1 _ (hM hf).1, h1, hfa, one_mul]
    have h3 := one _ (M.mul_mem hm hf) h2
    rw [h.hom _ (hM hm) _ (hM hf), one f hf hfa] at h3; exact mul_right_cancel h3
  · exact one m hm h1

variable (h16 : 8 ∣ n) (h0 : 0 < n)
include h16 h0

/-- The case in which the map on the kernel reaches the full rank. -/
theorem stair3 {ψ : B → B} (h : Stt P a M μ ψ) {f g : B} (hf : f ∈ P.C) (hfa : P.θ f = .sr a) (hg : g ∈ P.C) (hga : P.θ g = .sr (a + 1))
    {Q : Cg b} (hQ : Q.r < P.r) (hψ : ∀ x ∈ P.St a, ψ x ∈ Q.C)
    (hg1 : ∃ g₁, g₁ ^ 2 = ψ (g ^ 2) ∧ ∀ k ∈ P.K, g₁⁻¹ * ψ k * g₁ = ψ (g⁻¹ * k * g)) (hk : ∃ k ∈ P.K, b.rk (ψ k) = Q.r) : Claim P a M μ := by
  left
  obtain ⟨g₁, g2, g3⟩ := hg1
  have hK := P.K_le a
  have hfS : f ∈ P.St a := ⟨hf, Or.inr hfa⟩
  have homK := h.hom.mono hK
  have g2K : g ^ 2 ∈ P.K := ⟨P.C.pow_mem hg 2, P.sq_low hg (Or.inr ⟨_, hga⟩)⟩
  have f2K : f ^ 2 ∈ P.K := ⟨P.C.pow_mem hf 2, P.sq_low hf (Or.inr ⟨_, hfa⟩)⟩
  obtain ⟨y, y1, y2, y3⟩ := b.ext2 Q.cp homK.im (by rintro _ ⟨k, hk, rfl⟩; exact hψ k (hK hk))
    (by obtain ⟨k, k1, k2⟩ := hk; exact ⟨_, ⟨k, k1, rfl⟩, k2⟩) g₁
    (by rintro _ ⟨k, hk, rfl⟩; rw [g3 k hk]; exact ⟨_, P.K_nor hg hk, rfl⟩) (by rw [g2]; exact ⟨_, g2K, rfl⟩)
  have hfg : f * g ∈ P.C := P.C.mul_mem hf hg
  have θc : ∀ i : ℤ, P.θ ((f * g) ^ i) = .r (i : ZMod n) := fun i => by
    rw [P.hom.zpow hfg, P.hom _ hf _ hg, hfa, hga, sr_mul_sr, add_sub_cancel_left, Di.r_zpow]
  obtain ⟨φ, p1, p2, p3, _, p4⟩ := ext_di (E := P.C) (K := P.K) (a := f) (b := g) (f := ψ) (a₁ := ψ f) (b₁ := y)
    (fun e he => by
      cases h1 : P.θ e with
      | r i =>
        obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
        refine ⟨z, (f * g) ^ (-z) * e, ⟨P.C.mul_mem (P.C.zpow_mem hfg _) he, ?_⟩, Or.inl (by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul])⟩
        rw [P.hom _ (P.C.zpow_mem hfg _) _ he, θc, h1, r_mul_r]; push_cast; rw [neg_add_cancel]; rfl
      | sr j =>
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective (a - j)
        refine ⟨z, f⁻¹ * (f * g) ^ (-z) * e, ⟨P.C.mul_mem (P.C.mul_mem (P.C.inv_mem hf) (P.C.zpow_mem hfg _)) he, ?_⟩, Or.inr (by group)⟩
        rw [P.hom _ (P.C.mul_mem (P.C.inv_mem hf) (P.C.zpow_mem hfg _)) _ he, P.hom _ (P.C.inv_mem hf) _ (P.C.zpow_mem hfg _), θc, h1, P.hom.inv hf, hfa,
          Di.inv_sr', sr_mul_r, sr_mul_sr]
        push_cast; rw [hz]; rw [show j - (a + -(a - j)) = 0 by ring]; rfl)
    homK (fun k hk => ⟨P.K_nor hf hk, h.hom.cj hfS (hK hk)⟩) (fun k hk => ⟨P.K_nor hg hk, by rw [← g3 k hk, y2 _ ⟨k, hk, rfl⟩]⟩)
    ⟨f2K, h.hom.pow hfS 2⟩ ⟨g2K, by rw [y3, g2]⟩
    (fun i hi => by
      have h1 := hi.2; rw [θc, Di.r_eq_one] at h1
      obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd i n).mp h1
      rw [zpow_mul, zpow_natCast, P.expC hfg, one_zpow, h.hom.one, zpow_mul, zpow_natCast, Q.expC (Q.C.mul_mem (hψ f hfS) y1), one_zpow])
    (fun i hi => by
      have h1 := hi.2; rw [P.hom _ (P.C.zpow_mem hfg _) _ hf, θc, hfa, r_mul_sr] at h1; exact Di.sr_ne h1)
  have agree : ∀ x ∈ P.St a, φ x = ψ x := by
    rintro x ⟨hx, h1 | h1⟩
    · exact p2 x ⟨hx, h1⟩ hx
    · have h2 : f⁻¹ * x ∈ P.K := ⟨P.C.mul_mem (P.C.inv_mem hf) hx, by rw [P.hom _ (P.C.inv_mem hf) _ hx, P.hom.inv hf, hfa, h1, inv_mul_cancel]⟩
      have e : x = f * (f⁻¹ * x) := by group
      rw [e, p1 _ hf _ h2.1, p2 _ h2 h2.1, p3 hf, h.hom _ hfS _ (hK h2)]
  refine ⟨φ, p1, ⟨Q.r, hQ, fun x hx => b.cp_le Q.cp _ ?_⟩, h.congr agree⟩
  obtain ⟨i, k, hk, ⟨_, h2⟩ | ⟨_, h2⟩⟩ := p4 x hx
  · rw [h2]; exact Q.C.mul_mem (Q.C.zpow_mem (Q.C.mul_mem (hψ f hfS) y1) i) (hψ k (hK hk))
  · rw [h2]; exact Q.C.mul_mem (Q.C.mul_mem (Q.C.zpow_mem (Q.C.mul_mem (hψ f hfS) y1) i) (hψ f hfS)) (hψ k (hK hk))

theorem half_of_two {d : ZMod n} (h1 : d + d = 0) (h2 : d ≠ 0) : d = ((n / 2 : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have hv := ZMod.val_lt d
  have h3 : ((d.val + d.val : ℕ) : ZMod n) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h1
  rw [ZMod.natCast_eq_zero_iff] at h3
  obtain ⟨k, hk⟩ := h3
  have h4 : d.val ≠ 0 := fun h => h2 ((ZMod.val_eq_zero d).mp h)
  have : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · exfalso; nlinarith
  subst this
  rw [← ZMod.natCast_zmod_val d]; congr 1; omega

theorem stair_loop (hM : M ≤ P.St a) (hμ : ∀ m ∈ M, b.rk m ≤ μ) (hμ' : ∃ m ∈ M, b.rk m = μ) {f g : B} (hf : f ∈ M) (hfa : P.θ f = .sr a)
    (hg : g ∈ P.C) (hga : P.θ g = .sr (a + 1))
    (IH : ∀ Q : Cg b, Q.r < P.r → ∀ a', M ≤ Q.St a' → (∃ m ∈ M, Q.θ m = .sr a') → μ < Q.r → Claim Q a' M μ) :
    ∀ (r₁ : ℕ) (Q : Cg b) (ψ : B → B), Q.r = r₁ → r₁ < P.r → Stt P a M μ ψ → (∀ x ∈ P.St a, ψ x ∈ Q.C) →
      (∃ g₁, g₁ ^ 2 = ψ (g ^ 2) ∧ ∀ k ∈ P.K, g₁⁻¹ * ψ k * g₁ = ψ (g⁻¹ * k * g)) → Claim P a M μ := by
  intro r₁
  induction r₁ using Nat.strong_induction_on with
  | _ r₁ ih =>
  intro Q ψ hr hr1 h hψ hg1
  subst hr
  have hfC := (hM hf).1
  have hfS := hM hf
  have hK := P.K_le a
  have fixM := h.fixM hM hμ hf hfa
  have f1 : f ≠ 1 := fun e => by rw [e, P.hom.one] at hfa; exact Di.sr_ne hfa.symm
  have hMQ : M ≤ Q.C := fun m hm => by have := hψ m (hM hm); rwa [fixM m hm] at this
  have stfin : Finite (P.St a) := by have := b.cp_fin P.cp; exact Set.Finite.to_subtype ((Set.toFinite (P.C : Set B)).subset (P.St_le a))
  by_cases c1 : ∃ x ∈ P.St a, b.rk (ψ x) = Q.r
  swap
  · -- a smaller complete group
    push_neg at c1
    obtain ⟨Q', q1, _, ⟨x, hx, rfl⟩, q2⟩ := complete (b := b) h.hom.im (h.hom.im_fin stfin) (fun e => f1 (by
      have : f ∈ h.hom.im := ⟨f, hfS, fixM f hf⟩
      rw [e] at this; exact Subgroup.mem_bot.mp this))
    have h1 := b.cp_le Q.cp _ (hψ x hx)
    have h2 := c1 x hx
    exact ih Q'.r (by omega) Q' ψ rfl (by omega) h (fun x hx => q1 ⟨x, hx, rfl⟩) hg1
  by_cases c2 : ∃ k ∈ P.K, b.rk (ψ k) = Q.r
  · exact stair3 h16 h0 h hfC hfa hg hga hr1 hψ hg1 c2
  push_neg at c2
  obtain ⟨g₀, g01, g02⟩ := c1
  have hg0a : P.θ g₀ = .sr a := g01.2.resolve_left (fun h1 => c2 g₀ ⟨g01.1, h1⟩ g02)
  -- squares
  have sqK : ∀ x ∈ P.St a, x ^ 2 ∈ P.K := fun x hx => ⟨P.C.pow_mem hx.1 2, P.sq_low hx.1 (hx.2.imp id (fun h => ⟨a, h⟩))⟩
  have hObs : Obs P a M Q := ⟨hMQ, fun x hx => by
    have e : ψ x ^ 2 = x ^ 2 := h.sq x hx
    have e1 : ψ (x ^ 2) = x ^ 2 := by rw [h.hom.pow hx, e]
    have m1 : x ^ 2 ∈ Q.C := by rw [← e]; exact Q.C.pow_mem (hψ x hx) 2
    refine ⟨m1, ?_⟩
    rcases Q.low m1 (by have := c2 _ (sqK x hx); rwa [e1] at this) with h1 | ⟨j, h1⟩
    · exact h1
    · exfalso
      rw [← e, Q.hom.pow (hψ x hx)] at h1
      cases h2 : Q.θ (ψ x) with
      | r i => rw [h2, Di.r_pow'] at h1; exact absurd h1 (by simp)
      | sr i => rw [h2, Di.sr_sq] at h1; exact Di.sr_ne h1.symm⟩
  obtain ⟨m₀, hm0, hm1⟩ := hμ'
  have hμQ : μ ≤ Q.r := by rw [← hm1]; exact b.cp_le Q.cp _ (hMQ hm0)
  by_cases c3 : μ = Q.r
  · right
    refine ⟨Q, hObs, c3.symm, fun x hx hxa => ?_⟩
    rcases h.fx x hx hxa with h1 | h1
    · left; have := hψ x ⟨hx, Or.inr hxa⟩; rwa [h1] at this
    · exact Or.inr h1
  have hμQ : μ < Q.r := by omega
  have Mlow : ∀ m ∈ M, b.rk m ≠ Q.r := fun m hm => by have := hμ m hm; omega
  -- the two reflections
  set k₀ := f⁻¹ * g₀ with hk0
  have k0K : k₀ ∈ P.K := ⟨P.C.mul_mem (P.C.inv_mem hfC) g01.1, by rw [P.hom _ (P.C.inv_mem hfC) _ g01.1, P.hom.inv hfC, hfa, hg0a, inv_mul_cancel]⟩
  have hψf := fixM f hf
  have e0 : ψ g₀ = f * ψ k₀ := by
    have : g₀ = f * k₀ := by rw [hk0]; group
    conv_lhs => rw [this, h.hom _ hfS _ (hK k0K), hψf]
  obtain ⟨i₀, i1, i2⟩ := Q.ex_top (hψ g₀ g01) g02
  have k0C := hψ k₀ (hK k0K)
  rw [e0, Q.hom _ (hMQ hf) _ k0C] at i2
  obtain ⟨a₁, hfa1⟩ : ∃ a₁, Q.θ f = .sr a₁ := by
    rcases Q.low (hMQ hf) (Mlow f hf) with h1 | h1
    · exfalso
      rw [h1, one_mul] at i2; exact c2 k₀ k0K (Q.top k0C i1 i2)
    · exact h1
  obtain ⟨b₁, hkb⟩ : ∃ b₁, Q.θ (ψ k₀) = .sr b₁ := by
    rcases Q.low k0C (c2 k₀ k0K) with h1 | h1
    · rw [h1, mul_one, hfa1] at i2; exact absurd i2 (by simp)
    · exact h1
  have hab : b₁ - a₁ ≠ 0 := by
    rw [hfa1, hkb, sr_mul_sr] at i2
    have : b₁ - a₁ = i₀ := by injection i2
    rw [this]; exact i1
  have hMS : M ≤ Q.St a₁ := Q.low_grp hMQ Mlow hf hfa1
  have homK := h.hom.mono hK
  have KS : ∀ k ∈ P.K, Q.θ (ψ k) = 1 ∨ Q.θ (ψ k) = .sr b₁ := fun k hk =>
    (Q.low_grp (F := homK.im) (by rintro _ ⟨k, hk, rfl⟩; exact hψ k (hK hk)) (by rintro _ ⟨k, hk, rfl⟩; exact c2 k hk) ⟨k₀, k0K, rfl⟩ hkb ⟨k, hk, rfl⟩).2
  have hd : b₁ - a₁ = ((n / 2 : ℕ) : ZMod n) := by
    refine half_of_two h16 h0 ?_ hab
    have h1 := KS _ (P.K_nor hfC k0K)
    rw [h.hom.cj hfS (hK k0K), hψf, Q.hom.cj (hMQ hf) k0C, hfa1, hkb, Di.inv_sr', sr_mul_sr, r_mul_sr] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 Di.sr_ne
    · have : a₁ - (b₁ - a₁) = b₁ := by injection h1
      linear_combination -this
  have h2n : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  have O1 : ∀ m ∈ M, P.θ m = 1 → Q.θ m = 1 := fun m hm h1 => by
    have h2 := KS m ⟨(hM hm).1, h1⟩
    rw [fixM m hm] at h2
    rcases h2 with h2 | h2
    · exact h2
    · rcases (hMS hm).2 with h3 | h3
      · exact h3
      · rw [h2] at h3; exfalso; apply hab; rw [sub_eq_zero]; injection h3
  -- the half-turn
  set t := Q.c ^ (n / 2) with ht
  have tC : t ∈ Q.C := Q.C.pow_mem Q.c_mem _
  have tθ : Q.θ t = .r ((n / 2 : ℕ) : ZMod n) := Q.c_pow _
  have tcen : ∀ x ∈ Q.C, t * x = x * t := fun x hx => (Q.lawC Q.c_mem hx).1
  have tt : t * t = 1 := by rw [ht, ← pow_add, show n / 2 + n / 2 = n by omega, Q.expC Q.c_mem]
  have four : ∀ x ∈ P.St a, (Q.θ (ψ x) = 1 ∨ Q.θ (ψ x) = .sr a₁) ∨ (Q.θ (ψ x) = .sr b₁ ∨ Q.θ (ψ x) = .r ((n / 2 : ℕ) : ZMod n)) := by
    rintro x ⟨hx, h1 | h1⟩
    · rcases KS x ⟨hx, h1⟩ with h2 | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inr (Or.inl h2)
    · have h2 : f⁻¹ * x ∈ P.K := ⟨P.C.mul_mem (P.C.inv_mem hfC) hx, by rw [P.hom _ (P.C.inv_mem hfC) _ hx, P.hom.inv hfC, hfa, h1, inv_mul_cancel]⟩
      have e : ψ x = f * ψ (f⁻¹ * x) := by
        have : x = f * (f⁻¹ * x) := by group
        conv_lhs => rw [this, h.hom _ hfS _ (hK h2), hψf]
      rw [e, Q.hom _ (hMQ hf) _ (hψ _ (hK h2)), hfa1]
      rcases KS _ h2 with h3 | h3 <;> rw [h3]
      · left; right; rw [mul_one]
      · right; right; rw [sr_mul_sr, hd]
  have conv : ∀ x ∈ P.St a, ∃ u ∈ Q.St a₁, u ^ 2 = x ^ 2 := by
    intro x hx
    rcases four x hx with h1 | h1
    · exact ⟨ψ x, ⟨hψ x hx, h1⟩, h.sq x hx⟩
    · refine ⟨t * ψ x, ⟨Q.C.mul_mem tC (hψ x hx), ?_⟩, ?_⟩
      · rw [Q.hom _ tC _ (hψ x hx), tθ]
        rcases h1 with h1 | h1 <;> rw [h1]
        · right; rw [r_mul_sr]; congr 1; rw [← hd]; ring
        · left; rw [r_mul_r, h2n]; rfl
      · rw [← h.sq x hx, pow_two, pow_two]
        calc t * ψ x * (t * ψ x) = t * (ψ x * t) * ψ x := by group
          _ = (t * t) * (ψ x * ψ x) := by rw [← tcen _ (hψ x hx)]; group
          _ = _ := by rw [tt, one_mul]
  have obsC : ∀ Q', Obs Q a₁ M Q' → Obs P a M Q' := fun Q' hQ' => ⟨hQ'.1, fun x hx => by
    obtain ⟨u, u1, u2⟩ := conv x hx; rw [← u2]; exact hQ'.2 u u1⟩
  have goodC : ∀ x, Good Q a₁ M μ x → Good P a M μ x := fun x ⟨Q', q1, q2, q3, q4, q5⟩ =>
    ⟨Q', obsC Q' q1, q2, q3, q4, fun m hm h1 => q5 m hm (O1 m hm h1)⟩
  -- elements that `ψ` fixes
  have elt : ∀ x ∈ P.C, P.θ x = .sr a → Good P a M μ x ∨ (ψ x = x ∧ x ∈ Q.C ∧ Q.θ x = .sr a₁) := by
    intro x hx hxa
    rcases h.fx x hx hxa with h1 | h1
    · have hxC : x ∈ Q.C := by have := hψ x ⟨hx, Or.inr hxa⟩; rwa [h1] at this
      by_cases h2 : b.rk x = Q.r
      · exact Or.inl ⟨Q, hObs, hμQ, h2, hxC, O1⟩
      · right; refine ⟨h1, hxC, ?_⟩
        -- `x = f * k` with `k` in the kernel
        have h3 : f⁻¹ * x ∈ P.K := ⟨P.C.mul_mem (P.C.inv_mem hfC) hx, by rw [P.hom _ (P.C.inv_mem hfC) _ hx, P.hom.inv hfC, hfa, hxa, inv_mul_cancel]⟩
        have e : x = f * ψ (f⁻¹ * x) := by rw [h.hom _ ((P.St a).inv_mem hfS) _ ⟨hx, Or.inr hxa⟩, h.hom.inv hfS, hψf, h1]; group
        have e2 := Q.hom _ (hMQ hf) _ (hψ _ (hK h3))
        rw [← e, hfa1] at e2
        rcases KS _ h3 with h4 | h4 <;> rw [h4] at e2
        · rw [e2, mul_one]
        · exfalso; rw [sr_mul_sr] at e2; exact h2 (Q.top hxC hab e2)
    · exact Or.inl h1
  rcases IH Q hr1 a₁ hMS ⟨f, hf, hfa1⟩ hμQ with ⟨φ, p1, ⟨r', p2, p3⟩, p4⟩ | ⟨Q', q1, q2, q3⟩
  swap
  · right
    refine ⟨Q', obsC Q' q1, q2, fun x hx hxa => ?_⟩
    rcases elt x hx hxa with h1 | ⟨_, h2, h3⟩
    · exact Or.inr h1
    · exact (q3 x h2 h3).imp id (goodC x)
  -- compose
  have new : Stt P a M μ (fun x => φ (ψ x)) := by
    refine ⟨fun x hx y hy => by rw [h.hom x hx y hy, p1 _ (hψ x hx) _ (hψ y hy)], fun x hx hxa => ?_, fun x hx => ?_, ?_⟩
    · rcases elt x hx hxa with h1 | ⟨h1, h2, h3⟩
      · exact Or.inr h1
      · simp only [h1]; exact (p4.fx x h2 h3).imp id (goodC x)
    · obtain ⟨u, u1, u2⟩ := conv x hx
      show φ (ψ x) ^ 2 = _
      rw [← p1.pow (hψ x hx), h.sq x hx, ← u2, p1.pow u1.1, p4.sq u u1]
    · intro H hH ⟨x₀, x1, x2⟩ e e1 e2
      obtain ⟨e', e3, e4⟩ := h.ex H hH ⟨x₀, x1, x2⟩ e e1 e2
      have homH := h.hom.mono hH
      have nor : ∀ y ∈ homH.im, e'⁻¹ * y * e' ∈ homH.im := by rintro _ ⟨y, hy, rfl⟩; rw [e4 y hy]; exact ⟨_, e1 y hy, rfl⟩
      have nor2 : e' ^ 2 ∈ homH.im := by rw [e3]; exact ⟨_, e2, rfl⟩
      have imC : homH.im ≤ Q.C := by rintro _ ⟨y, hy, rfl⟩; exact hψ y (hH hy)
      by_cases c5 : ∃ y ∈ homH.im, b.rk y = Q.r
      · obtain ⟨y, y1, y2, y3⟩ := b.ext2 Q.cp homH.im imC c5 e' nor nor2
        refine ⟨φ y, by rw [← p1.pow y1, y3, e3], fun x hx => ?_⟩
        show (φ y)⁻¹ * φ (ψ x) * φ y = φ (ψ (e⁻¹ * x * e))
        rw [← p1.cj y1 (hψ x (hH hx)), ← y2 _ ⟨x, hx, rfl⟩, e4 x hx]
      · push_neg at c5
        have hx0a : P.θ x₀ = .sr a := (hH x1).2.resolve_left (fun h => x2 ⟨(hH x1).1, h⟩)
        have key : ∀ x ∈ H, P.θ x = .sr a → Q.θ (ψ x) = .sr a₁ := fun x hx hxa => by
          have h3 : f⁻¹ * x ∈ P.K := ⟨P.C.mul_mem (P.C.inv_mem hfC) (hH hx).1, by rw [P.hom _ (P.C.inv_mem hfC) _ (hH hx).1, P.hom.inv hfC, hfa, hxa, inv_mul_cancel]⟩
          have e : ψ x = f * ψ (f⁻¹ * x) := by rw [h.hom _ ((P.St a).inv_mem hfS) _ (hH hx), h.hom.inv hfS, hψf]; group
          have e2 := Q.hom _ (hMQ hf) _ (hψ _ (hK h3))
          rw [← e, hfa1] at e2
          rcases KS _ h3 with h4 | h4 <;> rw [h4] at e2
          · rw [e2, mul_one]
          · exfalso; rw [sr_mul_sr] at e2; exact c5 _ ⟨x, hx, rfl⟩ (Q.top (hψ x (hH hx)) hab e2)
        have imS := Q.low_grp imC c5 ⟨x₀, x1, rfl⟩ (key x₀ x1 hx0a)
        obtain ⟨e₁, e5, e6⟩ := p4.ex homH.im imS ⟨ψ x₀, ⟨x₀, x1, rfl⟩, fun h => by
          have := h.2; rw [key x₀ x1 hx0a] at this; exact Di.sr_ne this⟩ e' nor nor2
        exact ⟨e₁, by rw [e5, e3], fun x hx => by rw [e6 _ ⟨x, hx, rfl⟩, e4 x hx]⟩
  obtain ⟨g₁, g2, g3⟩ := hg1
  -- the quarter-turn
  set q := Q.c ^ (n / 4) with hq
  have qC : q ∈ Q.C := Q.C.pow_mem Q.c_mem _
  have qθ : Q.θ q = .r ((n / 4 : ℕ) : ZMod n) := Q.c_pow _
  have q2 : ((n / 4 : ℕ) : ZMod n) + ((n / 4 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by rw [← Nat.cast_add]; congr 1; omega
  have kap : HomOn P.K (fun k => q⁻¹ * ψ k * q) := fun x hx y hy => by simp only; rw [homK x hx y hy]; group
  have g2K : g ^ 2 ∈ P.K := ⟨P.C.pow_mem hg 2, P.sq_low hg (Or.inr ⟨_, hga⟩)⟩
  have turn : ∀ k ∈ P.K, Q.θ (q⁻¹ * ψ k * q) = 1 ∨ Q.θ (q⁻¹ * ψ k * q) = .sr a₁ := fun k hk => by
    rw [Q.hom.cj qC (hψ k (hK hk)), qθ]
    rcases KS k hk with h1 | h1 <;> rw [h1]
    · left; group
    · right; rw [Di.inv_r', r_mul_sr, sr_mul_r]; congr 1; linear_combination q2 + hd + h2n
  obtain ⟨e₁, e2, e3⟩ := p4.ex kap.im (by
      rintro _ ⟨k, hk, rfl⟩; exact ⟨Q.C.mul_mem (Q.C.mul_mem (Q.C.inv_mem qC) (hψ k (hK hk))) qC, turn k hk⟩)
    ⟨_, ⟨k₀, k0K, rfl⟩, fun h1 => by
      have h2 := h1.2; simp only at h2
      rw [Q.hom.cj qC k0C, hkb, qθ, Di.inv_r', r_mul_sr, sr_mul_r] at h2; exact Di.sr_ne h2⟩ (q⁻¹ * g₁ * q)
    (by
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨g⁻¹ * k * g, P.K_nor hg hk, ?_⟩
      show q⁻¹ * ψ (g⁻¹ * k * g) * q = _; rw [← g3 k hk]; group)
    ⟨g ^ 2, g2K, by simp only; rw [← g2]; simp only [pow_two]; group⟩
  have im1 : ∀ x ∈ P.St a, b.rk (φ (ψ x)) ≤ r' := fun x hx => p3 _ (hψ x hx)
  obtain ⟨Q', q1, _, ⟨x, hx, rfl⟩, q2'⟩ := complete (b := b) new.hom.im (new.hom.im_fin stfin) (fun e => f1 (by
    have : f ∈ new.hom.im := ⟨f, hfS, new.fixM hM hμ hf hfa f hf⟩
    rw [e] at this; exact Subgroup.mem_bot.mp this))
  have h1 := im1 x hx
  refine ih Q'.r (by simp only at q2'; omega) Q' _ rfl (by simp only at q2'; omega) new (fun x hx => q1 ⟨x, hx, rfl⟩) ⟨φ q * e₁ * (φ q)⁻¹, ?_, fun k hk => ?_⟩
  · have e4 : (q⁻¹ * g₁ * q) ^ 2 = q⁻¹ * ψ (g ^ 2) * q := by rw [← g2]; simp only [pow_two]; group
    rw [conj_pow, e2, e4, p1.cj qC (hψ _ (hK g2K))]; group
  · have h2 := e3 _ ⟨k, hk, rfl⟩
    simp only at h2
    have e5 : (q⁻¹ * g₁ * q)⁻¹ * (q⁻¹ * ψ k * q) * (q⁻¹ * g₁ * q) = q⁻¹ * ψ (g⁻¹ * k * g) * q := by rw [← g3 k hk]; group
    rw [e5, p1.cj qC (hψ k (hK hk)), p1.cj qC (hψ _ (hK (P.K_nor hg hk)))] at h2
    show (φ q * e₁ * (φ q)⁻¹)⁻¹ * φ (ψ k) * (φ q * e₁ * (φ q)⁻¹) = φ (ψ (g⁻¹ * k * g))
    calc _ = φ q * (e₁⁻¹ * ((φ q)⁻¹ * φ (ψ k) * φ q) * e₁) * (φ q)⁻¹ := by group
      _ = _ := by rw [h2]; group

theorem stair (hμ : ∀ m ∈ M, b.rk m ≤ μ) (hμ' : ∃ m ∈ M, b.rk m = μ) : ∀ (r₀ : ℕ) (P : Cg b), P.r = r₀ → ∀ a, M ≤ P.St a → (∃ m ∈ M, P.θ m = .sr a) →
    μ < P.r → Claim P a M μ := by
  intro r₀
  induction r₀ using Nat.strong_induction_on with
  | _ r₀ IH =>
  rintro P rfl a hM ⟨f, hf, hfa⟩ hr
  have hfC := (hM hf).1
  have f1 : f ≠ 1 := fun e => by rw [e, P.hom.one] at hfa; exact Di.sr_ne hfa.symm
  have stfin : Finite (P.St a) := by have := b.cp_fin P.cp; exact Set.Finite.to_subtype ((Set.toFinite (P.C : Set B)).subset (P.St_le a))
  obtain ⟨Q, q1, x, hx, q2⟩ := complete (b := b) (P.St a) stfin (fun e => f1 (by have := hM hf; rw [e] at this; exact Subgroup.mem_bot.mp this))
  have h1 : Q.r < P.r := by
    have := b.cp_le P.cp x hx.1
    have := P.ne_r hx.1 (hx.2.imp id (fun h => ⟨a, h⟩)); omega
  refine stair_loop h16 h0 hM hμ hμ' hf hfa (g := f⁻¹ * P.c) (P.C.mul_mem (P.C.inv_mem hfC) P.c_mem) ?_
    (fun Q hQ a' h2 h3 h4 => IH Q.r hQ Q rfl a' h2 h3 h4) Q.r Q (fun x => x) rfl h1 ?_ (fun x hx => q1 hx) ⟨_, rfl, fun _ _ => rfl⟩
  · rw [P.hom _ (P.C.inv_mem hfC) _ P.c_mem, P.hom.inv hfC, hfa, P.c_θ, Di.inv_sr', sr_mul_r]
  · exact ⟨HomOn.id _, fun _ _ _ => Or.inl rfl, fun _ _ => rfl, fun H _ _ e _ _ => ⟨e, rfl, fun _ _ => rfl⟩⟩

end stair
end EB
