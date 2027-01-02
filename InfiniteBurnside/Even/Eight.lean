import InfiniteBurnside.Even.Stair

/-! Six conjugates for multiples of 8: the quarter-turn is only a square, and it changes an element by a product of squares. -/
namespace EB
open DihedralGroup

def com {B : Type} [Group B] (x y : B) : B := x⁻¹ * y⁻¹ * x * y

theorem com_mem {B : Type} [Group B] {E : Subgroup B} {x y : B} (h1 : x ^ 2 ∈ E) (h2 : (x * y⁻¹) ^ 2 ∈ E) (h3 : y ^ 2 ∈ E) : com x y ∈ E := by
  have e : com x y = (x ^ 2)⁻¹ * (x * y⁻¹) ^ 2 * y ^ 2 := by unfold com; simp only [pow_two]; group
  rw [e]; exact E.mul_mem (E.mul_mem (E.inv_mem h1) h2) h3

theorem com_hom {B B' : Type} [Group B] [Group B'] {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) {x y : B} (hx : x ∈ E) (hy : y ∈ E) :
    φ (com x y) = com (φ x) (φ y) := by
  unfold com
  rw [h _ (E.mul_mem (E.mul_mem (E.inv_mem hx) (E.inv_mem hy)) hx) _ hy, h _ (E.mul_mem (E.inv_mem hx) (E.inv_mem hy)) _ hx,
    h _ (E.inv_mem hx) _ (E.inv_mem hy), h.inv hx, h.inv hy]
theorem com_in {B : Type} [Group B] {E : Subgroup B} {x y : B} (hx : x ∈ E) (hy : y ∈ E) : com x y ∈ E :=
  E.mul_mem (E.mul_mem (E.mul_mem (E.inv_mem hx) (E.inv_mem hy)) hx) hy

namespace Di
variable {n : ℕ}

theorem nat0 (k : ℕ) (h : 4 * k = n) : (4 : ZMod n) * (k : ZMod n) = 0 := by
  have : ((4 * k : ℕ) : ZMod n) = 0 := by rw [h]; exact ZMod.natCast_self n
  push_cast at this; exact this

/-- Commutators with squares have small order. -/
theorem com_sq (h4 : 4 ∣ n) (u y : DihedralGroup n) : com u (y ^ 2) ^ (n / 4) = 1 := by
  have h := nat0 (n := n) (n / 4) (by omega)
  cases y with
  | sr k => rw [sr_sq]; simp [com]
  | r k =>
    rw [r_pow']
    cases u with
    | r i => simp only [com, inv_r', r_mul_r]; rw [show -i + -((2 : ℕ) * k : ZMod n) + i + (2 : ℕ) * k = 0 by ring, ← one_def, one_pow]
    | sr i =>
      simp only [com, inv_r', inv_sr', sr_mul_r, sr_mul_sr, r_mul_r, r_pow']
      rw [r_eq_one]; push_cast; linear_combination (k : ZMod n) * h

theorem com_com (h4 : 4 ∣ n) (u y z : DihedralGroup n) : com u (com y z) ^ (n / 4) = 1 := by
  have e : ∃ t : DihedralGroup n, com y z = t ^ 2 := by
    cases y with
    | r i => cases z with
      | r j => exact ⟨1, by simp only [com, inv_r', r_mul_r, one_pow]; rw [show -i + -j + i + j = 0 by ring]; rfl⟩
      | sr j => exact ⟨.r (-i), by simp only [com, inv_r', inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr, r_pow']; congr 1; push_cast; ring⟩
    | sr i => cases z with
      | r j => exact ⟨.r j, by simp only [com, inv_r', inv_sr', r_mul_r, sr_mul_r, sr_mul_sr, r_pow']; congr 1; push_cast; ring⟩
      | sr j => exact ⟨.r (j - i), by simp only [com, inv_sr', r_mul_sr, sr_mul_sr, r_mul_r, r_pow']; congr 1; push_cast; ring⟩
  obtain ⟨t, ht⟩ := e
  rw [ht]; exact com_sq h4 u t

/-- If `v` is conjugate to `u` times a central involution, the commutator of `u` and `v` has small order. -/
theorem com_near (h4 : 4 ∣ n) (u v y : DihedralGroup n) (h1 : (u⁻¹ * (y⁻¹ * v * y)) ^ 2 = 1) (h2 : u⁻¹ * (y⁻¹ * v * y) * u = u * (u⁻¹ * (y⁻¹ * v * y)))
    (h3 : u⁻¹ * (y⁻¹ * v * y) * v = v * (u⁻¹ * (y⁻¹ * v * y))) : com u v ^ (n / 4) = 1 := by
  have h := nat0 (n := n) (n / 4) (by omega)
  cases u with
  | r i => cases v with
    | r j => simp only [com, inv_r', r_mul_r]; rw [show -i + -j + i + j = 0 by ring, ← one_def, one_pow]
    | sr j =>
      have key : (2 : ZMod n) * i = 0 := by
        cases y <;> simp only [inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] at h2 <;>
          (have h5 : ∀ {a b : ZMod n}, (sr a : DihedralGroup n) = sr b → a = b := fun h => by injection h) <;> linear_combination (h5 h2)
      simp only [com, inv_r', inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr, r_pow']
      rw [r_eq_one]; linear_combination (-((n / 4 : ℕ) : ZMod n)) * key
  | sr i => cases v with
    | r j =>
      have key : (2 : ZMod n) * j = 0 := by
        cases y <;> simp only [inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] at h3 <;>
          (have h5 : ∀ {a b : ZMod n}, (sr a : DihedralGroup n) = sr b → a = b := fun h => by injection h) <;> linear_combination (h5 h3)
      simp only [com, inv_r', inv_sr', r_mul_r, sr_mul_r, sr_mul_sr, r_pow']
      rw [r_eq_one]; linear_combination ((n / 4 : ℕ) : ZMod n) * key
    | sr j =>
      simp only [com, inv_sr', r_mul_sr, sr_mul_sr, r_mul_r, r_pow']
      rw [r_eq_one]
      cases y with
      | r k =>
        simp only [inv_r', inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr, r_pow', r_eq_one] at h1
        push_cast at h1; linear_combination ((n / 4 : ℕ) : ZMod n) * h1 - k * h
      | sr k =>
        simp only [inv_sr', r_mul_sr, sr_mul_sr, r_pow', r_eq_one] at h1
        push_cast at h1; linear_combination (-((n / 4 : ℕ) : ZMod n)) * h1 + (k - i) * h

/-- The effect of a quarter-turn, for `n = 8 * m` with `m` odd. -/
theorem quarter (t : ℕ) (hn : 8 * (2 * t + 1) = n) (c a v : DihedralGroup n) (h : com a v ^ (2 * (2 * t + 1)) = 1) :
    a⁻¹ * ((c ^ (2 * t + 1)) ^ 2)⁻¹ * a * (c ^ (2 * t + 1)) ^ 2 =
      ((com a (v * (((c ^ (2 * t + 1)) ^ 2)⁻¹ * v⁻¹ * (c ^ (2 * t + 1))⁻¹ * v * c ^ (2 * t + 1))))⁻¹ *
        com (c ^ (2 * t + 1) * a * (c ^ (2 * t + 1))⁻¹) v) ^ (2 * t + 1) := by
  have h8 : (8 : ZMod n) * (2 * (t : ZMod n) + 1) = 0 := by
    have : ((8 * (2 * t + 1) : ℕ) : ZMod n) = 0 := by rw [hn]; exact ZMod.natCast_self n
    push_cast at this; exact this
  have inj : ∀ {a b : ZMod n}, (r a : DihedralGroup n) = r b → a = b := fun h => by injection h
  cases c with
  | sr k =>
    have e : (sr k : DihedralGroup n) ^ (2 * t + 1) = sr k := by rw [pow_succ, pow_mul, sr_sq, one_pow, one_mul]
    rw [e, sr_sq]
    cases a with
    | r i => cases v with
      | r j =>
        simp only [com, inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r_pow'] at h ⊢; congr 1; push_cast; ring
      | sr j =>
        simp only [com, inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r_pow'] at h ⊢
        have h := inj h
        congr 1; push_cast at h ⊢; first | linear_combination h | linear_combination -h | linear_combination 2 * h | linear_combination -2 * h
    | sr i => cases v with
      | r j =>
        simp only [com, inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r_pow'] at h ⊢
        have h := inj h
        congr 1; push_cast at h ⊢; first | linear_combination h | linear_combination -h | linear_combination 2 * h | linear_combination -2 * h
      | sr j =>
        simp only [com, inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r_pow'] at h ⊢
        have h := inj h
        congr 1; push_cast at h ⊢; linear_combination -h + (k - i) * h8
  | r k =>
    cases a with
    | r i => cases v <;> simp only [com, inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r_pow'] <;> congr 1 <;> push_cast <;> ring
    | sr i => cases v <;> simp only [com, inv_r', inv_sr', r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r_pow'] <;> congr 1 <;> push_cast <;>
        first | linear_combination (k * t) * h8 | linear_combination (-(k * t)) * h8 | (ring_nf; done) | linear_combination (k * (t + 1)) * h8 | linear_combination (-(k * (t + 1))) * h8
end Di

theorem com_near' {B : Type} [Group B] {n : ℕ} (b : Brn B n) (h4 : 4 ∣ n) {F : Subgroup B} (hF : Finite F) {u v y : B} (hu : u ∈ F) (hv : v ∈ F) (hy : y ∈ F)
    (h1 : (u⁻¹ * (y⁻¹ * v * y)) ^ 2 = 1) (h2 : u⁻¹ * (y⁻¹ * v * y) * u = u * (u⁻¹ * (y⁻¹ * v * y)))
    (h3 : u⁻¹ * (y⁻¹ * v * y) * v = v * (u⁻¹ * (y⁻¹ * v * y))) : com u v ^ (n / 4) = 1 := by
  refine b.eq_of hF (F.pow_mem (com_in hu hv) _) F.one_mem (fun φ h => ?_)
  have hg : u⁻¹ * (y⁻¹ * v * y) ∈ F := F.mul_mem (F.inv_mem hu) (F.mul_mem (F.mul_mem (F.inv_mem hy) hv) hy)
  have e : φ (u⁻¹ * (y⁻¹ * v * y)) = (φ u)⁻¹ * ((φ y)⁻¹ * φ v * φ y) := by
    rw [h _ (F.inv_mem hu) _ (F.mul_mem (F.mul_mem (F.inv_mem hy) hv) hy), h.cj hy hv, h.inv hu]
  have e1 := congrArg φ h1; have e2 := congrArg φ h2; have e3 := congrArg φ h3
  rw [h.pow hg, e, h.one] at e1
  rw [h _ hg _ hu, h _ hu _ hg, e] at e2
  rw [h _ hg _ hv, h _ hv _ hg, e] at e3
  rw [h.pow (com_in hu hv), com_hom h hu hv, h.one]; exact Di.com_near h4 _ _ _ e1 e2 e3

theorem com_small {B : Type} [Group B] {n : ℕ} (b : Brn B n) (h4 : 4 ∣ n) {F : Subgroup B} (hF : Finite F) {u v : B} (hu : u ∈ F)
    (hv : (∃ y ∈ F, v = y ^ 2) ∨ ∃ y ∈ F, ∃ z ∈ F, v = com y z) : com u v ^ (n / 4) = 1 := by
  have hvF : v ∈ F := by
    rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, z, hz, rfl⟩
    · exact F.pow_mem hy 2
    · exact com_in hy hz
  refine b.eq_of hF (F.pow_mem (com_in hu hvF) _) F.one_mem (fun φ h => ?_)
  rw [h.pow (com_in hu hvF), com_hom h hu hvF, h.one]
  rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, z, hz, rfl⟩
  · rw [h.pow hy]; exact Di.com_sq h4 _ _
  · rw [com_hom h hy hz]; exact Di.com_com h4 _ _ _

/-- The effect of the quarter-turn on a finite group: a central involution. -/
theorem quarter_cen {B : Type} [Group B] {n : ℕ} {b : Brn B n} (P : Cg b) (h8 : 8 ∣ n) {a : B} (ha : a ∈ P.C) :
    (a⁻¹ * ((P.c ^ (n / 4))⁻¹ * a * P.c ^ (n / 4))) ^ 2 = 1 ∧
    ∀ z ∈ P.C, a⁻¹ * ((P.c ^ (n / 4))⁻¹ * a * P.c ^ (n / 4)) * z = z * (a⁻¹ * ((P.c ^ (n / 4))⁻¹ * a * P.c ^ (n / 4))) := by
  have hF := b.cp_fin P.cp
  have qC : P.c ^ (n / 4) ∈ P.C := P.C.pow_mem P.c_mem _
  have gC : a⁻¹ * ((P.c ^ (n / 4))⁻¹ * a * P.c ^ (n / 4)) ∈ P.C := P.C.mul_mem (P.C.inv_mem ha) (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem qC) ha) qC)
  -- in every dihedral group the effect is trivial or the half-turn
  have key : ∀ φ : B → DihedralGroup n, HomOn P.C φ → ∃ t : ZMod n, 2 * t = 0 ∧ φ (a⁻¹ * ((P.c ^ (n / 4))⁻¹ * a * P.c ^ (n / 4))) = r t := by
    intro φ h
    rw [h _ (P.C.inv_mem ha) _ (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem qC) ha) qC), h.cj qC ha, h.inv ha, h.pow P.c_mem]
    have h1 := Di.nat0 (n := n) (n / 4) (by omega)
    cases φ P.c with
    | sr k => exact ⟨0, by ring, by rw [Di.sr_even k (by omega)]; rw [inv_one, one_mul, mul_one, inv_mul_cancel]; rfl⟩
    | r k =>
      rw [Di.r_pow']
      cases φ a with
      | r i => exact ⟨0, by ring, by simp only [Di.inv_r', r_mul_r]; congr 1; ring⟩
      | sr i => exact ⟨2 * ((n / 4 : ℕ) * k), by linear_combination k * h1, by simp only [Di.inv_r', Di.inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr]; congr 1; ring⟩
  refine ⟨b.eq_of hF (P.C.pow_mem gC 2) P.C.one_mem (fun φ h => ?_), fun z hz => b.eq_of hF (P.C.mul_mem gC hz) (P.C.mul_mem hz gC) (fun φ h => ?_)⟩
  · obtain ⟨t, t1, t2⟩ := key φ h
    rw [h.pow gC, t2, Di.r_pow', h.one, Di.r_eq_one]; push_cast; exact t1
  · obtain ⟨t, t1, t2⟩ := key φ h
    rw [h _ gC _ hz, h _ hz _ gC, t2]
    cases φ z with
    | r i => rw [r_mul_r, r_mul_r, add_comm]
    | sr i => rw [r_mul_sr, sr_mul_r]; congr 1; linear_combination -t1

/-- The quarter-turn preserves an element that acts trivially on the circle of an obstacle, if it has a partner. -/
theorem eighth {B : Type} [Group B] {n : ℕ} {b : Brn B n} (h8 : 8 ∣ n) (h0 : 0 < n) {P : Cg b} {a : ZMod n} {E : Subgroup B}
    (hE : ∀ g ∈ P.St a, g ^ 2 ∈ E) {k v : B} (hk : k ∈ P.K) (hv : v ∈ P.C) (hva : P.θ v = .sr a) (hc : com k v ^ (n / 4) = 1) (k1 : k ∈ E) :
    (P.c ^ (n / 4))⁻¹ * k * P.c ^ (n / 4) ∈ E := by
  have hF := b.cp_fin P.cp
  obtain ⟨m, hm⟩ := h8
  rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
  · -- a fourth power
    set y := P.c ^ t with hy
    have yC : y ∈ P.C := P.C.pow_mem P.c_mem _
    have e : P.c ^ (n / 4) = y ^ 4 := by rw [hy, ← pow_mul]; congr 1; omega
    have l := (P.lawC yC hk.1).2.2
    have d2 := hE _ (P.K_le a (P.K.mul_mem (P.K_nor (P.C.pow_mem yC 2) hk) (P.K.inv_mem hk)))
    have e2 : (y ^ 4)⁻¹ * k * y ^ 4 = ((y ^ 2)⁻¹ * k * y ^ 2 * k⁻¹) ^ 2 * k := by
      rw [l, pow_two ((y ^ 2)⁻¹ * k * y ^ 2 * k⁻¹)]; group
    rw [e, e2]; exact E.mul_mem d2 k1
  · -- `n / 8` is odd
    have hn : 8 * (2 * t + 1) = n := by omega
    set S := P.c ^ (2 * t + 1) with hS
    have SC : S ∈ P.C := P.C.pow_mem P.c_mem _
    have e : P.c ^ (n / 4) = S ^ 2 := by rw [hS, ← pow_mul]; congr 1; omega
    set κ := (S ^ 2)⁻¹ * v⁻¹ * S⁻¹ * v * S with hκ
    have S2C := P.C.pow_mem SC 2
    have κC : κ ∈ P.C := P.C.mul_mem (P.C.mul_mem (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem S2C) (P.C.inv_mem hv)) (P.C.inv_mem SC)) hv) SC
    have Sθ : P.θ S = .r ((2 * t + 1 : ℕ) : ZMod n) := P.c_pow _
    have κK : κ ∈ P.K := by
      refine ⟨κC, ?_⟩
      have e1 : κ = (S ^ 2)⁻¹ * (v⁻¹ * S⁻¹ * v) * S := by rw [hκ]; group
      have i1 := P.C.inv_mem SC
      rw [e1, P.hom _ (P.C.mul_mem (P.C.inv_mem S2C) (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem hv) i1) hv)) _ SC,
        P.hom _ (P.C.inv_mem S2C) _ (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem hv) i1) hv), P.hom.cj hv i1, P.hom.inv S2C, P.hom.pow SC, P.hom.inv SC, Sθ, hva,
        Di.r_pow']
      simp only [Di.inv_r', Di.inv_sr', r_mul_sr, sr_mul_r, sr_mul_sr, r_mul_r, Di.r_eq_one]; push_cast; ring
    have kSC := hk.1
    have a'K : S * k * S⁻¹ ∈ P.K := by have := P.K_nor (P.C.inv_mem SC) hk; rwa [inv_inv] at this
    have vκ : v * κ ∈ P.St a := ⟨P.C.mul_mem hv κC, Or.inr (by rw [P.hom _ hv _ κC, hva, κK.2, mul_one])⟩
    have vS : v ∈ P.St a := ⟨hv, Or.inr hva⟩
    have cE : ∀ x ∈ P.K, ∀ y ∈ P.St a, com x y ∈ E := fun x hx y hy =>
      com_mem (hE x (P.K_le a hx)) (hE _ ((P.St a).mul_mem (P.K_le a hx) ((P.St a).inv_mem hy))) (hE y hy)
    have eq : k⁻¹ * (S ^ 2)⁻¹ * k * S ^ 2 = ((com k (v * κ))⁻¹ * com (S * k * S⁻¹) v) ^ (2 * t + 1) := by
      have c1 := com_in kSC (P.C.mul_mem hv κC)
      have c2 := com_in a'K.1 hv
      refine b.eq_of hF (P.C.mul_mem (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem kSC) (P.C.inv_mem S2C)) kSC) S2C) (P.C.pow_mem (P.C.mul_mem (P.C.inv_mem c1) c2) _) (fun φ h => ?_)
      have hc' : com (φ k) (φ v) ^ (2 * (2 * t + 1)) = 1 := by
        rw [← com_hom h kSC hv, ← h.pow (com_in kSC hv), show 2 * (2 * t + 1) = n / 4 by omega, hc, h.one]
      have q := Di.quarter t hn (φ P.c) (φ k) (φ v) hc'
      have eS : φ S = φ P.c ^ (2 * t + 1) := h.pow P.c_mem _
      have eS2 : φ (S ^ 2) = φ S ^ 2 := h.pow SC 2
      have eκ : φ κ = (φ S ^ 2)⁻¹ * (φ v)⁻¹ * (φ S)⁻¹ * φ v * φ S := by
        rw [hκ, h _ (P.C.mul_mem (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem S2C) (P.C.inv_mem hv)) (P.C.inv_mem SC)) hv) _ SC,
          h _ (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem S2C) (P.C.inv_mem hv)) (P.C.inv_mem SC)) _ hv,
          h _ (P.C.mul_mem (P.C.inv_mem S2C) (P.C.inv_mem hv)) _ (P.C.inv_mem SC), h _ (P.C.inv_mem S2C) _ (P.C.inv_mem hv), h.inv S2C, h.inv hv, h.inv SC, eS2]
      have ea : φ (S * k * S⁻¹) = φ S * φ k * (φ S)⁻¹ := by rw [h _ (P.C.mul_mem SC kSC) _ (P.C.inv_mem SC), h _ SC _ kSC, h.inv SC]
      rw [h _ (P.C.mul_mem (P.C.mul_mem (P.C.inv_mem kSC) (P.C.inv_mem S2C)) kSC) _ S2C, h _ (P.C.mul_mem (P.C.inv_mem kSC) (P.C.inv_mem S2C)) _ kSC,
        h _ (P.C.inv_mem kSC) _ (P.C.inv_mem S2C), h.inv kSC, h.inv S2C, eS2, h.pow (P.C.mul_mem (P.C.inv_mem c1) c2), h _ (P.C.inv_mem c1) _ c2, h.inv c1,
        com_hom h kSC (P.C.mul_mem hv κC), com_hom h a'K.1 hv, h _ hv _ κC, eκ, ea, eS]
      exact q
    have gE : k⁻¹ * (S ^ 2)⁻¹ * k * S ^ 2 ∈ E := by
      rw [eq]; exact E.pow_mem (E.mul_mem (E.inv_mem (cE k hk _ vκ)) (cE _ a'K v vS)) _
    have e3 : (S ^ 2)⁻¹ * k * S ^ 2 = k * (k⁻¹ * (S ^ 2)⁻¹ * k * S ^ 2) := by group
    rw [e, e3]; exact E.mul_mem k1 gE
end EB
