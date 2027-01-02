import InfiniteBurnside.Even.Eight
import InfiniteBurnside.Even.Inh3
import Mathlib.Tactic

/-! Six consecutive conjugates of an element in a finite subgroup, following Lysenok. -/
namespace EB
/-- The recurrence for six consecutive conjugates, for groups with the structure `Brn`. Lysenok proved it for his Burnside
structures when 16 divides `n`. -/
def SixConj (n : ℕ) : Prop := ∀ (B : Type) [Group B], Brn B n → ∀ x w : B,
  (∃ F : Subgroup B, Finite F ∧ ∀ j : ℕ, j < 6 → (x ^ j)⁻¹ * w * x ^ j ∈ F) →
  (x ^ 3)⁻¹ * w * x ^ 3 = x⁻¹ * w * x * w⁻¹ * ((x ^ 2)⁻¹ * w * x ^ 2)

open DihedralGroup
variable {B : Type} [Group B] {n : ℕ} (b : Brn B n)

/-- Maximal rank. -/
noncomputable def mr (F : Subgroup B) : ℕ := sSup (b.rk '' (F : Set B))
theorem mr_le {F : Subgroup B} {f : B} (hf : f ∈ F) : b.rk f ≤ mr b F :=
  le_csSup ⟨b.L, by rintro _ ⟨x, _, rfl⟩; exact b.rk_le x⟩ ⟨f, hf, rfl⟩
theorem mr_ex (F : Subgroup B) : ∃ f ∈ F, b.rk f = mr b F :=
  Nat.sSup_mem (s := b.rk '' (F : Set B)) ⟨_, 1, F.one_mem, rfl⟩ ⟨b.L, by rintro _ ⟨x, _, rfl⟩; exact b.rk_le x⟩
theorem mr_mono {F F' : Subgroup B} (h : F ≤ F') : mr b F ≤ mr b F' := by
  obtain ⟨f, hf, h1⟩ := mr_ex b F; rw [← h1]; exact mr_le b (h hf)

theorem rk_cj (x w : B) : b.rk (x⁻¹ * w * x) = b.rk w := by have := b.rk_conj x⁻¹ w; rwa [inv_inv] at this

/-- Six conjugates with a finite normal part. -/
structure Ccj (w : ℕ → B) (x : B) (M : Subgroup B) : Prop where
  fin : Finite M
  cj : ∀ j, j < 5 → w (j + 1) = x⁻¹ * w j * x
  mem : ∀ j, 0 < j → j < 5 → w j ∈ M
  s0 : w 0 ^ 2 ∈ M
  s5 : w 5 ^ 2 ∈ M
  n0 : ∀ m ∈ M, (w 0)⁻¹ * m * w 0 ∈ M
  n5 : ∀ m ∈ M, (w 5)⁻¹ * m * w 5 ∈ M

def Reg (v : ℕ → B) : Prop := v 3 = v 1 * (v 0)⁻¹ * v 2

variable {b}

theorem Cg.sq1 (P : Cg b) {g : B} (hg : g ∈ P.C) (h : b.rk (g ^ 2) ≠ P.r) : P.θ (g ^ 2) = 1 := by
  rcases P.low (P.C.pow_mem hg 2) h with h1 | ⟨j, h1⟩
  · exact h1
  · exfalso
    rw [P.hom.pow hg] at h1
    cases h2 : P.θ g with
    | r i => rw [h2, Di.r_pow'] at h1; exact absurd h1 (by simp)
    | sr i => rw [h2, Di.sr_sq] at h1; exact Di.sr_ne h1.symm

theorem cl_cj {S : Set B} {F : Subgroup B} {x : B} (h : ∀ s ∈ S, x⁻¹ * s * x ∈ F) : ∀ f ∈ Subgroup.closure S, x⁻¹ * f * x ∈ F := by
  intro f hf
  have : Subgroup.closure S ≤ F.comap (MulAut.conj x⁻¹).toMonoidHom := (Subgroup.closure_le _).mpr (fun s hs => by
    show x⁻¹ * s * x⁻¹⁻¹ ∈ F; rw [inv_inv]; exact h s hs)
  have h2 : x⁻¹ * f * x⁻¹⁻¹ ∈ F := this hf
  rwa [inv_inv] at h2

/-- The shape of a chain that is not regular. -/
theorem shape (P : Cg b) {v : ℕ → B} {x : B} {l : ℕ} (hl : 3 ≤ l) (hv : ∀ j, j < l → v (j + 1) = x⁻¹ * v j * x)
    (hP : ∀ j, j ≤ l → v j ∈ P.C) (ht : ∃ f ∈ Subgroup.closure (v '' Set.Iic l), b.rk f = P.r) (hr : ¬ Reg v) :
    (∃ i j, i ≠ j ∧ P.θ (v 0) = .sr i ∧ P.θ (v l) = .sr j) ∧ ∀ k, 0 < k → k < l → P.θ (v k) = 1 := by
  set F := Subgroup.closure (v '' Set.Iic l) with hF
  set F₁ := Subgroup.closure (v '' Set.Iio l) with hF1
  set F₂ := Subgroup.closure ((fun j => v (j + 1)) '' Set.Iio l) with hF2
  have m1 : ∀ j, j < l → v j ∈ F₁ := fun j hj => Subgroup.subset_closure ⟨j, hj, rfl⟩
  have m2 : ∀ j, 0 < j → j ≤ l → v j ∈ F₂ := fun j h1 h2 => Subgroup.subset_closure ⟨j - 1, by simp; omega, by simp only; congr 1; omega⟩
  have le1 : F₁ ≤ P.C := (Subgroup.closure_le _).mpr (by rintro _ ⟨j, hj, rfl⟩; exact hP j (le_of_lt hj))
  have le2 : F₂ ≤ P.C := (Subgroup.closure_le _).mpr (by rintro _ ⟨j, hj, rfl⟩; exact hP _ hj)
  have low1 : ∀ f ∈ F₁, b.rk f ≠ P.r := by
    intro f hf h1
    obtain ⟨y, hy, h2⟩ := b.ext P.cp F₁ le1 ⟨f, hf, h1⟩ x (cl_cj (by rintro _ ⟨j, hj, rfl⟩; rw [← hv j hj]; exact hP _ hj))
    have e : ∀ j, j < l → v (j + 1) = y⁻¹ * v j * y := fun j hj => by rw [hv j hj, h2 _ (m1 j hj)]
    have e1 := e 0 (by omega); have e2 := e 1 (by omega); have e3 := e 2 (by omega)
    simp only [zero_add, Nat.reduceAdd] at e1 e2 e3
    have lw := (P.lawC hy (hP 0 (by omega))).2.1
    apply hr; unfold Reg
    rw [e3, e2, e1]
    calc _ = (y ^ 3)⁻¹ * v 0 * y ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = _ := lw
      _ = _ := by simp only [pow_two]; group
  have low2 : ∀ f ∈ F₂, b.rk f ≠ P.r := by
    intro f hf h1
    have := cl_cj (x := x⁻¹) (F := F₁) (by rintro _ ⟨j, hj, rfl⟩; simp only; rw [hv j hj]
                                           have e : x⁻¹⁻¹ * (x⁻¹ * v j * x) * x⁻¹ = v j := by group
                                           rw [e]; exact m1 j hj) f hf
    exact low1 _ this (by rw [rk_cj]; exact h1)
  have noSt : ∀ j, ¬ ∀ k, k ≤ l → v k ∈ P.St j := fun j h => by
    obtain ⟨f, hf, h1⟩ := ht
    have h2 : F ≤ P.St j := (Subgroup.closure_le _).mpr (by rintro _ ⟨k, hk, rfl⟩; exact h k hk)
    exact P.ne_r (h2 hf).1 ((h2 hf).2.imp id (fun h => ⟨j, h⟩)) h1
  have a0 := P.low (hP 0 (by omega)) (low1 _ (m1 0 (by omega)))
  have al := P.low (hP l le_rfl) (low2 _ (m2 l (by omega) le_rfl))
  have c0 : ∃ i, P.θ (v 0) = .sr i := by
    rcases a0 with h | h
    swap
    · exact h
    exfalso
    by_cases h1 : ∃ k, 0 < k ∧ k ≤ l ∧ ∃ j, P.θ (v k) = .sr j
    · obtain ⟨k, k1, k2, j, k3⟩ := h1
      have h2 := P.low_grp le2 low2 (m2 k k1 k2) k3
      refine noSt j (fun k hk => ?_)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨hP 0 hk, Or.inl h⟩
      · exact h2 (m2 k hk0 hk)
    · push_neg at h1
      refine noSt 0 (fun k hk => ⟨hP k hk, Or.inl ?_⟩)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact h
      · rcases P.low (hP k hk) (low2 _ (m2 k hk0 hk)) with h2 | ⟨j, h2⟩
        · exact h2
        · exact absurd h2 (h1 k hk0 hk j)
  obtain ⟨i, hi⟩ := c0
  have s1 := P.low_grp le1 low1 (m1 0 (by omega)) hi
  have cl : ∃ j, P.θ (v l) = .sr j := by
    refine al.resolve_left (fun h => noSt i (fun k hk => ?_))
    rcases Nat.lt_or_ge k l with h1 | h1
    · exact s1 (m1 k h1)
    · have : k = l := by omega
      rw [this]; exact ⟨hP l le_rfl, Or.inl h⟩
  obtain ⟨j, hj⟩ := cl
  have s2 := P.low_grp le2 low2 (m2 l (by omega) le_rfl) hj
  have hij : i ≠ j := fun h => noSt i (fun k hk => by
    rcases Nat.lt_or_ge k l with h1 | h1
    · exact s1 (m1 k h1)
    · have : k = l := by omega
      rw [this]; exact ⟨hP l le_rfl, Or.inr (by rw [h]; exact hj)⟩)
  refine ⟨⟨i, j, hij, hi, hj⟩, fun k h1 h2 => ?_⟩
  rcases (s1 (m1 k h2)).2 with h3 | h3
  · exact h3
  · rcases (s2 (m2 k h1 h2.le)).2 with h4 | h4
    · exact h4
    · rw [h3] at h4; exact absurd (by injection h4) hij

theorem Ccj.rk_sh {w : ℕ → B} {x : B} {M : Subgroup B} (h : Ccj w x M) {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    b.rk (w (i + 1) * w (j + 1)) = b.rk (w i * w j) := by
  rw [h.cj i hi, h.cj j hj, ← rk_cj b x (w i * w j)]; congr 1; group

theorem cj_rel {x p q r t : B} : t = q * p⁻¹ * r ↔ x⁻¹ * t * x = x⁻¹ * q * x * (x⁻¹ * p * x)⁻¹ * (x⁻¹ * r * x) := by
  have e : x⁻¹ * q * x * (x⁻¹ * p * x)⁻¹ * (x⁻¹ * r * x) = x⁻¹ * (q * p⁻¹ * r) * x := by group
  rw [e]; constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel (mul_right_cancel h)

theorem Ccj.reg_sh {w : ℕ → B} {x : B} {M : Subgroup B} (h : Ccj w x M) : Reg w ↔ Reg (fun j => w (j + 1)) := by
  unfold Reg
  have e0 := h.cj 0 (by omega); have e1 := h.cj 1 (by omega); have e2 := h.cj 2 (by omega); have e3 := h.cj 3 (by omega)
  simp only [zero_add, Nat.reduceAdd] at e0 e1 e2 e3 ⊢
  rw [cj_rel (x := x), ← e3, ← e1, ← e0, ← e2]

/-- The chain read backwards. -/
theorem Ccj.rev {w : ℕ → B} {x : B} {M : Subgroup B} (h : Ccj w x M) : Ccj (fun j => w (5 - j)) x⁻¹ M where
  fin := h.fin
  cj j hj := by
    have := h.cj (5 - (j + 1)) (by omega)
    show w (5 - (j + 1)) = x⁻¹⁻¹ * w (5 - j) * x⁻¹
    rw [show 5 - j = 5 - (j + 1) + 1 by omega, this]; group
  mem j h1 h2 := h.mem _ (by omega) (by omega)
  s0 := h.s5
  s5 := h.s0
  n0 := h.n5
  n5 := h.n0

theorem Ccj.reg_rev {w : ℕ → B} {x : B} {M : Subgroup B} (h : Ccj w x M) (hr : Reg (fun j => w (5 - j))) : Reg w := by
  rw [h.reg_sh]
  have h1 : w 5 = w 3 * (w 2)⁻¹ * w 4 := by
    unfold Reg at hr; simp only [Nat.reduceSub, Nat.sub_zero] at hr
    calc w 5 = w 3 * (w 4 * (w 5)⁻¹ * w 3)⁻¹ * w 4 := by group
      _ = _ := by rw [← hr]
  unfold Reg
  have e1 := h.cj 1 (by omega); have e2 := h.cj 2 (by omega); have e3 := h.cj 3 (by omega); have e4 := h.cj 4 (by omega)
  simp only [Nat.reduceAdd, zero_add] at e1 e2 e3 e4 ⊢
  rw [cj_rel (x := x), ← e4, ← e2, ← e1, ← e3]; exact h1

section main
variable (h8 : 8 ∣ n) (h0 : 0 < n)

/-- A minimal normal part has the rank of the four inner elements. -/
theorem inner_top {w : ℕ → B} {x : B} {M : Subgroup B} (h : Ccj w x M) (H : Cg b) (hMH : M ≤ H.C) (ht : ∃ m ∈ M, b.rk m = H.r)
    (hmin : ∀ M' ≤ M, Ccj w x M' → M' = M) : ∃ f ∈ Subgroup.closure ((fun j => w (j + 1)) '' Set.Iic 3), b.rk f = H.r := by
  by_contra hc
  push_neg at hc
  set N := Subgroup.closure ((fun j => w (j + 1)) '' Set.Iic 3)
  have wN : ∀ j, 0 < j → j < 5 → w j ∈ N := fun j h1 h2 => Subgroup.subset_closure ⟨j - 1, by simp; omega, by simp only; congr 1; omega⟩
  have wC : ∀ j, 0 < j → j < 5 → w j ∈ H.C := fun j h1 h2 => hMH (h.mem j h1 h2)
  have NH : N ≤ H.C := (Subgroup.closure_le _).mpr (by rintro _ ⟨j, hj, rfl⟩; exact wC _ (by omega) (by simp at hj; omega))
  obtain ⟨m₀, hm0, hm1⟩ := ht
  obtain ⟨y0, a1, a2, a3⟩ := b.ext2 H.cp M hMH ⟨m₀, hm0, hm1⟩ (w 0) h.n0 h.s0
  obtain ⟨y5, b1, b2, b3⟩ := b.ext2 H.cp M hMH ⟨m₀, hm0, hm1⟩ (w 5) h.n5 h.s5
  have e01 := h.cj 0 (by omega); have e45 := h.cj 4 (by omega)
  simp only [zero_add, Nat.reduceAdd] at e01 e45
  have s0 : H.θ (w 0 ^ 2) = 1 := by
    rw [← a3]; refine H.sq1 a1 (fun h1 => hc _ (N.pow_mem (wN 1 (by omega) (by omega)) 2) ?_)
    rw [← h1, a3, ← rk_cj b x (w 0 ^ 2), e01]; congr 1; simp only [pow_two]; group
  have s5 : H.θ (w 5 ^ 2) = 1 := by
    rw [← b3]; refine H.sq1 b1 (fun h1 => hc _ (N.pow_mem (wN 4 (by omega) (by omega)) 2) ?_)
    rw [← h1, b3, ← rk_cj b x (w 4 ^ 2), e45]; congr 1; simp only [pow_two]; group
  -- a smaller normal part is impossible
  have small : ∀ E : Subgroup B, (∀ j, 0 < j → j < 5 → w j ∈ E) → H.K ≤ E → m₀ ∉ E → (∀ m ∈ M ⊓ E, y0⁻¹ * m * y0 ∈ E) → (∀ m ∈ M ⊓ E, y5⁻¹ * m * y5 ∈ E) → False := by
    intro E E1 E2 E3 E4 E5
    have := hmin (M ⊓ E) inf_le_left
      { fin := by have := h.fin; exact Set.Finite.to_subtype ((Set.toFinite (M : Set B)).subset (fun _ hx => hx.1))
        cj := h.cj
        mem := fun j h1 h2 => ⟨h.mem j h1 h2, E1 j h1 h2⟩
        s0 := ⟨h.s0, E2 ⟨hMH h.s0, s0⟩⟩
        s5 := ⟨h.s5, E2 ⟨hMH h.s5, s5⟩⟩
        n0 := fun m hm => ⟨h.n0 m hm.1, by rw [a2 m hm.1]; exact E4 m hm⟩
        n5 := fun m hm => ⟨h.n5 m hm.1, by rw [b2 m hm.1]; exact E5 m hm⟩ }
    exact E3 (by have : m₀ ∈ M ⊓ E := by rw [this]; exact hm0
                 exact this.2)
  have topSt : ∀ s, m₀ ∉ H.St s := fun s hs => H.ne_r hs.1 (hs.2.imp id (fun h => ⟨s, h⟩)) hm1
  by_cases hall : ∀ j, 0 < j → j < 5 → H.θ (w j) = 1
  · exact small H.K (fun j h1 h2 => ⟨wC j h1 h2, hall j h1 h2⟩) le_rfl (fun hs => topSt 0 (H.K_le 0 hs)) (fun m hm => H.K_nor a1 hm.2) (fun m hm => H.K_nor b1 hm.2)
  push_neg at hall
  obtain ⟨i, i1, i2, i3⟩ := hall
  obtain ⟨s, hs⟩ := (H.low (wC i i1 i2) (hc _ (wN i i1 i2))).resolve_left i3
  have NS := H.low_grp NH hc (wN i i1 i2) hs
  have dich : ∀ j, 0 < j → j < 5 → H.θ (w j) = 1 ∨ H.θ (w j) = .sr s := fun j h1 h2 => (NS (wN j h1 h2)).2
  -- conjugating a reflection
  have cjs : ∀ z : DihedralGroup n, ∃ t, z⁻¹ * .sr s * z = .sr t := fun z => by
    cases z with
    | r k => exact ⟨_, by rw [Di.inv_r', r_mul_sr, sr_mul_r]⟩
    | sr k => exact ⟨_, by rw [Di.inv_sr', sr_mul_sr, r_mul_sr]⟩
  have big : ∀ y ∈ H.C, (H.θ y)⁻¹ * .sr s * H.θ y ≠ .sr s → ∀ j, 0 < j → j < 5 → H.θ (w j) = .sr s → b.rk ((w j)⁻¹ * (y⁻¹ * w j * y)) = H.r := by
    intro y hy h1 j j1 j2 hj
    obtain ⟨t, ht⟩ := cjs (H.θ y)
    have hwj := wC j j1 j2
    refine H.top (H.C.mul_mem (H.C.inv_mem hwj) (H.C.mul_mem (H.C.mul_mem (H.C.inv_mem hy) hwj) hy)) (i := t - s) (fun h2 => h1 (by rw [ht, sub_eq_zero.mp h2])) ?_
    rw [H.hom _ (H.C.inv_mem hwj) _ (H.C.mul_mem (H.C.mul_mem (H.C.inv_mem hy) hwj) hy), H.hom.cj hy hwj, H.hom.inv hwj, hj, ht, Di.inv_sr', sr_mul_sr]
  have stab : ∀ y ∈ H.C, (H.θ y)⁻¹ * .sr s * H.θ y = .sr s → ∀ m ∈ M ⊓ H.St s, y⁻¹ * m * y ∈ H.St s := fun y hy h1 m hm => by
    refine ⟨H.C.mul_mem (H.C.mul_mem (H.C.inv_mem hy) hm.2.1) hy, ?_⟩
    rw [H.hom.cj hy hm.2.1]
    rcases hm.2.2 with h2 | h2 <;> rw [h2]
    · left; group
    · exact Or.inr h1
  have cjw : ∀ j, j < 5 → x⁻¹ * w j * x = w (j + 1) := fun j hj => (h.cj j hj).symm
  by_cases g0 : (H.θ y0)⁻¹ * .sr s * H.θ y0 = .sr s
  · by_cases g5 : (H.θ y5)⁻¹ * .sr s * H.θ y5 = .sr s
    · exact small (H.St s) (fun j h1 h2 => NS (wN j h1 h2)) (H.K_le s) (topSt s) (stab y0 a1 g0) (stab y5 b1 g5)
    · -- the last element
      have B5 := fun j j1 j2 hj => (b2 (w j) (h.mem j j1 j2)) ▸ big y5 b1 g5 j j1 j2 hj
      have tr : ∀ j, 0 < j → j < 5 → b.rk ((w (j - 1))⁻¹ * ((w 4)⁻¹ * w (j - 1) * w 4)) = b.rk ((w j)⁻¹ * ((w 5)⁻¹ * w j * w 5)) := fun j j1 j2 => by
        have e := cjw (j - 1) (by omega); rw [Nat.sub_add_cancel j1] at e
        rw [← e, e45, ← rk_cj b x ((w (j - 1))⁻¹ * ((w 4)⁻¹ * w (j - 1) * w 4))]; congr 1; group
      have t1 : ∀ j, 2 ≤ j → j < 5 → H.θ (w j) = 1 := fun j j1 j2 => by
        refine (dich j (by omega) j2).resolve_right (fun h1 => hc _ ?_ ((tr j (by omega) j2).trans (B5 j (by omega) j2 h1)))
        have := wN (j - 1) (by omega) (by omega); have := wN 4 (by omega) (by omega)
        exact N.mul_mem (N.inv_mem ‹_›) (N.mul_mem (N.mul_mem (N.inv_mem ‹_›) ‹_›) ‹_›)
      have hi1 : i = 1 := by
        by_contra h2; exact i3 (t1 i (by omega) i2)
      subst hi1
      have h2 := (tr 1 (by omega) (by omega)).trans (B5 1 (by omega) (by omega) hs)
      simp only [Nat.sub_self] at h2
      have e : (w 0)⁻¹ * ((w 4)⁻¹ * w 0 * w 4) = y0⁻¹ * (w 4)⁻¹ * y0 * w 4 := by
        rw [← a2 _ (M.inv_mem (h.mem 4 (by omega) (by omega)))]; group
      have k4 : w 4 ∈ H.K := ⟨wC 4 (by omega) (by omega), t1 4 (by omega) (by omega)⟩
      have h3 : y0⁻¹ * (w 4)⁻¹ * y0 * w 4 ∈ H.K := H.K.mul_mem (H.K_nor a1 (H.K.inv_mem k4)) k4
      rw [e] at h2
      exact H.ne_r h3.1 (Or.inl h3.2) h2
  · have B0 := fun j j1 j2 hj => (a2 (w j) (h.mem j j1 j2)) ▸ big y0 a1 g0 j j1 j2 hj
    have tr : ∀ j, 0 < j → j < 5 → b.rk ((w (j + 1))⁻¹ * ((w 1)⁻¹ * w (j + 1) * w 1)) = b.rk ((w j)⁻¹ * ((w 0)⁻¹ * w j * w 0)) := fun j j1 j2 => by
      rw [← cjw j j2, e01, ← rk_cj b x ((w j)⁻¹ * ((w 0)⁻¹ * w j * w 0))]; congr 1; group
    have t1 : ∀ j, 0 < j → j < 4 → H.θ (w j) = 1 := fun j j1 j2 => by
      refine (dich j j1 (by omega)).resolve_right (fun h1 => hc _ ?_ ((tr j j1 (by omega)).trans (B0 j j1 (by omega) h1)))
      have := wN (j + 1) (by omega) (by omega); have := wN 1 (by omega) (by omega)
      exact N.mul_mem (N.inv_mem ‹_›) (N.mul_mem (N.mul_mem (N.inv_mem ‹_›) ‹_›) ‹_›)
    have hi1 : i = 4 := by
      by_contra h2; exact i3 (t1 i i1 (by omega))
    subst hi1
    have h2 := (tr 4 (by omega) (by omega)).trans (B0 4 (by omega) (by omega) hs)
    simp only [Nat.reduceAdd] at h2
    have e : (w 5)⁻¹ * ((w 1)⁻¹ * w 5 * w 1) = y5⁻¹ * (w 1)⁻¹ * y5 * w 1 := by
      rw [← b2 _ (M.inv_mem (h.mem 1 (by omega) (by omega)))]; group
    have k1 : w 1 ∈ H.K := ⟨wC 1 (by omega) (by omega), t1 1 (by omega) (by omega)⟩
    have h3 : y5⁻¹ * (w 1)⁻¹ * y5 * w 1 ∈ H.K := H.K.mul_mem (H.K_nor b1 (H.K.inv_mem k1)) k1
    rw [e] at h2
    exact H.ne_r h3.1 (Or.inl h3.2) h2

theorem mr_top (P : Cg b) {F : Subgroup B} (hF : F ≤ P.C) (h : ∃ f ∈ F, b.rk f = P.r) : mr b F = P.r := by
  obtain ⟨f, hf, h1⟩ := h
  obtain ⟨g, hg, h2⟩ := mr_ex b F
  have := mr_le b hf; have := b.cp_le P.cp g (hF hg); omega

theorem mr_two {M : Subgroup B} {u : B} {h1 : ∀ f ∈ M, u⁻¹ * f * u ∈ M} {h2 : u ^ 2 ∈ M} {k : ℕ} (a : ∀ m ∈ M, b.rk m ≤ k) (c : ∀ m ∈ M, b.rk (u * m) ≤ k) :
    mr b (two M u h1 h2) ≤ k := by
  obtain ⟨g, hg, h3⟩ := mr_ex b (two M u h1 h2)
  rw [← h3]
  rcases hg with hg | hg
  · exact a g hg
  · have := c _ hg; rwa [mul_inv_cancel_left] at this

theorem mem_two {M : Subgroup B} {u : B} {h1 : ∀ f ∈ M, u⁻¹ * f * u ∈ M} {h2 : u ^ 2 ∈ M} : u ∈ two M u h1 h2 := Or.inr (by rw [inv_mul_cancel]; exact M.one_mem)
theorem le_two {M : Subgroup B} {u : B} {h1 : ∀ f ∈ M, u⁻¹ * f * u ∈ M} {h2 : u ^ 2 ∈ M} : M ≤ two M u h1 h2 := fun _ h => Or.inl h
theorem two_mono {M M' : Subgroup B} {u : B} {h1 : ∀ f ∈ M, u⁻¹ * f * u ∈ M} {h2 : u ^ 2 ∈ M} {h1' : ∀ f ∈ M', u⁻¹ * f * u ∈ M'} {h2' : u ^ 2 ∈ M'} (h : M' ≤ M) :
    two M' u h1' h2' ≤ two M u h1 h2 := fun _ hx => hx.imp (fun a => h a) (fun a => h a)

include h8 h0

/-- One step: a chain that is not regular gives one of smaller rank. -/
theorem chain_reduce {w : ℕ → B} {x : B} {M : Subgroup B} (h : Ccj w x M) (hr : ¬ Reg w) (hmin : ∀ M' ≤ M, Ccj w x M' → M' = M)
    (hLR : mr b (two M (w 5) h.n5 h.s5) ≤ mr b (two M (w 0) h.n0 h.s0)) :
    ∃ (w' : ℕ → B) (x' : B) (h' : Ccj w' x' M), (Reg w' → Reg w) ∧ mr b (two M (w' 0) h'.n0 h'.s0) < mr b (two M (w 0) h.n0 h.s0) ∧
      mr b (two M (w' 5) h'.n5 h'.s5) ≤ mr b (two M (w 5) h.n5 h.s5) := by
  have cjw : ∀ j, j < 5 → x⁻¹ * w j * x = w (j + 1) := fun j hj => (h.cj j hj).symm
  have w1M := h.mem 1 (by omega) (by omega)
  have w1ne : w 1 ≠ 1 := fun e => hr (by
    have e0 : w 0 = 1 := by have := h.cj 0 (by omega); rw [zero_add, e] at this; calc w 0 = x * (x⁻¹ * w 0 * x) * x⁻¹ := by group
                                                                                       _ = 1 := by rw [← this]; group
    have e2 : w 2 = 1 := by rw [h.cj 1 (by omega), e]; group
    unfold Reg; rw [h.cj 2 (by omega), e2, e, e0]; group)
  have hMne : M ≠ ⊥ := fun e => w1ne (by rw [e] at w1M; exact Subgroup.mem_bot.mp w1M)
  obtain ⟨H, hMH, htH⟩ := complete (b := b) M h.fin hMne
  set μ := H.r with hμ
  have hM : ∀ m ∈ M, b.rk m ≤ μ := fun m hm => b.cp_le H.cp m (hMH hm)
  have inn := inner_top h H hMH htH hmin
  have hr1 : ¬ Reg (fun j => w (j + 1)) := fun h1 => hr (h.reg_sh.mpr h1)
  -- every completion of `M` sees the inner elements in the same way
  have shH : ∀ Q : Cg b, M ≤ Q.C → Q.r = μ → (∃ i j, i ≠ j ∧ Q.θ (w 1) = .sr i ∧ Q.θ (w 4) = .sr j) ∧ Q.θ (w 3) = 1 := fun Q q1 q2 => by
    obtain ⟨a1, a2⟩ := shape Q (v := fun j => w (j + 1)) (x := x) (l := 3) le_rfl (fun j hj => h.cj (j + 1) (by omega)) (fun j hj => q1 (h.mem _ (by omega) (by omega)))
      (by rw [q2]; exact inn) hr1
    exact ⟨a1, a2 2 (by omega) (by omega)⟩
  obtain ⟨⟨i₁, j₁, hij, sh1, sh4⟩, _⟩ := shH H hMH rfl
  have rk14 : b.rk (w 1 * w 4) = μ := H.top (H.C.mul_mem (hMH w1M) (hMH (h.mem 4 (by omega) (by omega)))) (i := j₁ - i₁) (fun e => hij (sub_eq_zero.mp e).symm)
    (by rw [H.hom _ (hMH w1M) _ (hMH (h.mem 4 (by omega) (by omega))), sh1, sh4, sr_mul_sr])
  have rk0 : b.rk (w 0) = b.rk (w 1) := by rw [← cjw 0 (by omega), rk_cj]
  have rk1 : b.rk (w 1) < μ := lt_of_le_of_ne (hM _ w1M) (H.ne_r (hMH w1M) (Or.inr ⟨_, sh1⟩))
  -- the completion of the left group
  set L := two M (w 0) h.n0 h.s0 with hL
  have Lfin : Finite L := two_fin h.fin _ h.n0 h.s0
  have ML : M ≤ L := le_two
  obtain ⟨P, hLP, htP⟩ := complete (b := b) L Lfin (fun e => hMne (le_bot_iff.mp (e ▸ ML)))
  have hPr : mr b L = P.r := mr_top P hLP htP
  have w0C : w 0 ∈ P.C := hLP mem_two
  have MP : M ≤ P.C := ML.trans hLP
  have wL : ∀ j, j ≤ 4 → w j ∈ L := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · exact mem_two
    · exact ML (h.mem j h1 (by omega))
  -- the first five elements have larger rank
  set A := Subgroup.closure (w '' Set.Iic 4) with hA
  have AL : A ≤ L := (Subgroup.closure_le _).mpr (by rintro _ ⟨j, hj, rfl⟩; exact wL j hj)
  have wA : ∀ j, j ≤ 4 → w j ∈ A := fun j hj => Subgroup.subset_closure ⟨j, hj, rfl⟩
  have Afin : Finite A := Set.Finite.to_subtype ((Set.toFinite (L : Set B)).subset AL)
  obtain ⟨g, hAg, htg⟩ := complete (b := b) A Afin (fun e => w1ne (by have := wA 1 (by omega); rw [e] at this; exact Subgroup.mem_bot.mp this))
  obtain ⟨⟨i₂, j₂, hij2, g1, g2⟩, g3⟩ := shape g (v := w) (x := x) (l := 4) (by omega) (fun j hj => h.cj j (by omega)) (fun j hj => hAg (wA j hj)) htg hr
  have rk04 : b.rk (w 0 * w 4) = g.r := g.top (g.C.mul_mem (hAg (wA 0 (by omega))) (hAg (wA 4 le_rfl))) (i := j₂ - i₂) (fun e => hij2 (sub_eq_zero.mp e).symm)
    (by rw [g.hom _ (hAg (wA 0 (by omega))) _ (hAg (wA 4 le_rfl)), g1, g2, sr_mul_sr])
  have hμg : μ < b.rk (w 0 * w 4) := by
    rw [rk04]
    obtain ⟨f, hf, h1⟩ := inn
    have h2 : f ∈ g.St j₂ := by
      have : Subgroup.closure ((fun j => w (j + 1)) '' Set.Iic 3) ≤ g.St j₂ := (Subgroup.closure_le _).mpr (by
        rintro _ ⟨j, hj, rfl⟩
        have hj : j ≤ 3 := hj
        refine ⟨hAg (wA _ (by omega)), ?_⟩
        by_cases h3 : j = 3
        · subst h3; exact Or.inr g2
        · exact Or.inl (g3 _ (by omega) (by omega)))
      exact this hf
    have h3 := g.ne_r h2.1 (h2.2.imp id (fun h => ⟨_, h⟩))
    have := b.cp_le g.cp f h2.1; omega
  have hμP : μ < P.r := hμg.trans_le (b.cp_le P.cp _ (P.C.mul_mem w0C (hLP (wL 4 le_rfl))))
  have Mlow : ∀ m ∈ M, b.rk m ≠ P.r := fun m hm => by have := hM m hm; omega
  -- the reflections
  have noSt : ∀ s, M ≤ P.St s → w 0 ∉ P.St s := fun s h1 h2 => by
    obtain ⟨f, hf, h3⟩ := htP
    have h4 : f ∈ P.St s := by
      rcases hf with hf | hf
      · exact h1 hf
      · have := (P.St s).mul_mem h2 (h1 hf); rwa [mul_inv_cancel_left] at this
    exact P.ne_r h4.1 (h4.2.imp id (fun h => ⟨_, h⟩)) h3
  have w0low := P.low w0C (by omega)
  obtain ⟨f, hf, a, hfa⟩ : ∃ f ∈ M, ∃ a, P.θ f = .sr a := by
    by_contra hc
    push_neg at hc
    have h1 : ∀ s, M ≤ P.St s := fun s m hm => ⟨MP hm, Or.inl ((P.low (MP hm) (Mlow m hm)).resolve_right (fun ⟨j, hj⟩ => hc m hm j hj))⟩
    rcases w0low with h2 | ⟨s, h2⟩
    · exact noSt 0 (h1 0) ⟨w0C, Or.inl h2⟩
    · exact noSt s (h1 s) ⟨w0C, Or.inr h2⟩
  have MSt : M ≤ P.St a := P.low_grp MP Mlow hf hfa
  obtain ⟨a', ha'⟩ := w0low.resolve_left (fun h1 => noSt a MSt ⟨w0C, Or.inl h1⟩)
  have haa : a' - a ≠ 0 := fun e => noSt a MSt ⟨w0C, Or.inr (by rw [ha', sub_eq_zero.mp e])⟩
  have hd : a' - a = ((n / 2 : ℕ) : ZMod n) := by
    refine half_of_two h8 h0 ?_ haa
    have h1 := (MSt (h.n0 f hf)).2
    rw [P.hom.cj w0C (MP hf), ha', hfa, Di.inv_sr', sr_mul_sr, r_mul_sr] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 Di.sr_ne
    · have : a' - (a - a') = a := by injection h1
      linear_combination this
  have h2n : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  have triv : ∀ j, 0 < j → j < 5 → b.rk (w 0 * w j) ≠ P.r → P.θ (w j) = 1 := fun j j1 j2 h1 => by
    have hj := MSt (h.mem j j1 j2)
    refine hj.2.resolve_right (fun h2 => h1 (P.top (P.C.mul_mem w0C hj.1) (i := a - a') (fun e => haa (by linear_combination -e)) ?_))
    rw [P.hom _ w0C _ hj.1, ha', h2, sr_mul_sr]
  have rkj : ∀ j, 0 < j → j < 4 → b.rk (w 0 * w j) ≤ μ := fun j j1 j2 => by
    rw [← h.rk_sh (i := 0) (j := j) (by omega) (by omega)]; exact hM _ (M.mul_mem w1M (h.mem _ (by omega) (by omega)))
  have tr3 : ∀ j, 0 < j → j < 4 → P.θ (w j) = 1 := fun j j1 j2 => triv j j1 (by omega) (by have := rkj j j1 j2; omega)
  -- the quarter-turn
  set q := P.c ^ (n / 4) with hq
  have qC : q ∈ P.C := P.C.pow_mem P.c_mem _
  have qθ : P.θ q = .r ((n / 4 : ℕ) : ZMod n) := P.c_pow _
  have q2 : ((n / 4 : ℕ) : ZMod n) + ((n / 4 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by rw [← Nat.cast_add]; congr 1; omega
  have qcj : ∀ {y}, y ∈ P.C → q⁻¹ * y * q ∈ P.C := fun hy => P.C.mul_mem (P.C.mul_mem (P.C.inv_mem qC) hy) qC
  have turn : ∀ {y}, y ∈ P.C → P.θ y = .sr a' → P.θ (q⁻¹ * y * q) = .sr a := fun hy h1 => by
    rw [P.hom.cj qC hy, qθ, h1, Di.inv_r', r_mul_sr, sr_mul_r]; congr 1; linear_combination q2 + hd + h2n
  have turn1 : ∀ {y}, y ∈ P.C → P.θ y = 1 → P.θ (q⁻¹ * y * q) = 1 := fun hy h1 => by rw [P.hom.cj qC hy, h1]; group
  set v0 := q⁻¹ * w 0 * q with hv0
  have v0C := qcj w0C
  have v0θ := turn w0C ha'
  have v0rk : b.rk v0 < μ := by rw [hv0, rk_cj, rk0]; exact rk1
  have h4n : 4 ∣ n := by omega
  have w4M := h.mem 4 (by omega) (by omega)
  have Rfin : Finite (two M (w 5) h.n5 h.s5) := two_fin h.fin _ h.n5 h.s5
  -- a partner for the fifth element
  have partner : P.θ (w 4) = 1 → ∃ v ∈ M, P.θ v = .sr a ∧ com (w 4) v ^ (n / 4) = 1 := fun h1 => by
    have w4R : w 4 ∈ two M (w 5) h.n5 h.s5 := le_two w4M
    by_cases c1 : P.θ (w 5 ^ 2) = .sr a
    · exact ⟨_, h.s5, c1, com_small b h4n Rfin w4R (Or.inl ⟨w 5, mem_two, rfl⟩)⟩
    have c1 := (MSt h.s5).2.resolve_right c1
    by_cases c2 : ∃ m ∈ M, P.θ m = 1 ∧ P.θ ((w 5)⁻¹ * m * w 5) = .sr a
    · obtain ⟨m, m1, m2, m3⟩ := c2
      have e : com m (w 5) = m⁻¹ * ((w 5)⁻¹ * m * w 5) := by unfold com; group
      refine ⟨com m (w 5), by rw [e]; exact M.mul_mem (M.inv_mem m1) (h.n5 m m1), ?_, com_small b h4n Rfin w4R (Or.inr ⟨m, le_two m1, w 5, mem_two, rfl⟩)⟩
      rw [e, P.hom _ (P.C.inv_mem (MP m1)) _ (MP (h.n5 m m1)), P.hom.inv (MP m1), m2, m3, inv_one, one_mul]
    exfalso
    push_neg at c2
    have e := hmin (M ⊓ P.K) inf_le_left
      { fin := by have := h.fin; exact Set.Finite.to_subtype ((Set.toFinite (M : Set B)).subset (fun _ hx => hx.1))
        cj := h.cj
        mem := fun j h2 h3 => ⟨h.mem j h2 h3, MP (h.mem j h2 h3), by
          by_cases j4 : j = 4
          · rw [j4]; exact h1
          · exact tr3 j h2 (by omega)⟩
        s0 := ⟨h.s0, MP h.s0, P.sq_low w0C (Or.inr ⟨_, ha'⟩)⟩
        s5 := ⟨h.s5, MP h.s5, c1⟩
        n0 := fun m hm => ⟨h.n0 m hm.1, P.K_nor w0C hm.2⟩
        n5 := fun m hm => ⟨h.n5 m hm.1, MP (h.n5 m hm.1), (MSt (h.n5 m hm.1)).2.resolve_right (c2 m hm.1 hm.2.2)⟩ }
    have : f ∈ M ⊓ P.K := by rw [e]; exact hf
    have := this.2.2; rw [hfa] at this; exact Di.sr_ne this
  have e04 : v0 * (q⁻¹ * w 4 * q) = q⁻¹ * (w 0 * w 4) * q := by rw [hv0]; group
  have bad : P.θ (w 4) = 1 → ∀ Q : Cg b, Obs P a M Q → μ ≤ Q.r → Q.θ (w 4) = 1 → v0 * (q⁻¹ * w 4 * q) ∈ Q.C → b.rk (v0 * (q⁻¹ * w 4 * q)) = Q.r → False := by
    intro c4 Q o1 o2 o5 o4 o3
    obtain ⟨v, v1, v2, v3⟩ := partner c4
    have v4 : q⁻¹ * w 4 * q ∈ Q.K := eighth h8 h0 (fun g hg => o1.2 g hg) (k := w 4) ⟨MP w4M, c4⟩ (MP v1) v2 v3 ⟨o1.1 w4M, o5⟩
    have v0Q : v0 ∈ Q.C := by have := Q.C.mul_mem o4 (Q.C.inv_mem v4.1); rwa [mul_inv_cancel_right] at this
    obtain ⟨i, hi, h1⟩ := Q.ex_top o4 o3
    rw [Q.hom _ v0Q _ v4.1, v4.2, mul_one] at h1
    have := Q.top v0Q hi h1; omega
  -- the staircase
  rcases stair (b := b) h8 h0 hM htH P.r P rfl a MSt ⟨f, hf, hfa⟩ hμP with ⟨φ, p1, ⟨r', p2, p3⟩, p4⟩ | ⟨Q, q1, q3, q4⟩
  swap
  · -- the first type is impossible
    exfalso
    have v0Q : v0 ∈ Q.C := (q4 v0 v0C v0θ).resolve_right (fun ⟨Q', _, h1, h2, _⟩ => by omega)
    by_cases c4 : P.θ (w 4) = 1
    · have w4C := MP w4M
      rcases q4 _ (P.C.mul_mem v0C (qcj w4C)) (by rw [P.hom _ v0C _ (qcj w4C), v0θ, turn1 w4C c4, mul_one]) with h1 | ⟨Q', o1, o2, o3, o4, o5⟩
      · have h2 := b.cp_le Q.cp _ h1
        rw [e04, rk_cj] at h2; omega
      · exact bad c4 Q' o1 o2.le (o5 _ w4M c4) o4 o3
    have c4 : P.θ (w 4) = .sr a := (MSt w4M).2.resolve_left c4
    have w3M := h.mem 3 (by omega) (by omega)
    have w3K : w 3 ∈ P.K := ⟨MP w3M, tr3 3 (by omega) (by omega)⟩
    -- the quarter-turn carries the inner elements one step back inside `Q`
    have vQ : ∀ j, j ≤ 3 → q⁻¹ * w j * q ∈ Q.C := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | j1
      · exact v0Q
      have hj' := MP (h.mem j j1 (by omega))
      have e : v0 * (q⁻¹ * w j * q) = q⁻¹ * (w 0 * w j) * q := by rw [hv0]; group
      have h1 := (q4 _ (P.C.mul_mem v0C (qcj hj')) (by rw [P.hom _ v0C _ (qcj hj'), v0θ, turn1 hj' (tr3 j j1 (by omega)), mul_one])).resolve_right
        (fun ⟨Q', _, h1, h2, _⟩ => by have := rkj j j1 (by omega); rw [e, rk_cj] at h2; omega)
      have := Q.C.mul_mem (Q.C.inv_mem v0Q) h1; rwa [inv_mul_cancel_left] at this
    have NQ : Subgroup.closure ((fun j => w (j + 1)) '' Set.Iic 3) ≤ Q.C := (Subgroup.closure_le _).mpr (by
      rintro _ ⟨j, hj, rfl⟩; have hj : j ≤ 3 := hj; exact q1.1 (h.mem _ (by omega) (by omega)))
    have mv : ∀ j, j ≤ 3 → (x⁻¹ * q)⁻¹ * w (j + 1) * (x⁻¹ * q) = q⁻¹ * w j * q := fun j hj => by rw [h.cj j (by omega)]; group
    obtain ⟨y, hy, hy2⟩ := b.ext Q.cp _ NQ (by rw [q3]; exact inn) (x⁻¹ * q) (cl_cj (by rintro _ ⟨j, hj, rfl⟩; have hj : j ≤ 3 := hj; simp only; rw [mv j hj]; exact vQ j hj))
    have y4 : y⁻¹ * w 4 * y = q⁻¹ * w 3 * q := by rw [← mv 3 le_rfl]; exact (hy2 _ (Subgroup.subset_closure ⟨3, by simp, rfl⟩)).symm
    obtain ⟨z1, z2⟩ := quarter_cen P h8 w3K.1
    have hc : com (w 3) (w 4) ^ (n / 4) = 1 := com_near' b h4n (b.cp_fin Q.cp) (q1.1 w3M) (q1.1 w4M) hy (by rw [y4]; exact z1)
      (by rw [y4]; exact z2 _ w3K.1) (by rw [y4]; exact z2 _ (MP w4M))
    have v3 : q⁻¹ * w 3 * q ∈ Q.K := eighth h8 h0 (fun g hg => q1.2 g hg) w3K (MP w4M) c4 hc ⟨q1.1 w3M, (shH Q q1.1 q3).2⟩
    have h1 : b.rk (v0 * (q⁻¹ * w 3 * q)) = μ := by
      rw [← rk14, h.rk_sh (i := 0) (j := 3) (by omega) (by omega), ← rk_cj b q (w 0 * w 3)]; congr 1; rw [hv0]; group
    have h2 := Q.low v0Q (by omega)
    have h3 : Q.θ (v0 * (q⁻¹ * w 3 * q)) = Q.θ v0 := by rw [Q.hom _ v0Q _ v3.1, v3.2, mul_one]
    exact Q.ne_r (Q.C.mul_mem v0Q v3.1) (by rw [h3]; exact h2) (by rw [h1, q3])
  have fxM := p4.fixM MSt hM hf hfa
  have fx : ∀ y ∈ P.C, P.θ y = .sr a → b.rk y ≤ μ → φ y = y := fun y y1 y2 y3 =>
    (p4.fx y y1 y2).resolve_right (fun ⟨Q', _, h1, h2, _⟩ => by omega)
  have fv0 := fx v0 v0C v0θ v0rk.le
  have φq := p1.inv qC
  set Y := q * (φ q)⁻¹ with hY
  have cjY : ∀ y ∈ P.C, φ (q⁻¹ * y * q) = q⁻¹ * y * q → φ y = Y⁻¹ * y * Y := fun y hy h1 => by
    rw [p1.cj qC hy] at h1
    calc φ y = φ q * ((φ q)⁻¹ * φ y * φ q) * (φ q)⁻¹ := by group
      _ = _ := by rw [h1, hY]; group
  -- elements of the kernel whose product with the first element is fixed
  have fxj : ∀ j, 0 < j → j < 5 → P.θ (w j) = 1 → φ (v0 * (q⁻¹ * w j * q)) = v0 * (q⁻¹ * w j * q) → w j = Y⁻¹ * w j * Y := fun j j1 j2 h1 h2 => by
    have hj := MP (h.mem j j1 j2)
    rw [p1 _ v0C _ (qcj hj), fv0] at h2
    rw [← cjY _ hj (mul_left_cancel h2), fxM _ (h.mem j j1 j2)]
  have fx3 : ∀ j, 0 < j → j < 4 → w j = Y⁻¹ * w j * Y := fun j j1 j2 => by
    have hj := MP (h.mem j j1 (by omega))
    refine fxj j j1 (by omega) (tr3 j j1 j2) (fx _ (P.C.mul_mem v0C (qcj hj)) ?_ ?_)
    · rw [P.hom _ v0C _ (qcj hj), v0θ, turn1 hj (tr3 j j1 j2), mul_one]
    · have e : v0 * (q⁻¹ * w j * q) = q⁻¹ * (w 0 * w j) * q := by rw [hv0]; group
      rw [e, rk_cj]; exact rkj j j1 j2
  have fw0 : φ (w 0) = Y⁻¹ * w 0 * Y := cjY _ w0C fv0
  have n0' : ∀ m ∈ M, (φ (w 0))⁻¹ * m * φ (w 0) = (w 0)⁻¹ * m * w 0 := fun m hm => by
    have := fxM _ (h.n0 m hm); rw [p1.cj w0C (MP hm), fxM m hm] at this; exact this
  have s0' : φ (w 0) ^ 2 = w 0 ^ 2 := by rw [← p1.pow w0C]; exact fxM _ h.s0
  have rkL' : ∀ m ∈ M, b.rk (φ (w 0) * m) ≤ r' := fun m hm => by
    have := p3 _ (P.C.mul_mem w0C (MP hm)); rwa [p1 _ w0C _ (MP hm), fxM m hm] at this
  have rkM' : ∀ m ∈ M, b.rk m ≤ r' := fun m hm => by have := p3 _ (MP hm); rwa [fxM m hm] at this
  -- regularity of the middle part
  have back : ∀ w' : ℕ → B, ∀ x', (∀ j, 0 < j → j < 5 → w' j = w j) → Ccj w' x' M → Reg w' → Reg w := fun w' x' e h' hr' => by
    rw [h'.reg_sh] at hr'; rw [h.reg_sh]
    unfold Reg at hr' ⊢
    simpa only [e _ (by omega : 0 < 0 + 1) (by omega), e _ (by omega : 0 < 1 + 1) (by omega), e _ (by omega : 0 < 2 + 1) (by omega), e _ (by omega : 0 < 3 + 1) (by omega)] using hr'
  by_cases c4 : P.θ (w 4) = 1
  · -- only the first element changes
    have w4M := h.mem 4 (by omega) (by omega)
    have w4C := MP w4M
    have e4 : v0 * (q⁻¹ * w 4 * q) = q⁻¹ * (w 0 * w 4) * q := by rw [hv0]; group
    have f4 := fxj 4 (by omega) (by omega) c4 ((p4.fx _ (P.C.mul_mem v0C (qcj w4C)) (by rw [P.hom _ v0C _ (qcj w4C), v0θ, turn1 w4C c4, mul_one])).resolve_right (fun ⟨Q', o1, o2, o3, o4, o5⟩ =>
      bad c4 Q' o1 o2.le (o5 _ w4M c4) o4 o3))
    let w' : ℕ → B := fun j => if j = 0 then φ (w 0) else w j
    have h' : Ccj w' (Y⁻¹ * x) M :=
      { fin := h.fin
        cj := fun j hj => by
          have key : ∀ z, (Y⁻¹ * x)⁻¹ * (Y⁻¹ * z * Y) * (Y⁻¹ * x) = x⁻¹ * z * x := fun z => by group
          show (if j + 1 = 0 then φ (w 0) else w (j + 1)) = (Y⁻¹ * x)⁻¹ * (if j = 0 then φ (w 0) else w j) * (Y⁻¹ * x)
          rw [if_neg (by omega), h.cj j hj]
          by_cases j0 : j = 0
          · subst j0; rw [if_pos rfl, fw0, key]
          · rw [if_neg j0]
            have : w j = Y⁻¹ * w j * Y := by
              by_cases j4 : j = 4
              · subst j4; exact f4
              · exact fx3 j (by omega) (by omega)
            nth_rw 2 [this]; rw [key]
        mem := fun j h1 h2 => by show (if j = 0 then _ else _) ∈ M; rw [if_neg (by omega)]; exact h.mem j h1 h2
        s0 := by show φ (w 0) ^ 2 ∈ M; rw [s0']; exact h.s0
        s5 := h.s5
        n0 := fun m hm => by show (φ (w 0))⁻¹ * m * φ (w 0) ∈ M; rw [n0' m hm]; exact h.n0 m hm
        n5 := h.n5 }
    refine ⟨w', _, h', back w' _ (fun j h1 h2 => if_neg (by omega)) h', ?_, le_rfl⟩
    rw [hPr]; exact lt_of_le_of_lt (mr_two (u := φ (w 0)) rkM' rkL') p2
  · -- both ends change
    have w4M := h.mem 4 (by omega) (by omega)
    have w4C := MP w4M
    have c4 : P.θ (w 4) = .sr a := (MSt w4M).2.resolve_left c4
    have topA : b.rk (w 0 * w 4) = P.r := P.top (P.C.mul_mem w0C w4C) (i := a - a') (fun e => haa (by linear_combination -e)) (by rw [P.hom _ w0C _ w4C, ha', c4, sr_mul_sr])
    set R := two M (w 5) h.n5 h.s5 with hR
    have MR : M ≤ R := le_two
    have wR : ∀ j, j < 5 → w (j + 1) ∈ R := fun j hj => by
      by_cases j4 : j = 4
      · subst j4; exact mem_two
      · exact MR (h.mem _ (by omega) (by omega))
    obtain ⟨P', hRP, htP'⟩ := complete (b := b) R (two_fin h.fin _ h.n5 h.s5) (fun e => hMne (le_bot_iff.mp (e ▸ MR)))
    have hPP : P'.r = P.r := by
      have h1 := mr_top P' hRP htP'
      have h2 := mr_le b (R.mul_mem (wR 0 (by omega)) (wR 4 (by omega)))
      rw [h.rk_sh (i := 0) (j := 4) (by omega) (by omega), topA] at h2
      omega
    have xA : ∀ f ∈ A, x⁻¹ * f * x ∈ P'.C := cl_cj (by rintro _ ⟨j, hj, rfl⟩; have hj : j ≤ 4 := hj; rw [cjw j (by omega)]; exact hRP (wR j (by omega)))
    obtain ⟨t, t1, t2⟩ := b.cnj P.cp (by rw [← hPP]; exact P'.cp) A (AL.trans hLP) ⟨_, A.mul_mem (wA 0 (by omega)) (wA 4 le_rfl), topA⟩ x xA
    have ct : ∀ j, j < 5 → w (j + 1) = t⁻¹ * w j * t := fun j hj => by rw [h.cj j hj, t1 _ (wA j (by omega))]
    have tC : ∀ {y}, y ∈ P'.C → t * y * t⁻¹ ∈ P.C := fun {y} hy => by
      have e : t⁻¹ * (t * y * t⁻¹) * t = y := by group
      exact (t2 _).mpr (by rw [e]; exact hy)
    have rkt : ∀ y, b.rk (t * y * t⁻¹) = b.rk y := fun y => b.rk_conj t y
    have MP' : M ≤ P'.C := MR.trans hRP
    have tw : ∀ j, j < 5 → t * w (j + 1) * t⁻¹ = w j := fun j hj => by rw [ct j hj]; group
    -- the normal part, moved by `t`
    have tM : ∀ m ∈ M, P.θ (t * m * t⁻¹) = 1 ∨ P.θ (t * m * t⁻¹) = .sr a' := fun m hm => by
      have := P.low_grp (F := M.map (MulAut.conj t).toMonoidHom) (by rintro _ ⟨m, hm, rfl⟩; exact tC (MP' hm)) (by
        rintro _ ⟨m, hm, rfl⟩; have h1 := rkt m; have h2 := Mlow m hm; show b.rk (t * m * t⁻¹) ≠ _; rw [h1]; exact h2) ⟨w 1, w1M, tw 0 (by omega)⟩ ha'
      exact (this ⟨m, hm, rfl⟩).2
    set z := q⁻¹ * t with hz
    have zC : ∀ {y}, y ∈ P'.C → z * y * z⁻¹ ∈ P.C := fun {y} hy => by
      have : z * y * z⁻¹ = q⁻¹ * (t * y * t⁻¹) * q := by rw [hz]; group
      rw [this]; exact qcj (tC hy)
    have zeq : ∀ y, z * y * z⁻¹ = q⁻¹ * (t * y * t⁻¹) * q := fun y => by rw [hz]; group
    have rkz : ∀ y, b.rk (z * y * z⁻¹) = b.rk y := fun y => b.rk_conj z y
    have fz1 : ∀ m ∈ M, P.θ (t * m * t⁻¹) = .sr a' → φ (z * m * z⁻¹) = z * m * z⁻¹ := fun m hm h1 =>
      fx _ (zC (MP' hm)) (by rw [zeq]; exact turn (tC (MP' hm)) h1) (by rw [rkz]; exact hM m hm)
    have fz : ∀ m ∈ M, φ (z * m * z⁻¹) = z * m * z⁻¹ := fun m hm => by
      rcases tM m hm with h1 | h1
      · have e1 : P.θ (t * w 1 * t⁻¹) = .sr a' := by rw [tw 0 (by omega)]; exact ha'
        have h2 := fz1 _ (M.mul_mem hm w1M) (by
          have : t * (m * w 1) * t⁻¹ = (t * m * t⁻¹) * (t * w 1 * t⁻¹) := by group
          rw [this, P.hom _ (tC (MP' hm)) _ (tC (MP' w1M)), h1, e1, one_mul])
        have e2 : z * (m * w 1) * z⁻¹ = (z * m * z⁻¹) * (z * w 1 * z⁻¹) := by group
        rw [e2, p1 _ (zC (MP' hm)) _ (zC (MP' w1M)), fz1 _ w1M e1] at h2; exact mul_right_cancel h2
      · exact fz1 m hm h1
    let χ : B → B := fun y => z⁻¹ * φ (z * y * z⁻¹) * z
    have χh : HomOn P'.C χ := fun y hy y' hy' => by
      show z⁻¹ * φ (z * (y * y') * z⁻¹) * z = z⁻¹ * φ (z * y * z⁻¹) * z * (z⁻¹ * φ (z * y' * z⁻¹) * z)
      have : z * (y * y') * z⁻¹ = (z * y * z⁻¹) * (z * y' * z⁻¹) := by group
      rw [this, p1 _ (zC hy) _ (zC hy')]; group
    have χM : ∀ m ∈ M, χ m = m := fun m hm => by show z⁻¹ * φ (z * m * z⁻¹) * z = m; rw [fz m hm]; group
    have χr : ∀ y ∈ P'.C, b.rk (χ y) ≤ r' := fun y hy => by show b.rk (z⁻¹ * _ * z) ≤ _; rw [rk_cj]; exact p3 _ (zC hy)
    have w5C : w 5 ∈ P'.C := hRP mem_two
    have χ5 : χ (w 5) = (Y⁻¹ * t)⁻¹ * w 4 * (Y⁻¹ * t) := by
      show z⁻¹ * φ (z * w 5 * z⁻¹) * z = _
      rw [zeq, tw 4 (by omega), p1.cj qC w4C, fxM _ w4M, hz, hY]; group
    have n5' : ∀ m ∈ M, (χ (w 5))⁻¹ * m * χ (w 5) = (w 5)⁻¹ * m * w 5 := fun m hm => by
      have := χM _ (h.n5 m hm); rw [χh.cj w5C (MP' hm), χM m hm] at this; exact this
    let w' : ℕ → B := fun j => if j = 0 then φ (w 0) else if j = 5 then χ (w 5) else w j
    have e0 : w' 0 = φ (w 0) := rfl
    have e5 : w' 5 = χ (w 5) := rfl
    have em : ∀ j, 0 < j → j < 5 → w' j = w j := fun j h1 h2 => by show (if j = 0 then _ else if j = 5 then _ else _) = _; rw [if_neg (by omega), if_neg (by omega)]
    have h' : Ccj w' (Y⁻¹ * t) M :=
      { fin := h.fin
        cj := fun j hj => by
          have key : ∀ y, (Y⁻¹ * t)⁻¹ * (Y⁻¹ * y * Y) * (Y⁻¹ * t) = t⁻¹ * y * t := fun y => by group
          by_cases j4 : j = 4
          · subst j4; rw [e5, em 4 (by omega) (by omega), χ5]
          rw [em (j + 1) (by omega) (by omega), ct j hj]
          by_cases j0 : j = 0
          · subst j0; rw [e0, fw0, key]
          · rw [em j (by omega) hj]; nth_rw 2 [fx3 j (by omega) (by omega)]; rw [key]
        mem := fun j h1 h2 => by rw [em j h1 h2]; exact h.mem j h1 h2
        s0 := by rw [e0, s0']; exact h.s0
        s5 := by rw [e5, ← χh.pow w5C, χM _ h.s5]; exact h.s5
        n0 := fun m hm => by rw [e0, n0' m hm]; exact h.n0 m hm
        n5 := fun m hm => by rw [e5, n5' m hm]; exact h.n5 m hm }
    refine ⟨w', _, h', back w' _ em h', ?_, ?_⟩
    · rw [hPr]; exact lt_of_le_of_lt (mr_two (u := φ (w 0)) rkM' rkL') p2
    · have h1 := mr_top P' hRP htP'
      have h2 : mr b (two M (w' 5) h'.n5 h'.s5) ≤ r' := mr_two (u := χ (w 5)) rkM' (fun m hm => by
        have := χr _ (P'.C.mul_mem w5C (MP' hm)); rwa [χh _ w5C _ (MP' hm), χM m hm] at this)
      omega

/-- Every chain of six conjugates is regular. -/
theorem all_reg : ∀ (N k : ℕ) (w : ℕ → B) (x : B) (M : Subgroup B) (h : Ccj w x M),
    mr b (two M (w 0) h.n0 h.s0) + mr b (two M (w 5) h.n5 h.s5) = N → Nat.card M = k → Reg w := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro w x M h hN hk
  by_contra hr
  -- a smaller normal part
  have hmin : ∀ M' ≤ M, Ccj w x M' → M' = M := fun M' hM' h' => by
    by_contra hne
    have fM := h.fin
    have hc : Nat.card M' < Nat.card M := by
      have := Set.ncard_lt_ncard (s := (M' : Set B)) (t := (M : Set B)) (SetLike.coe_ssubset_coe.mpr (lt_of_le_of_ne hM' hne)) (Set.toFinite _)
      rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
    have r1 := mr_mono b (two_mono (u := w 0) (h1 := h.n0) (h2 := h.s0) (h1' := h'.n0) (h2' := h'.s0) hM')
    have r2 := mr_mono b (two_mono (u := w 5) (h1 := h.n5) (h2 := h.s5) (h1' := h'.n5) (h2' := h'.s5) hM')
    rcases Nat.lt_or_ge (mr b (two M' (w 0) h'.n0 h'.s0) + mr b (two M' (w 5) h'.n5 h'.s5)) N with h1 | h1
    · exact hr (ihN _ h1 _ w x M' h' rfl rfl)
    · exact hr (ihk _ (by omega) w x M' h' (by omega) rfl)
  rcases le_total (mr b (two M (w 5) h.n5 h.s5)) (mr b (two M (w 0) h.n0 h.s0)) with hle | hle
  · obtain ⟨w', x', h', b1, b2, b3⟩ := chain_reduce h8 h0 h hr hmin hle
    exact hr (b1 (ihN _ (by omega) _ w' x' M h' rfl rfl))
  · obtain ⟨w', x', h', b1, b2, b3⟩ := chain_reduce (b := b) h8 h0 h.rev (fun hc => hr (h.reg_rev hc)) (fun M' hM' hc => hmin M' hM' (by
      have := hc.rev
      rw [inv_inv] at this
      exact { fin := this.fin, cj := h.cj, mem := fun j h1 h2 => by have := this.mem j h1 h2; simp only at this; rwa [show 5 - (5 - j) = j by omega] at this
              s0 := hc.s5, s5 := hc.s0, n0 := hc.n5, n5 := hc.n0 })) hle
    exact hr (h.reg_rev (b1 (ihN _ (by simp only [Nat.sub_zero, Nat.sub_self] at b2 b3; omega) _ w' x' M h' rfl rfl)))

end main

/-- The recurrence holds when 8 divides `n`. -/
theorem sixConj {n : ℕ} (h8 : 8 ∣ n) (h0 : 0 < n) : SixConj n := by
  intro B _ b x w ⟨F, hF, h⟩
  let v : ℕ → B := fun j => (x ^ j)⁻¹ * w * x ^ j
  have hv : ∀ j, j < 6 → v j ∈ F := h
  have := all_reg (b := b) h8 h0 _ _ v x F
    { fin := hF
      cj := fun j _ => by show (x ^ (j + 1))⁻¹ * w * x ^ (j + 1) = _; rw [pow_succ]; show _ = x⁻¹ * ((x ^ j)⁻¹ * w * x ^ j) * x; group
      mem := fun j _ h2 => hv j (by omega)
      s0 := F.pow_mem (hv 0 (by omega)) 2
      s5 := F.pow_mem (hv 5 (by omega)) 2
      n0 := fun m hm => F.mul_mem (F.mul_mem (F.inv_mem (hv 0 (by omega))) hm) (hv 0 (by omega))
      n5 := fun m hm => F.mul_mem (F.mul_mem (F.inv_mem (hv 5 (by omega))) hm) (hv 5 (by omega)) } rfl rfl
  have h1 : (x ^ 3)⁻¹ * w * x ^ 3 = (x ^ 1)⁻¹ * w * x ^ 1 * ((x ^ 0)⁻¹ * w * x ^ 0)⁻¹ * ((x ^ 2)⁻¹ * w * x ^ 2) := this
  rw [h1]; simp only [pow_one, pow_zero, inv_one, one_mul, mul_one]

end EB
