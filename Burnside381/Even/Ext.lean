import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Homomorphisms on subgroups, and their extension over dihedral and cyclic quotients. -/
namespace EB
variable {B B' : Type} [Group B] [Group B']

/-- `φ` is multiplicative on `E`. -/
def HomOn (E : Subgroup B) (φ : B → B') : Prop := ∀ x ∈ E, ∀ y ∈ E, φ (x * y) = φ x * φ y

theorem HomOn.one {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) : φ 1 = 1 := by
  have := h 1 E.one_mem 1 E.one_mem
  rw [mul_one] at this; exact (mul_eq_left.mp this.symm)
theorem HomOn.inv {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) {x : B} (hx : x ∈ E) : φ x⁻¹ = (φ x)⁻¹ := by
  have := h x⁻¹ (E.inv_mem hx) x hx
  rw [inv_mul_cancel, h.one] at this; exact (inv_eq_of_mul_eq_one_left this.symm).symm
theorem HomOn.pow {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) {x : B} (hx : x ∈ E) (k : ℕ) : φ (x ^ k) = φ x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, h.one]
  | succ k ih => rw [pow_succ, h _ (E.pow_mem hx k) _ hx, ih, pow_succ]
theorem HomOn.zpow {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) {x : B} (hx : x ∈ E) (k : ℤ) : φ (x ^ k) = φ x ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, h.pow hx]
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.inv (E.pow_mem hx n), h.pow hx]
theorem HomOn.mono {E E' : Subgroup B} {φ : B → B'} (h : HomOn E φ) (h' : E' ≤ E) : HomOn E' φ :=
  fun x hx y hy => h x (h' hx) y (h' hy)
theorem HomOn.id (E : Subgroup B) : HomOn E (fun x => x) := fun _ _ _ _ => rfl

/-- The image. -/
def HomOn.im {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) : Subgroup B' where
  carrier := {z | ∃ x ∈ E, φ x = z}
  mul_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, E.mul_mem hx hy, h x hx y hy⟩
  one_mem' := ⟨1, E.one_mem, h.one⟩
  inv_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x⁻¹, E.inv_mem hx, h.inv hx⟩

theorem HomOn.im_fin {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) (hE : Finite E) : Finite h.im := by
  have : (Set.Finite (φ '' (E : Set B))) := (Set.toFinite (E : Set B)).image φ
  exact Set.Finite.to_subtype (s := (h.im : Set B')) (this.subset (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩))

section graph
variable {E K : Subgroup B}

/-- A multiplicative functional relation gives a homomorphism. -/
theorem of_graph (Γ : B → B' → Prop) (h1 : ∀ e ∈ E, ∃ z, Γ e z) (h2 : ∀ {e z z'}, Γ e z → Γ e z' → z = z')
    (h3 : ∀ {x y z w}, Γ x z → Γ y w → Γ (x * y) (z * w)) : ∃ φ : B → B', HomOn E φ ∧ ∀ e ∈ E, Γ e (φ e) := by
  classical
  refine ⟨fun e => if h : ∃ z, Γ e z then h.choose else 1, ?_, ?_⟩
  · intro x hx y hy
    have ex := h1 x hx; have ey := h1 y hy; have exy := h1 _ (E.mul_mem hx hy)
    simp only [dif_pos ex, dif_pos ey, dif_pos exy]
    exact h2 exy.choose_spec (h3 ex.choose_spec ey.choose_spec)
  · intro e he
    simp only [dif_pos (h1 e he)]; exact (h1 e he).choose_spec

/-- Extension over a cyclic quotient. -/
theorem ext_cy {c : B} (gen : ∀ e ∈ E, ∃ i : ℤ, ∃ k ∈ K, e = c ^ i * k)
    {f : B → B'} (hf : HomOn K f) {c₁ : B'} (n1 : ∀ k ∈ K, c⁻¹ * k * c ∈ K ∧ f (c⁻¹ * k * c) = c₁⁻¹ * f k * c₁)
    (n2 : ∀ k ∈ K, c * k * c⁻¹ ∈ K) (hT : ∀ i : ℤ, c ^ i ∈ K → f (c ^ i) = c₁ ^ i) :
    ∃ φ : B → B', HomOn E φ ∧ (∀ k ∈ K, k ∈ E → φ k = f k) ∧ (c ∈ E → φ c = c₁) ∧ ∀ e ∈ E, ∃ i : ℤ, ∃ k ∈ K, e = c ^ i * k ∧ φ e = c₁ ^ i * f k := by
  have n2' : ∀ k ∈ K, f (c * k * c⁻¹) = c₁ * f k * c₁⁻¹ := fun k hk => by
    have := (n1 _ (n2 k hk)).2
    have e : c⁻¹ * (c * k * c⁻¹) * c = k := by group
    rw [e] at this; rw [this]; group
  have cj : ∀ (j : ℤ), ∀ k ∈ K, c ^ (-j) * k * c ^ j ∈ K ∧ f (c ^ (-j) * k * c ^ j) = c₁ ^ (-j) * f k * c₁ ^ j := by
    intro j
    induction j using Int.induction_on with
    | zero => intro k hk; simpa using hk
    | succ j ih =>
      intro k hk
      obtain ⟨i1, i2⟩ := ih k hk
      have := n1 _ i1
      have e : c ^ (-(j + 1 : ℤ)) * k * c ^ (j + 1 : ℤ) = c⁻¹ * (c ^ (-(j : ℤ)) * k * c ^ (j : ℤ)) * c := by
        rw [zpow_neg, zpow_neg, zpow_add_one]; group
      rw [e]; refine ⟨this.1, ?_⟩
      rw [this.2, i2, zpow_neg, zpow_neg, zpow_add_one]; group
    | pred j ih =>
      intro k hk
      obtain ⟨i1, i2⟩ := ih k hk
      have e : c ^ (-(-(j : ℤ) - 1)) * k * c ^ (-(j : ℤ) - 1) = c * (c ^ (-(-(j : ℤ))) * k * c ^ (-(j : ℤ))) * c⁻¹ := by
        rw [neg_sub, sub_neg_eq_add, neg_neg, add_comm, zpow_add, zpow_sub, zpow_one]; group
      rw [e]; refine ⟨n2 _ i1, ?_⟩
      rw [n2' _ i1, i2]; group
  obtain ⟨φ, h1, h2⟩ := of_graph (E := E) (fun e z => ∃ i : ℤ, ∃ k ∈ K, e = c ^ i * k ∧ z = c₁ ^ i * f k)
    (fun e he => by obtain ⟨i, k, hk, h⟩ := gen e he; exact ⟨_, i, k, hk, h, rfl⟩)
    (by
      rintro e _ _ ⟨i, k, hk, h1, rfl⟩ ⟨j, l, hl, h2, rfl⟩
      have h3 : c ^ (i - j) = l * k⁻¹ := by
        rw [h1] at h2
        calc c ^ (i - j) = c ^ (-j) * (c ^ i * k) * k⁻¹ := by rw [sub_eq_neg_add, zpow_add]; group
          _ = l * k⁻¹ := by rw [h2]; group
      have h4 := hT (i - j) (by rw [h3]; exact K.mul_mem hl (K.inv_mem hk))
      rw [h3, hf _ hl _ (K.inv_mem hk), hf.inv hk] at h4
      calc c₁ ^ i * f k = c₁ ^ j * c₁ ^ (i - j) * f k := by rw [← zpow_add]; congr 2; ring
        _ = c₁ ^ j * f l := by rw [← h4]; group)
    (by
      rintro x y _ _ ⟨i, k, hk, rfl, rfl⟩ ⟨j, l, hl, rfl, rfl⟩
      obtain ⟨c1, c2⟩ := cj j k hk
      refine ⟨i + j, _, K.mul_mem c1 hl, ?_, ?_⟩
      · rw [zpow_add]; group
      · rw [hf _ c1 _ hl, c2, zpow_add]; group)
  refine ⟨φ, h1, fun k hk hkE => ?_, fun hc => ?_, h2⟩
  · obtain ⟨i, l, hl, e1, e2⟩ := h2 k hkE
    have h3 : c ^ i = k * l⁻¹ := by rw [e1]; group
    have h4 := hT i (by rw [h3]; exact K.mul_mem hk (K.inv_mem hl))
    rw [h3, hf _ hk _ (K.inv_mem hl), hf.inv hl] at h4
    rw [e2, ← h4]; group
  · obtain ⟨i, l, hl, e1, e2⟩ := h2 c hc
    have h3 : c ^ (1 - i) = l := by rw [sub_eq_neg_add, zpow_add, zpow_one]; nth_rw 2 [e1]; group
    have h4 := hT (1 - i) (by rw [h3]; exact hl)
    rw [h3] at h4
    rw [e2, h4, ← zpow_add]; simp

/-- Extension over a dihedral quotient. -/
theorem ext_di {a b : B} (gen : ∀ e ∈ E, ∃ i : ℤ, ∃ k ∈ K, e = (a * b) ^ i * k ∨ e = (a * b) ^ i * a * k)
    {f : B → B'} (hf : HomOn K f) {a₁ b₁ : B'}
    (na : ∀ k ∈ K, a⁻¹ * k * a ∈ K ∧ f (a⁻¹ * k * a) = a₁⁻¹ * f k * a₁) (nb : ∀ k ∈ K, b⁻¹ * k * b ∈ K ∧ f (b⁻¹ * k * b) = b₁⁻¹ * f k * b₁)
    (a2 : a ^ 2 ∈ K ∧ f (a ^ 2) = a₁ ^ 2) (b2 : b ^ 2 ∈ K ∧ f (b ^ 2) = b₁ ^ 2)
    (hT : ∀ i : ℤ, (a * b) ^ i ∈ K → f ((a * b) ^ i) = (a₁ * b₁) ^ i) (hna : ∀ i : ℤ, (a * b) ^ i * a ∉ K) :
    ∃ φ : B → B', HomOn E φ ∧ (∀ k ∈ K, k ∈ E → φ k = f k) ∧ (a ∈ E → φ a = a₁) ∧ (b ∈ E → φ b = b₁) ∧
      ∀ e ∈ E, ∃ i : ℤ, ∃ k ∈ K, (e = (a * b) ^ i * k ∧ φ e = (a₁ * b₁) ^ i * f k) ∨ (e = (a * b) ^ i * a * k ∧ φ e = (a₁ * b₁) ^ i * a₁ * f k) := by
  -- conjugation the other way
  have inv_way : ∀ {a : B} {a₁ : B'}, (∀ k ∈ K, a⁻¹ * k * a ∈ K ∧ f (a⁻¹ * k * a) = a₁⁻¹ * f k * a₁) → (a ^ 2 ∈ K ∧ f (a ^ 2) = a₁ ^ 2) →
      ∀ k ∈ K, a * k * a⁻¹ ∈ K ∧ f (a * k * a⁻¹) = a₁ * f k * a₁⁻¹ := by
    intro a a₁ na a2 k hk
    obtain ⟨h1, h2⟩ := na k hk
    have e : a * k * a⁻¹ = a ^ 2 * (a⁻¹ * k * a) * (a ^ 2)⁻¹ := by group
    rw [e]
    refine ⟨K.mul_mem (K.mul_mem a2.1 h1) (K.inv_mem a2.1), ?_⟩
    rw [hf _ (K.mul_mem a2.1 h1) _ (K.inv_mem a2.1), hf _ a2.1 _ h1, hf.inv a2.1, h2, a2.2]; group
  have na' := inv_way na a2
  have nb' := inv_way nb b2
  set c := a * b with hc
  set c₁ := a₁ * b₁ with hc₁
  have m1 : ∀ k ∈ K, c⁻¹ * k * c ∈ K ∧ f (c⁻¹ * k * c) = c₁⁻¹ * f k * c₁ := fun k hk => by
    obtain ⟨h1, h2⟩ := na k hk
    obtain ⟨h3, h4⟩ := nb _ h1
    have e : c⁻¹ * k * c = b⁻¹ * (a⁻¹ * k * a) * b := by rw [hc]; group
    rw [e, h4, h2, hc₁]; exact ⟨h3, by group⟩
  have m2 : ∀ k ∈ K, c * k * c⁻¹ ∈ K ∧ f (c * k * c⁻¹) = c₁ * f k * c₁⁻¹ := fun k hk => by
    obtain ⟨h1, h2⟩ := nb' k hk
    obtain ⟨h3, h4⟩ := na' _ h1
    have e : c * k * c⁻¹ = a * (b * k * b⁻¹) * a⁻¹ := by rw [hc]; group
    rw [e, h4, h2, hc₁]; exact ⟨h3, by group⟩
  have cj : ∀ (j : ℤ), ∀ k ∈ K, c ^ (-j) * k * c ^ j ∈ K ∧ f (c ^ (-j) * k * c ^ j) = c₁ ^ (-j) * f k * c₁ ^ j := by
    intro j
    induction j using Int.induction_on with
    | zero => intro k hk; simpa using hk
    | succ j ih =>
      intro k hk
      obtain ⟨i1, i2⟩ := ih k hk
      have := m1 _ i1
      have e : c ^ (-(j + 1 : ℤ)) * k * c ^ (j + 1 : ℤ) = c⁻¹ * (c ^ (-(j : ℤ)) * k * c ^ (j : ℤ)) * c := by
        rw [zpow_neg, zpow_neg, zpow_add_one]; group
      rw [e]; refine ⟨this.1, ?_⟩
      rw [this.2, i2, zpow_neg, zpow_neg, zpow_add_one]; group
    | pred j ih =>
      intro k hk
      obtain ⟨i1, i2⟩ := ih k hk
      have := m2 _ i1
      have e : c ^ (-(-(j : ℤ) - 1)) * k * c ^ (-(j : ℤ) - 1) = c * (c ^ (-(-(j : ℤ))) * k * c ^ (-(j : ℤ))) * c⁻¹ := by
        rw [neg_sub, sub_neg_eq_add, neg_neg, add_comm, zpow_add, zpow_sub, zpow_one]; group
      rw [e]; refine ⟨this.1, ?_⟩
      rw [this.2, i2]; group
  -- moving `a` past powers of `c`
  have base : ∃ k ∈ K, a * c = c⁻¹ * a * k ∧ a₁ * c₁ = c₁⁻¹ * a₁ * f k := by
    have h1 := K.mul_mem a2.1 b2.1
    obtain ⟨h2, h3⟩ := m2 _ h1
    obtain ⟨h4, h5⟩ := na _ h2
    refine ⟨a⁻¹ * (c * (a ^ 2 * b ^ 2) * c⁻¹) * a, h4, ?_, ?_⟩
    · rw [hc]; simp only [pow_two]; group
    · rw [h5, h3, hf _ a2.1 _ b2.1, a2.2, b2.2, hc₁]; simp only [pow_two]; group
  have base' : ∃ k ∈ K, a * c⁻¹ = c * a * k ∧ a₁ * c₁⁻¹ = c₁ * a₁ * f k := by
    obtain ⟨k, hk, h1, h2⟩ := base
    obtain ⟨h3, h4⟩ := m2 _ hk
    refine ⟨_, K.inv_mem h3, ?_, ?_⟩
    · have : c * a * (c * k * c⁻¹)⁻¹ = c * (a * c) * k⁻¹ * c⁻¹ := by group
      rw [this, h1]; group
    · rw [hf.inv h3, h4]
      have : c₁ * a₁ * (c₁ * f k * c₁⁻¹)⁻¹ = c₁ * (a₁ * c₁) * (f k)⁻¹ * c₁⁻¹ := by group
      rw [this, h2]; group
  have mv : ∀ j : ℤ, ∃ k ∈ K, a * c ^ j = c ^ (-j) * a * k ∧ a₁ * c₁ ^ j = c₁ ^ (-j) * a₁ * f k := by
    intro j
    induction j using Int.induction_on with
    | zero => exact ⟨1, K.one_mem, by simp, by simp [hf.one]⟩
    | succ j ih =>
      obtain ⟨k, hk, h1, h2⟩ := ih
      obtain ⟨l, hl, h3, h4⟩ := base
      obtain ⟨h5, h6⟩ := m1 k hk
      refine ⟨l * (c⁻¹ * k * c), K.mul_mem hl h5, ?_, ?_⟩
      · calc a * c ^ (j + 1 : ℤ) = (a * c ^ (j : ℤ)) * c := by rw [zpow_add, zpow_one]; group
          _ = c ^ (-(j : ℤ)) * (a * c) * (c⁻¹ * k * c) := by rw [h1]; group
          _ = _ := by rw [h3, neg_add, zpow_add, zpow_neg_one]; group
      · calc a₁ * c₁ ^ (j + 1 : ℤ) = (a₁ * c₁ ^ (j : ℤ)) * c₁ := by rw [zpow_add, zpow_one]; group
          _ = c₁ ^ (-(j : ℤ)) * (a₁ * c₁) * (c₁⁻¹ * f k * c₁) := by rw [h2]; group
          _ = _ := by rw [h4, neg_add, zpow_add, zpow_neg_one, hf _ hl _ h5, h6]; group
    | pred j ih =>
      obtain ⟨k, hk, h1, h2⟩ := ih
      obtain ⟨l, hl, h3, h4⟩ := base'
      obtain ⟨h5, h6⟩ := m2 k hk
      refine ⟨l * (c * k * c⁻¹), K.mul_mem hl h5, ?_, ?_⟩
      · calc a * c ^ (-(j : ℤ) - 1) = (a * c ^ (-(j : ℤ))) * c⁻¹ := by rw [zpow_sub, zpow_one]; group
          _ = c ^ (-(-(j : ℤ))) * (a * c⁻¹) * (c * k * c⁻¹) := by rw [h1]; group
          _ = _ := by rw [h3, neg_sub, sub_neg_eq_add, add_comm, neg_neg, zpow_add, zpow_one]; group
      · calc a₁ * c₁ ^ (-(j : ℤ) - 1) = (a₁ * c₁ ^ (-(j : ℤ))) * c₁⁻¹ := by rw [zpow_sub, zpow_one]; group
          _ = c₁ ^ (-(-(j : ℤ))) * (a₁ * c₁⁻¹) * (c₁ * f k * c₁⁻¹) := by rw [h2]; group
          _ = _ := by rw [h4, neg_sub, sub_neg_eq_add, add_comm, neg_neg, zpow_add, zpow_one, hf _ hl _ h5, h6]; group
  let Γ : B → B' → Prop := fun e z => ∃ i : ℤ, ∃ k ∈ K, (e = c ^ i * k ∧ z = c₁ ^ i * f k) ∨ (e = c ^ i * a * k ∧ z = c₁ ^ i * a₁ * f k)
  have uniq : ∀ {e z z'}, Γ e z → Γ e z' → z = z' := by
    rintro e z z' ⟨i, k, hk, h⟩ ⟨j, l, hl, h'⟩
    rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    · have h3 : c ^ (i - j) = l * k⁻¹ := by
        rw [h1] at h2
        calc c ^ (i - j) = c ^ (-j) * (c ^ i * k) * k⁻¹ := by rw [sub_eq_neg_add, zpow_add]; group
          _ = l * k⁻¹ := by rw [h2]; group
      have h4 := hT (i - j) (by rw [h3]; exact K.mul_mem hl (K.inv_mem hk))
      rw [h3, hf _ hl _ (K.inv_mem hk), hf.inv hk] at h4
      calc c₁ ^ i * f k = c₁ ^ j * c₁ ^ (i - j) * f k := by rw [← zpow_add]; congr 2; ring
        _ = c₁ ^ j * f l := by rw [← h4]; group
    · exfalso
      refine hna (j - i) ?_
      rw [h1] at h2
      have : c ^ (j - i) * a = k * l⁻¹ := by
        calc c ^ (j - i) * a = c ^ (-i) * (c ^ j * a * l) * l⁻¹ := by rw [sub_eq_neg_add, zpow_add]; group
          _ = k * l⁻¹ := by rw [← h2]; group
      rw [this]; exact K.mul_mem hk (K.inv_mem hl)
    · exfalso
      refine hna (i - j) ?_
      rw [h1] at h2
      have : c ^ (i - j) * a = l * k⁻¹ := by
        calc c ^ (i - j) * a = c ^ (-j) * (c ^ i * a * k) * k⁻¹ := by rw [sub_eq_neg_add, zpow_add]; group
          _ = l * k⁻¹ := by rw [h2]; group
      rw [this]; exact K.mul_mem hl (K.inv_mem hk)
    · have h3 : c ^ (i - j) = a * (l * k⁻¹) * a⁻¹ := by
        rw [h1] at h2
        calc c ^ (i - j) = c ^ (-j) * (c ^ i * a * k) * k⁻¹ * a⁻¹ := by rw [sub_eq_neg_add, zpow_add]; group
          _ = a * (l * k⁻¹) * a⁻¹ := by rw [h2]; group
      obtain ⟨h5, h6⟩ := na' _ (K.mul_mem hl (K.inv_mem hk))
      have h4 := hT (i - j) (by rw [h3]; exact h5)
      rw [h3, h6, hf _ hl _ (K.inv_mem hk), hf.inv hk] at h4
      calc c₁ ^ i * a₁ * f k = c₁ ^ j * c₁ ^ (i - j) * a₁ * f k := by rw [← zpow_add]; congr 3; ring
        _ = c₁ ^ j * a₁ * f l := by rw [← h4]; group
  have mul : ∀ {x y z w}, Γ x z → Γ y w → Γ (x * y) (z * w) := by
    rintro x y z w ⟨i, k, hk, h⟩ ⟨j, l, hl, h'⟩
    obtain ⟨c1, c2⟩ := cj j k hk
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨i + j, _, K.mul_mem c1 hl, Or.inl ⟨?_, ?_⟩⟩
      · rw [zpow_add]; group
      · rw [hf _ c1 _ hl, c2, zpow_add]; group
    · obtain ⟨d1, d2⟩ := na _ c1
      refine ⟨i + j, _, K.mul_mem d1 hl, Or.inr ⟨?_, ?_⟩⟩
      · rw [zpow_add]; group
      · rw [hf _ d1 _ hl, d2, c2, zpow_add]; group
    · obtain ⟨m, hm, e1, e2⟩ := mv j
      refine ⟨i - j, _, K.mul_mem hm (K.mul_mem c1 hl), Or.inr ⟨?_, ?_⟩⟩
      · calc c ^ i * a * k * (c ^ j * l) = c ^ i * (a * c ^ j) * (c ^ (-j) * k * c ^ j * l) := by group
          _ = _ := by rw [e1, sub_eq_add_neg, zpow_add]; group
      · calc c₁ ^ i * a₁ * f k * (c₁ ^ j * f l) = c₁ ^ i * (a₁ * c₁ ^ j) * (c₁ ^ (-j) * f k * c₁ ^ j * f l) := by group
          _ = _ := by rw [e2, hf _ hm _ (K.mul_mem c1 hl), hf _ c1 _ hl, c2, sub_eq_add_neg, zpow_add]; group
    · obtain ⟨m, hm, e1, e2⟩ := mv j
      obtain ⟨d1, d2⟩ := na _ (K.mul_mem hm c1)
      refine ⟨i - j, _, K.mul_mem a2.1 (K.mul_mem d1 hl), Or.inl ⟨?_, ?_⟩⟩
      · calc c ^ i * a * k * (c ^ j * a * l) = c ^ i * (a * c ^ j) * (c ^ (-j) * k * c ^ j) * a * l := by group
          _ = _ := by rw [e1, sub_eq_add_neg, zpow_add]; group
      · calc c₁ ^ i * a₁ * f k * (c₁ ^ j * a₁ * f l) = c₁ ^ i * (a₁ * c₁ ^ j) * (c₁ ^ (-j) * f k * c₁ ^ j) * a₁ * f l := by group
          _ = _ := by rw [e2, hf _ a2.1 _ (K.mul_mem d1 hl), hf _ d1 _ hl, d2, hf _ hm _ c1, c2, a2.2, sub_eq_add_neg, zpow_add]; group
  obtain ⟨φ, h1, h2⟩ := of_graph (E := E) Γ
    (fun e he => by
      obtain ⟨i, k, hk, h | h⟩ := gen e he
      · exact ⟨_, i, k, hk, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨_, i, k, hk, Or.inr ⟨h, rfl⟩⟩) uniq mul
  refine ⟨φ, h1, fun k hk hkE => uniq (h2 k hkE) ⟨0, k, hk, Or.inl ⟨by simp, by simp⟩⟩,
    fun ha => uniq (h2 a ha) ⟨0, 1, K.one_mem, Or.inr ⟨by simp, by simp [hf.one]⟩⟩, fun hb => ?_, h2⟩
  refine uniq (h2 b hb) ⟨-1, b ^ 2, b2.1, Or.inr ⟨?_, ?_⟩⟩
  · rw [hc]; simp only [pow_two]; group
  · rw [b2.2, hc₁]; simp only [pow_two]; group

end graph
end EB
