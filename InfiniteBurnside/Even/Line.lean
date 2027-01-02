import InfiniteBurnside.Even.Sect
import InfiniteBurnside.Even.Burn

/-! The stabilizer of a line, mapped to a finite group. Consequences for powers and half-turns. -/
namespace EB
namespace Rot
variable {G O : Type} [Group G] [MulAction G O] {n : ℕ} (R : Rot G O (2 * n))

/-- The elements that preserve `X` and all readings on `X`. -/
def Kx (X : O) : Subgroup G where
  carrier := {g | g • X = X ∧ ∀ z, z ≠ X → R.p X (g • z) = R.p X z}
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨by rw [mul_smul, h1, g1], fun z hz => ?_⟩
    have : h • z ≠ X := fun h' => hz (by rw [← h1] at h'; exact smul_left_cancel h h')
    rw [mul_smul, g2 _ this, h2 z hz]
  one_mem' := ⟨one_smul _ _, fun z _ => by rw [one_smul]⟩
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    refine ⟨inv_smul_eq_iff.mpr g1.symm, fun z hz => ?_⟩
    have : g⁻¹ • z ≠ X := fun h => hz (by rw [inv_smul_eq_iff] at h; rw [h, g1])
    have := g2 _ this
    rw [smul_inv_smul] at this; exact this.symm

/-- Laps: every line has an element that moves its readings by one lap, and only finitely many elements fix it pointwise. -/
structure Lap : Prop where
  t : ∀ X, R.L X → ∃ t : G, t • X = X ∧ (∀ z, z ≠ X → R.p X (t • z) = R.p X z + 4) ∧ R.ρ X = t ^ n
  fin : ∀ X, R.L X → Finite (R.Kx X)
  ne : ∀ X, R.L X → ∃ z, z ≠ X

variable {R}

/-- `g` moves the readings on `X` by `4 * c`, that is `c` laps. -/
def Tr (R : Rot G O (2 * n)) (X : O) (g : G) (c : ℤ) : Prop := g • X = X ∧ ∀ z, z ≠ X → R.p X (g • z) = R.p X z + 4 * c
/-- `g` reflects the readings on `X` at `c`. -/
def Rf (R : Rot G O (2 * n)) (X : O) (g : G) (c : ℤ) : Prop := g • X = X ∧ ∀ z, z ≠ X → R.p X (g • z) = -R.p X z + 4 * c

theorem nX {X z : O} {g : G} (hg : g • X = X) (hz : z ≠ X) : g • z ≠ X := fun h => hz (by rw [← hg] at h; exact smul_left_cancel g h)

theorem Tr.mul {X : O} {g h : G} {c d : ℤ} (a : Tr R X g c) (b : Tr R X h d) : Tr R X (g * h) (c + d) :=
  ⟨by rw [mul_smul, b.1, a.1], fun z hz => by rw [mul_smul, a.2 _ (nX b.1 hz), b.2 z hz]; ring⟩
theorem Tr.mulR {X : O} {g h : G} {c d : ℤ} (a : Tr R X g c) (b : Rf R X h d) : Rf R X (g * h) (c + d) :=
  ⟨by rw [mul_smul, b.1, a.1], fun z hz => by rw [mul_smul, a.2 _ (nX b.1 hz), b.2 z hz]; ring⟩
theorem Rf.mulT {X : O} {g h : G} {c d : ℤ} (a : Rf R X g c) (b : Tr R X h d) : Rf R X (g * h) (c - d) :=
  ⟨by rw [mul_smul, b.1, a.1], fun z hz => by rw [mul_smul, a.2 _ (nX b.1 hz), b.2 z hz]; ring⟩
theorem Rf.mul {X : O} {g h : G} {c d : ℤ} (a : Rf R X g c) (b : Rf R X h d) : Tr R X (g * h) (c - d) :=
  ⟨by rw [mul_smul, b.1, a.1], fun z hz => by rw [mul_smul, a.2 _ (nX b.1 hz), b.2 z hz]; ring⟩
theorem Tr.one (X : O) : Tr R X 1 0 := ⟨one_smul _ _, fun z _ => by rw [one_smul]; ring⟩
theorem inv_fix {X : O} {g : G} (h : g • X = X) : g⁻¹ • X = X := inv_smul_eq_iff.mpr h.symm
theorem Tr.inv {X : O} {g : G} {c : ℤ} (a : Tr R X g c) : Tr R X g⁻¹ (-c) :=
  ⟨inv_fix a.1, fun z hz => by have := a.2 _ (nX (inv_fix a.1) hz); rw [smul_inv_smul] at this; linarith⟩
theorem Rf.inv {X : O} {g : G} {c : ℤ} (a : Rf R X g c) : Rf R X g⁻¹ c :=
  ⟨inv_fix a.1, fun z hz => by have := a.2 _ (nX (inv_fix a.1) hz); rw [smul_inv_smul] at this; linarith⟩
theorem Tr.npow {X : O} {g : G} {c : ℤ} (a : Tr R X g c) (k : ℕ) : Tr R X (g ^ k) (k * c) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact Tr.one X
  | succ k ih => rw [pow_succ]; have := ih.mul a; have e : ((k + 1 : ℕ) : ℤ) * c = k * c + c := by push_cast; ring
                 rw [e]; exact this
theorem Tr.zpow {X : O} {g : G} {c : ℤ} (a : Tr R X g c) (k : ℤ) : Tr R X (g ^ k) (k * c) := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]; exact a.npow m
  · rw [zpow_neg, zpow_natCast, neg_mul]; exact (a.npow m).inv
theorem Tr.kx {X : O} {g : G} : Tr R X g 0 ↔ g ∈ R.Kx X :=
  ⟨fun h => ⟨h.1, fun z hz => by rw [h.2 z hz]; ring⟩, fun h => ⟨h.1, fun z hz => by rw [h.2 z hz]; ring⟩⟩

theorem tr_or_rf {X : O} (hX : R.L X) {g : G} (hg : g • X = X) : (∃ c, Tr R X g c) ∨ (∃ c, Rf R X g c) := by
  obtain ⟨ε, c, h | h, h2⟩ := R.act_line hX hg
  · exact Or.inl ⟨c, hg, fun z hz => by rw [h2 z hz, h]; ring⟩
  · exact Or.inr ⟨c, hg, fun z hz => by rw [h2 z hz, h]; ring⟩

variable (hl : R.Lap)
include hl

theorem Tr.uniq {X : O} (hX : R.L X) {g : G} {c d : ℤ} (a : Tr R X g c) (b : Tr R X g d) : c = d := by
  obtain ⟨z, hz⟩ := hl.ne X hX
  have := a.2 z hz; have := b.2 z hz; omega
theorem Rf.uniq {X : O} (hX : R.L X) {g : G} {c d : ℤ} (a : Rf R X g c) (b : Rf R X g d) : c = d := by
  obtain ⟨z, hz⟩ := hl.ne X hX
  have := a.2 z hz; have := b.2 z hz; omega
theorem no_tr_rf {X : O} (hX : R.L X) {g : G} {c d : ℤ} (a : Tr R X g c) (b : Rf R X g d) : False := by
  obtain ⟨z, hz⟩ := hl.ne X hX
  obtain ⟨t, h1, h2, _⟩ := hl.t X hX
  have e1 := a.2 z hz; have e2 := b.2 z hz
  have e3 := a.2 _ (nX h1 hz); have e4 := b.2 _ (nX h1 hz)
  rw [h2 z hz] at e3 e4; omega

variable (b : Brn G n)
include b

/-- The stabilizer of a line has a homomorphism to a finite group that is the identity on the pointwise stabilizer. -/
theorem line_hom {X : O} (hX : R.L X) : ∃ (ψ : G → G) (C : Subgroup G), Finite C ∧ HomOn (MulAction.stabilizer G X) ψ ∧
    (∀ k ∈ R.Kx X, ψ k = k) ∧ ∀ g ∈ MulAction.stabilizer G X, ψ g ∈ C := by
  obtain ⟨t, t1, t2, _⟩ := hl.t X hX
  have tT : Tr R X t 1 := ⟨t1, fun z hz => by rw [t2 z hz]; ring⟩
  have tk : ∀ k : ℤ, Tr R X (t ^ k) k := fun k => by have := tT.zpow k; rwa [mul_one] at this
  obtain ⟨C, hC, hKC, e1, e2⟩ := b.hull _ (hl.fin X hX)
  have nor : ∀ g : G, g • X = X → ∀ k ∈ R.Kx X, g⁻¹ * k * g ∈ R.Kx X := fun g hg k hk => by
    rw [← Tr.kx] at hk ⊢
    rcases tr_or_rf hX hg with ⟨c, h⟩ | ⟨c, h⟩
    · have := (h.inv.mul hk).mul h; rwa [show -c + 0 + c = 0 by ring] at this
    · have := (h.inv.mulT hk).mul h; rwa [show c - 0 - c = 0 by ring] at this
  have kE : R.Kx X ≤ MulAction.stabilizer G X := fun k hk => hk.1
  have pow0 : ∀ i : ℤ, t ^ i ∈ R.Kx X → i = 0 := fun i hi => (tk i).uniq hl hX (Tr.kx.mpr hi)
  by_cases hr : ∃ a c, Rf R X a c
  · obtain ⟨a, c, ha⟩ := hr
    have hb := ha.inv.mulT tT
    have a2 : a ^ 2 ∈ R.Kx X := by rw [pow_two, ← Tr.kx]; have := ha.mul ha; rwa [sub_self] at this
    have b2 : (a⁻¹ * t) ^ 2 ∈ R.Kx X := by rw [pow_two, ← Tr.kx]; have := hb.mul hb; rwa [sub_self] at this
    obtain ⟨a₁, a3, a4, a5⟩ := e2 a (nor a ha.1) a2
    obtain ⟨b₁, b3, b4, b5⟩ := e2 (a⁻¹ * t) (nor _ hb.1) b2
    have eab : a * (a⁻¹ * t) = t := by group
    obtain ⟨φ, h1, h2, _, _, h3⟩ := ext_di (E := MulAction.stabilizer G X) (K := R.Kx X) (a := a) (b := a⁻¹ * t) (f := fun x => x) (a₁ := a₁) (b₁ := b₁)
      (fun e he => by
        rw [eab]
        rcases tr_or_rf hX he with ⟨d, h⟩ | ⟨d, h⟩
        · refine ⟨d, t ^ (-d) * e, ?_, Or.inl (by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul])⟩
          rw [← Tr.kx]; have := (tk (-d)).mul h; rwa [neg_add_cancel] at this
        · refine ⟨d - c, a⁻¹ * t ^ (-(d - c)) * e, ?_, Or.inr (by group)⟩
          rw [← Tr.kx]; have := (ha.inv.mulT (tk (-(d - c)))).mul h
          rwa [show c - -(d - c) - d = 0 by ring] at this)
      (HomOn.id _) (fun k hk => ⟨nor a ha.1 k hk, a4 k hk⟩) (fun k hk => ⟨nor _ hb.1 k hk, b4 k hk⟩) ⟨a2, a5.symm⟩ ⟨b2, b5.symm⟩
      (fun i hi => by rw [eab] at hi ⊢; rw [pow0 i hi, zpow_zero, zpow_zero])
      (fun i hi => by
        rw [eab, ← Tr.kx] at hi
        exact no_tr_rf hl hX hi ((tk i).mulR ha))
    refine ⟨φ, C, hC, h1, fun k hk => h2 k hk (kE hk), fun g hg => ?_⟩
    obtain ⟨i, k, hk, ⟨_, h4⟩ | ⟨_, h4⟩⟩ := h3 g hg
    · rw [h4]; exact C.mul_mem (C.zpow_mem (C.mul_mem a3 b3) i) (hKC hk)
    · rw [h4]; exact C.mul_mem (C.mul_mem (C.zpow_mem (C.mul_mem a3 b3) i) a3) (hKC hk)
  · push_neg at hr
    obtain ⟨t₁, t3, t4⟩ := e1 t (nor t t1)
    obtain ⟨φ, h1, h2, _, h3⟩ := ext_cy (E := MulAction.stabilizer G X) (K := R.Kx X) (c := t) (f := fun x => x) (c₁ := t₁)
      (fun e he => by
        rcases tr_or_rf hX he with ⟨d, h⟩ | ⟨d, h⟩
        · refine ⟨d, t ^ (-d) * e, ?_, by rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]⟩
          rw [← Tr.kx]; have := (tk (-d)).mul h; rwa [neg_add_cancel] at this
        · exact absurd h (hr e d))
      (HomOn.id _) (fun k hk => ⟨nor t t1 k hk, t4 k hk⟩)
      (fun k hk => by have := nor t⁻¹ (inv_fix t1) k hk; rwa [inv_inv] at this)
      (fun i hi => by rw [pow0 i hi, zpow_zero, zpow_zero])
    refine ⟨φ, C, hC, h1, fun k hk => h2 k hk (kE hk), fun g hg => ?_⟩
    obtain ⟨i, k, hk, _, h4⟩ := h3 g hg
    rw [h4]; exact C.mul_mem (C.zpow_mem t3 i) (hKC hk)

/-- A relation that holds in dihedral groups and in finite groups holds modulo full turns. -/
theorem in_D {X : O} (hX : R.L X) {ψ : G → G} {C : Subgroup G} (hC : Finite C) (h1 : HomOn (MulAction.stabilizer G X) ψ)
    (h2 : ∀ k ∈ R.Kx X, ψ k = k) (h3 : ∀ g ∈ MulAction.stabilizer G X, ψ g ∈ C) {g : G} {k : ℤ} (hg : Tr R X g (n * k)) (hψ : ψ g = 1) :
    g = R.ρ X ^ k := by
  obtain ⟨t, t1, t2, t3⟩ := hl.t X hX
  have tT : Tr R X t 1 := ⟨t1, fun z hz => by rw [t2 z hz]; ring⟩
  have rT : Tr R X (R.ρ X ^ k) (n * k) := by
    rw [t3, ← zpow_natCast, ← zpow_mul]; have := tT.zpow (n * k); rwa [mul_one] at this
  have hE : R.ρ X ^ k ∈ MulAction.stabilizer G X := rT.1
  have e1 : ψ (R.ρ X ^ k) = 1 := by
    have ht : t ∈ MulAction.stabilizer G X := t1
    rw [t3, h1.zpow (Subgroup.pow_mem _ ht n), h1.pow ht, b.expF hC (h3 t ht), one_zpow]
  have h4 : g * (R.ρ X ^ k)⁻¹ ∈ R.Kx X := by rw [← Tr.kx]; have := hg.mul rT.inv; rwa [add_neg_cancel] at this
  have h5 := h2 _ h4
  rw [h1 g hg.1 _ (Subgroup.inv_mem _ hE), h1.inv hE, hψ, e1, inv_one, mul_one] at h5
  exact (mul_inv_eq_one.mp h5.symm)

/-- Half-turns are central up to the kernel. -/
theorem half_of (hN : 4 ∣ n) : R.Half := by
  intro X hX k
  obtain ⟨t, t1, t2, t3⟩ := hl.t X hX
  obtain ⟨ψ, C, hC, h1, h2, h3⟩ := line_hom hl b hX
  have tT : Tr R X t 1 := ⟨t1, fun z hz => by rw [t2 z hz]; ring⟩
  have hT : Tr R X (t ^ (((n / 2 : ℕ) : ℤ) * k)) (((n / 2 : ℕ) : ℤ) * k) := by have := tT.zpow (((n / 2 : ℕ) : ℤ) * k); rwa [mul_one] at this
  have e2 : (2 : ℤ) * (((n / 2 : ℕ) : ℤ) * k) = n * k := by
    rw [← mul_assoc]; congr 1; have : 2 * (n / 2) = n := by omega
    exact_mod_cast this
  have e4 : (4 : ℤ) * (((n / 2 : ℕ) : ℤ) * k) = ((2 * n : ℕ) : ℤ) * k := by
    rw [show ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) by push_cast; ring, mul_assoc, ← e2]; ring
  refine ⟨_, hT.1, fun z hz => by rw [hT.2 z hz, e4], fun u hu => ?_, ?_⟩
  swap
  · rw [← zpow_add, show ((n / 2 : ℕ) : ℤ) * k + ((n / 2 : ℕ) : ℤ) * k = n * k by rw [← e2]; ring, zpow_mul, zpow_natCast, ← t3]
    exact R.H_le_D hX (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
  set h := t ^ (((n / 2 : ℕ) : ℤ) * k) with hh
  have hht : h ∈ MulAction.stabilizer G X := hT.1
  have huE : u ∈ MulAction.stabilizer G X := hu
  have ht : t ∈ MulAction.stabilizer G X := t1
  have comm : ψ h * ψ u = ψ u * ψ h := by
    have c1 : Commute (ψ t ^ (n / 2)) (ψ u) := (b.law C hC _ (h3 t ht) _ (h3 u huE)).1
    have e3 : ψ h = (ψ t ^ (n / 2)) ^ k := by rw [hh, h1.zpow ht, zpow_mul, zpow_natCast]
    rw [e3]; exact c1.zpow_left k
  have hψ : ψ (h * u * h⁻¹ * u⁻¹) = 1 := by
    rw [h1 _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hht huE) (Subgroup.inv_mem _ hht)) _ (Subgroup.inv_mem _ huE),
      h1 _ (Subgroup.mul_mem _ hht huE) _ (Subgroup.inv_mem _ hht), h1 _ hht _ huE, h1.inv hht, h1.inv huE, comm]; group
  rcases tr_or_rf hX hu with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := ((hT.mul hc).mul hT.inv).mul hc.inv
    rw [show ((n / 2 : ℕ) : ℤ) * k + c + -(((n / 2 : ℕ) : ℤ) * k) + -c = n * 0 by ring] at this
    rw [in_D hl b hX hC h1 h2 h3 this hψ, zpow_zero]; exact R.D.one_mem
  · have := ((hT.mulR hc).mulT hT.inv).mul hc.inv
    rw [show ((n / 2 : ℕ) : ℤ) * k + c - -(((n / 2 : ℕ) : ℤ) * k) - c = 2 * (((n / 2 : ℕ) : ℤ) * k) by ring, e2] at this
    rw [in_D hl b hX hC h1 h2 h3 this hψ]
    exact R.H_le_D hX (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)

end Rot
end EB
