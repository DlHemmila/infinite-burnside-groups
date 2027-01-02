import InfiniteBurnside.Even.PathSys

/-! Pointwise stabilizers of a period and a line are finite. Reduce the
two stabilizer rules to statements about finite subgroups of the group. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} {f : ℤ → S.E}

structure FiniteInput (G : Type) [Group G] (n : ℕ) : Prop where
  orbit : ∀ K : Subgroup G, Finite K → ∀ t w : G,
    (∀ i : ℕ, i < 6 → (t ^ i)⁻¹ * w * t ^ i ∈ K) →
    ∀ j : ℤ, (t ^ j)⁻¹ * w * t ^ j ∈ K
  model : ∀ K : Subgroup G, Finite K → ∀ t : G, (∀ k, k ∈ K ↔ t*k*t⁻¹ ∈ K) →
    ∃ c, c ^ n = 1 ∧ ∀ k ∈ K, (k*c) ^ n = 1 ∧ t*k*t⁻¹ = c*k*c⁻¹

def fixOn (S : PathSys G) (f : ℤ → S.E) (I : ℤ → Prop) : Subgroup G where
  carrier := {g | ∀ i, I i → g • f i = f i}
  one_mem' _ _ := one_smul _ _
  mul_mem' := by
    intro x y u v i e
    rw [mul_smul, v i e, u i e]
  inv_mem' := fun {_} u i e => inv_smul_eq_iff.mpr (u i e).symm

theorem finite_fixOn (S : PathSys G) (f : ℤ → S.E) {I : ℤ → Prop} {a} (mem : I a) :
    Finite (fixOn S f I) := by
  letI := S.stab (S.src (f a))
  let emb : fixOn S f I → MulAction.stabilizer G (S.src (f a)) :=
    fun x => ⟨x.val,by
      change x.val • S.src (f a) = S.src (f a)
      rw [← S.smul_src,x.property a mem]⟩
  exact Finite.of_injective emb (fun x y e => Subtype.ext (congrArg (fun z : MulAction.stabilizer G (S.src (f a)) => z.val) e))

theorem FiniteInput.six (F : FiniteInput G n) (h : Lin S f) (w : G) (c : ℤ)
    (p : ∀ i, c ≤ i → i < c+6*per f → w • f i = f i) (i : ℤ) : w • f i = f i := by
  have pos := h.pos
  let I := fun q : ℤ => c ≤ q ∧ q < c+per f
  have fin := finite_fixOn S f (I := I) (a := c) ⟨le_rfl,by omega⟩
  have first : ∀ k : ℕ, k < 6 → ((sh f) ^ k)⁻¹ * w * sh f ^ k ∈ fixOn S f I := by
    intro k hk q bounds
    unfold I at bounds
    have hi := Nat.mul_le_mul_right (per f) (show k ≤ 5 by omega)
    have cap : (k : ℤ)*per f ≤ 5*per f := by
      rw [← Int.natCast_mul]; omega
    have lo : (0:ℤ) ≤ k*(per f : ℤ) := Int.mul_nonneg (by omega) (by omega)
    rw [mul_smul,mul_smul,shift_pow h.sh_spec,p _ (by omega) (by omega),← shift_pow h.sh_spec,
        inv_smul_smul]
  let j := (i-c) / per f
  let q := c + (i-c) % per f
  have inside : I q := by
    have := Int.emod_lt_of_pos (i-c) (show (0:ℤ) < per f by omega)
    have := Int.emod_nonneg (i-c) (show (per f : ℤ) ≠ 0 by omega)
    unfold I q; omega
  have e : q + j*per f = i := by
    have e := Int.emod_add_mul_ediv (i-c) (per f : ℤ)
    unfold q j; rw [Int.mul_comm]; omega
  have u := F.orbit _ fin _ _ first j q inside
  rw [mul_smul,mul_smul,inv_smul_eq_iff,h.sh_zpow,e] at u
  exact u

theorem powerFactor (t k : G) (m : ℕ) :
    (k*t)^(m+1) * (t^(m+1))⁻¹ = k * (t * ((k*t)^m * (t^m)⁻¹) * t⁻¹) := by
  rw [pow_succ',pow_succ',mul_inv_rev]; simp only [mul_assoc]

theorem FiniteInput.coset (F : FiniteInput G n) {K : Subgroup G} (h : Finite K)
    (t : G) (p : ∀ k, k ∈ K ↔ t*k*t⁻¹ ∈ K) {k : G} (m : k ∈ K) :
    (k*t)^n = t^n := by
  obtain ⟨c,one,agree⟩ := F.model _ h t p
  have transfer (r : ℕ) : (k*t)^r * (t^r)⁻¹ ∈ K ∧
      (k*t)^r * (t^r)⁻¹ = (k*c)^r * (c^r)⁻¹ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [powerFactor,powerFactor c]
      exact ⟨K.mul_mem m ((p _).mp ih.1),by rw [(agree _ ih.1).2,ih.2]⟩
  have diff := (transfer n).2
  rw [one,(agree k m).1,inv_one,one_mul] at diff
  exact mul_inv_eq_one.mp diff

theorem FiniteInput.pow (F : FiniteInput G n) (h : Lin S f) (u : G) (j : ℤ)
    (move : ∀ i, u • f i = f (i + j*per f)) : u ^ n = sh f ^ (j * n) := by
  let K := fixOn S f (fun _ => True)
  let t := sh f ^ j
  have fin : Finite K := finite_fixOn S f (a := 0) trivial
  have shift : ∀ i, t • f i = f (i + j*per f) := h.sh_zpow j
  have norm : ∀ k, k ∈ K ↔ t*k*t⁻¹ ∈ K := by
    intro k
    constructor
    · intro e i _
      rw [mul_smul,mul_smul,shift_inv shift,e _ trivial,shift]; congr 1; omega
    · intro e i _
      have v := e (i+j*per f) trivial
      rw [mul_smul,mul_smul,← shift,inv_smul_smul] at v
      exact (inv_smul_eq_iff.mpr v.symm).symm.trans (inv_smul_smul t (f i))
  have k : u*t⁻¹ ∈ K := by
    intro i _
    rw [mul_smul,shift_inv shift,move]; congr 1; omega
  have e := F.coset fin t norm k
  rw [mul_assoc,inv_mul_cancel,mul_one] at e
  rw [e,zpow_mul,zpow_natCast]

end EB
