import InfiniteBurnside.Even.Kernel
/-! Integer energy comparisons for a marked orbit.
They hold in the abstract rotation system, without any path or axis hypotheses. -/
namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap) {g : G} {X Z : O}

def turn (g : G) (X : O) := R.d X (g⁻¹ • X) (g • X)
noncomputable def rate (g : G) (X : O) :=
  R.E X (g • X) + (R.turn g X - (τ + θ))
noncomputable def ceiling (g : G) (X : O) :=
  if τ < R.turn g X then R.rate g X else R.E X (g • X) + (τ + θ)

def Ahead (g : G) (X Z : O) := Z ≠ X ∧ R.p X Z = R.p X (g • X)

theorem turn_inv (g : G) (X : O) : R.turn g⁻¹ X = R.turn g X := by
  unfold turn; rw [inv_inv,d_comm]

theorem forward_ne (p : τ < R.turn g X) : g • X ≠ X := by
  intro e
  have j := congrArg (fun t => g⁻¹ • t) e
  dsimp at j
  rw [inv_smul_smul] at j
  unfold turn d at p
  rw [e,← j] at p
  omega

/-- An object entering with a large reading exits exactly in the forward shadow. -/
theorem ahead_of_far (hX : R.L X) (ne : g • X ≠ X) (hz : Z ≠ X)
    (far : τ < R.d X (g⁻¹ • X) Z) : R.Ahead g X (g • Z) := by
  have plain : g⁻¹ • X ≠ X := by
    intro e
    have j := congrArg (fun t => g • t) e
    dsimp at j
    rw [smul_inv_smul] at j
    exact ne j.symm
  have no : Z ≠ g⁻¹ • X := by rintro rfl; unfold d at far; omega
  have e : g • Z ≠ X := by
    intro f; exact no (by rw [← f,inv_smul_smul])
  have t := R.d_smul g hX plain hz
  rw [smul_inv_smul] at t
  exact ⟨e,R.ps _ _ _ (R.L_smul g X hX) hX ne (fun f => hz (smul_left_cancel g f)) e (by
    rw [← t] at far; exact far)⟩

theorem grow (hX : R.L X) (p : τ < R.turn g X) (a : R.Ahead g X Z) :
    R.Ahead g X (g • Z) ∧ R.E X (g • Z) = R.E X Z + R.rate g X := by
  have ne := R.forward_ne p
  have t : R.d X (g⁻¹ • X) Z = R.turn g X := by unfold turn d; rw [a.2]
  have u := R.ahead_of_far hX ne a.1 (by rwa [t])
  refine ⟨u,?_⟩
  have back := R.forward_ne (g := g⁻¹) (X := X) (by rw [turn_inv]; exact p)
  have v := R.d_smul g hX back a.1
  rw [smul_inv_smul,t] at v
  rw [R.E_split (R.L_smul g X hX) ne.symm (fun f => a.1 (smul_left_cancel g f)) (by rwa [v]),
      R.E_smul,v]
  unfold rate; omega

/-- For a small angle keep one endpoint credit, which pays for a
large angle that could appear when appending the next translate. -/
theorem small_add (hX : R.L X) (ne : g • X ≠ X) (p : R.turn g X ≤ τ) (Z : O) :
    R.E X (g • Z) + R.e (g • X) (g • Z) X ≤
    R.E X Z + R.e (g • X) Z X + (R.E X (g • X) + (τ + θ)) := by
  by_cases ez : Z = X
  · subst Z
    have z : R.e (g • X) (g • X) X = 0 := by
      rw [R.e_pos hX ne.symm ne.symm]; unfold d; omega
    omega
  have gn : g • Z ≠ g • X := fun e => ez (smul_left_cancel g e)
  have sub := R.E_smul g X Z
  by_cases q : R.d (g • X) X (g • Z) ≤ τ
  · have u := R.E_near ne.symm gn (fun _ => q)
    omega
  have q' : τ < R.d (g • X) X (g • Z) := by omega
  have nez : g • Z ≠ X := by intro e; rw [e] at q'; unfold d at q'; omega
  have ep := R.glue_end (R.L_smul g X hX) hX ne.symm gn nez q'
  have no : R.e (g • X) (g • Z) X = 0 := by
    rw [R.e_pos hX ne.symm nez.symm]; unfold d; rw [ep]; omega
  have prev : g⁻¹ • X ≠ X := by
    intro e
    have z : X = g • X := (smul_inv_smul g X).symm.trans (congrArg (fun w => g • w) e)
    exact ne z.symm
  have dist := R.d_smul g hX prev ez
  rw [smul_inv_smul] at dist
  have tri := R.d_tri X (g⁻¹ • X) (g • X) Z
  rw [R.e_pos hX ne.symm (Ne.symm ez), R.E_split (R.L_smul g X hX) ne.symm gn q']
  unfold turn at p
  omega

theorem upper (hX : R.L X) (ne : g • X ≠ X) (i : ℕ) :
    R.E X (g ^ i • X) ≤ i * R.ceiling g X := by
  unfold ceiling
  split
  next p =>
    cases i with
    | zero => simp [E_self]
    | succ i =>
      suffices R.Ahead g X (g^(i+1) • X) ∧ R.E X (g^(i+1) • X) ≤ (i+1) * R.rate g X from this.2
      induction i with
      | zero =>
        simp only [zero_add,pow_one,one_mul]
        exact ⟨⟨ne,rfl⟩,Nat.le_add_right _ _⟩
      | succ i ih =>
        rw [pow_succ',mul_smul]
        obtain ⟨l,t⟩ := R.grow hX p ih.1
        rw [t,Nat.succ_mul (i+1)]
        exact ⟨l,Nat.add_le_add_right ih.2 _⟩
  next p =>
    suffices R.E X (g^i • X) + R.e (g • X) (g^i • X) X ≤ i*(R.E X (g • X)+(τ + θ)) by omega
    induction i with
    | zero => rw [pow_zero,one_smul,R.E_self,R.e_neg (by tauto),zero_mul]; omega
    | succ i ih =>
      rw [pow_succ',mul_smul,Nat.succ_mul]
      exact (R.small_add hX ne (by omega) _).trans (Nat.add_le_add_right ih _)

end EB.Rot
