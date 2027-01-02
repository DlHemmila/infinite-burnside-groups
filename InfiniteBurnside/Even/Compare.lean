import InfiniteBurnside.Even.OrbitCost

/-! A finite comparison of orbit energies. No limits, axes, or infinite
order assumptions enter. The minimum chooses the origin of a six-step bridge. -/
namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap) {g : G} {X Z : O}

theorem enter (hX : R.L X) (p : cut < R.turn g X) (h : ¬ R.Ahead g⁻¹ X Z) :
    R.Ahead g X (g • (g • Z)) := by
  have := cfg.fork
  have ne := R.forward_ne (g := g) (X := X) (by omega)
  by_cases same : Z = X
  · subst Z
    exact (R.grow hX (by omega : τ < R.turn g X) ⟨ne,rfl⟩).1
  have off : g • Z ≠ X := by
    intro eq
    have b : Z = g⁻¹ • X := by rw [← eq,inv_smul_smul]
    exact h ⟨same,by rw [b]⟩
  have left : R.d X (g • X) (g • Z) ≤ τ := by
    by_contra! bad
    have back := R.forward_ne (g := g⁻¹) (X := X) (by rw [turn_inv];omega)
    have h1 := R.ahead_of_far hX back off (by rw [inv_inv]; exact bad)
    rw [inv_smul_smul] at h1
    exact h h1
  have tri := R.d_tri X (g⁻¹ • X) (g • Z) (g • X)
  rw [d_comm _ _ (g • Z) (g • X)] at tri
  unfold turn at p
  exact R.ahead_of_far hX ne off (by omega)

theorem third (hX : R.L X) (p : cut < R.turn g X) (least : R.E X Z ≤ R.E X (g • Z)) :
    R.Ahead g X (g • (g • (g • Z))) := by
  have := cfg.fork
  have := cfg.separation
  apply R.enter hX p
  intro bad
  have far : cut < R.turn g⁻¹ X := by rw [turn_inv]; exact p
  have e := (R.grow hX (by omega : τ < R.turn g⁻¹ X) bad).2
  rw [inv_smul_smul] at e
  unfold rate at e
  omega

theorem backward_ne (ne : g • Z ≠ Z) : g⁻¹ • Z ≠ Z := by
  intro e
  exact ne ((congrArg (fun y => g • y) e).symm.trans (smul_inv_smul g Z))

theorem same_cost (g t : G) (ht : Commute g t) (hZ : R.L Z) (ne : g • Z ≠ Z) :
    R.L (t • Z) ∧ g • (t • Z) ≠ t • Z ∧ R.ceiling g (t • Z) = R.ceiling g Z := by
  have m : g • (t • Z) = t • (g • Z) := by rw [← mul_smul,ht.eq,mul_smul]
  have b : g⁻¹ • (t • Z) = t • (g⁻¹ • Z) := by rw [← mul_smul,ht.inv_left.eq,mul_smul]
  refine ⟨R.L_smul _ _ hZ,by rw [m]; exact fun e => ne (smul_left_cancel _ e),?_⟩
  unfold ceiling rate turn
  rw [m,b,R.d_smul _ hZ (backward_ne ne) ne,R.E_smul]

/-- At a high turn the rate is intrinsic. Any orbit gives an explicit
upper bound, including orbits that turn back at one step. -/
theorem compare (hX : R.L X) (p : cut < R.turn g X) (hZ : R.L Z) (ne : g • Z ≠ Z) :
    R.rate g X ≤ R.ceiling g Z := by
  classical
  have := cfg.fork
  let P := fun v => R.L v ∧ g • v ≠ v ∧ R.ceiling g v = R.ceiling g Z
  let D := fun i : ℕ => ∃ v, P v ∧ R.E X v = i
  have ex : ∃ i, D i := ⟨_,Z,⟨hZ,ne,rfl⟩,rfl⟩
  obtain ⟨v,⟨hv,vne,ve⟩,eq⟩ := Nat.find_spec ex
  have near (t : G) (com : Commute g t) : R.E X v ≤ R.E X (t • v) := by
    obtain ⟨a,b,c⟩ := R.same_cost g t com hv vne
    rw [eq]
    exact Nat.find_min' ex ⟨_,⟨a,b,c.trans ve⟩,rfl⟩
  have front := R.third hX p (near g (Commute.refl g))
  have back := R.third hX (g := g⁻¹) (by rw [turn_inv]; exact p)
    (near _ (Commute.refl g).inv_right)
  let u := g⁻¹ • (g⁻¹ • (g⁻¹ • v))
  change R.Ahead g⁻¹ X u at back
  have hu : P u := by
    have t := R.same_cost g (g⁻¹ ^ (3:ℕ)) ((Commute.refl g).inv_right.pow_right _) hv vne
    have e : g⁻¹ ^ (3:ℕ) • v = u := by simp [u,pow_succ',mul_smul]
    rw [e] at t
    exact ⟨t.1,t.2.1,t.2.2.trans ve⟩
  have start : R.Ahead g X (g ^ (6:ℕ) • u) := by
    simpa [u,pow_succ',mul_smul] using front
  have grow' (k : ℕ) : R.Ahead g X (g^(k+6) • u) ∧
      k * R.rate g X ≤ R.E X (g^(k+6) • u) := by
    induction k with
    | zero => exact ⟨start,by simp⟩
    | succ k ih =>
      rw [Nat.succ_add,pow_succ',mul_smul,Nat.succ_mul]
      have gr := R.grow hX (by omega : τ < R.turn g X) ih.1
      rw [gr.2]
      exact ⟨gr.1,Nat.add_le_add_right ih.2 _⟩
  let k := 6 * R.ceiling g Z + 1
  obtain ⟨ahead,lower⟩ := grow' k
  have f : R.d X u (g^(k+6) • u) = R.turn g X := by
    unfold turn d
    rw [ahead.2,back.2]
  have s := R.E_split hX back.1 ahead.1 (by rw [f]; omega)
  have upper := R.upper hu.1 hu.2.1 (k+6)
  rw [hu.2.2,Nat.add_mul] at upper
  by_contra! fail
  have bad := Nat.mul_le_mul_left k (show R.ceiling g Z + 1 ≤ R.rate g X from fail)
  rw [Nat.mul_add,Nat.mul_one] at bad
  have defk : k = 6*R.ceiling g Z + 1 := rfl
  omega
end EB.Rot
