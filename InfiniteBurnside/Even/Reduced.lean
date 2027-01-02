import InfiniteBurnside.Even.Compare

/-! Choose representatives simultaneously reduced at every centre.
Everything up to this point is independent of a path model. -/
namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap) {g : G} {X : O}

/-- A strict test is necessary. A half-turn itself need not improve. -/
def Reduced (g : G) : Prop := ∀ X, R.L X → g • X ≠ X → R.turn g X ≤ N

theorem improve (hX : R.L X) (too : N < R.turn g X) :
    ∃ r ∈ R.D, (r*g) • X ≠ X ∧ R.ceiling (r*g) X < R.rate g X := by
  have hN := R.gain_lt
  have ne := R.forward_ne (by omega : τ < R.turn g X)
  obtain ⟨r,hr,h⟩ := R.orb_exists (o := g⁻¹ • X) hX ne
  have move : (r*g) • X ≠ X := by rw [mul_smul]; exact R.ne_smul hX ne hr
  refine ⟨r,R.H_le_D hX hr,move,?_⟩
  have fixed : r⁻¹ • X = X := by rw [inv_smul_eq_iff,(R.H_fix hX hr)]
  have back : (r*g)⁻¹ • X = g⁻¹ • X := by rw [mul_inv_rev,mul_smul,fixed]
  have e : R.turn (r*g) X = R.d X (g⁻¹ • X) (r • g • X) := by
    unfold turn; rw [back,mul_smul]
  have rn : r ≠ 1 := by
    intro t; rw [t,one_smul] at h
    exact (Nat.not_le.mpr too) h
  have both := (R.orb_dich hX hr).resolve_left rn (g⁻¹ • X) (g • X) ne
  rw [← e] at h both
  change 2*N ≤ R.turn g X + R.turn (r*g) X at both
  have same : R.E X ((r*g) • X) = R.E X (g • X) := by
    rw [mul_smul,R.E_H hX hr]
  unfold ceiling rate
  rw [same]
  split <;> omega

/-- Minimize just over offending pairs. The comparison is with a
possibly different offending centre for the improved representative. -/
theorem reduced_in_coset (g : G) : ∃ δ ∈ R.D, R.Reduced (δ*g) := by
  classical
  have bad (u : G) (h : ¬ R.Reduced u) : ∃ X, R.L X ∧ N < R.turn u X := by
    unfold Reduced at h
    push_neg at h
    obtain ⟨X,h1,_,h2⟩ := h
    exact ⟨X,h1,h2⟩
  by_contra! fail
  let P := fun i : ℕ => ∃ δ ∈ R.D, ∃ X, R.L X ∧ N < R.turn (δ*g) X ∧ R.rate (δ*g) X = i
  have ex : ∃ i, P i := by
    obtain ⟨X,h1,h2⟩ := bad _ (fail 1 R.D.one_mem)
    exact ⟨_,1,R.D.one_mem,X,h1,h2,rfl⟩
  obtain ⟨δ,hδ,X,hx,d,eq⟩ := Nat.find_spec ex
  obtain ⟨r,hr,move,gain⟩ := R.improve hx d
  have m := R.D.mul_mem hr hδ
  rw [← mul_assoc] at move gain
  obtain ⟨Z,hz,out⟩ := bad _ (fail _ m)
  have hN := R.hN
  have le := R.compare hz (by omega : cut < R.turn (r*δ*g) Z) hx move
  have low : Nat.find ex ≤ R.rate (r*δ*g) Z := Nat.find_min' ex ⟨_,m,Z,hz,out,rfl⟩
  omega

end EB.Rot
