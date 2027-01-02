import InfiniteBurnside.Even.Reduced
import InfiniteBurnside.Even.Chain

namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap) {g : G} {X Z : O}

theorem Reduced.inv (h : R.Reduced g) : R.Reduced g⁻¹ := by
  intro X hx ne
  rw [turn_inv]
  exact h X hx (by simpa using backward_ne ne)

theorem inner_read (hx : R.L X) (hz : R.L Z) (big : τ < R.turn g X)
    (ne : Z ≠ X) (ne' : Z ≠ g • X) (gap : τ < R.d Z X (g • X)) :
    R.p Z (g • Z) = R.p Z (g • X) ∧ R.p Z (g⁻¹ • Z) = R.p Z X := by
  have off := R.forward_ne big
  have prev : g⁻¹ • X ≠ X := backward_ne off
  have a := R.ps Z X (g • X) hz hx ne (Ne.symm ne') off (by exact gap)
  have b := R.ps Z (g • X) X hz (R.L_smul _ _ hx) ne' ne.symm off.symm
    (by rw [d_comm] at gap; exact gap)
  obtain ⟨ε,k,he,h⟩ := R.eqv g X hx
  have a' : R.p X (g⁻¹ • Z) = R.p X (g⁻¹ • X) := by
    have u := h (g⁻¹ • Z) (fun e => ne' ((smul_inv_smul g Z).symm.trans (congrArg (fun t => g • t) e)))
    have v := h _ prev
    rw [smul_inv_smul] at u v
    rcases he with rfl|rfl <;> linarith
  have far : τ < R.d X (g⁻¹ • Z) Z := by unfold turn d at *; rw [a',← a]; exact big
  have neq : g⁻¹ • Z ≠ Z := by intro e; rw [e] at far; unfold d at far; omega
  have nz : g⁻¹ • Z ≠ X := fun e => ne' ((smul_inv_smul g Z).symm.trans (congrArg (fun t => g • t) e))
  have u := R.d_smul g hx nz ne
  rw [smul_inv_smul] at u
  constructor
  · apply R.ps _ _ _ (R.L_smul g _ hx) hz ne'.symm (fun f => ne (smul_left_cancel g f))
      (by simpa using backward_ne neq)
    rw [← u] at far; exact far
  · apply R.ps _ _ _ hx hz ne.symm nz neq
    rw [d_comm] at far; exact far

theorem adjacent (red : R.Reduced g) (hx : R.L X) (big : τ < R.turn g X) :
    R.Tight X (g • X) := by
  intro Z hz ne ne'
  by_contra! bad
  have := R.two_strong_lt
  obtain ⟨a,b⟩ := R.inner_read hx hz big ne ne' (by omega)
  have off : g • Z ≠ Z := by
    intro e
    have e' : g⁻¹ • Z = Z := by rw [inv_smul_eq_iff,e]
    rw [e] at a
    rw [e'] at b
    unfold d at bad; rw [← a,← b] at bad;omega
  have t := red Z hz off
  unfold turn d at t; rw [a,b] at t
  exact (not_lt_of_ge t) bad

/-- Extending the right endpoint one translate across the pivot
preserves its tightness and its outgoing reading. -/
theorem extend_ahead (red : R.Reduced g) (hx : R.L X) (big : τ < R.turn g X)
    (front : R.Ahead g X Z) (ht : R.Tight X Z) :
    R.Ahead g X (g • Z) ∧ R.Tight X (g • Z) ∧
    R.d (g • X) X (g • Z) = R.turn g X := by
  have ne := R.forward_ne big
  have t := R.d_smul g hx (backward_ne ne) front.1
  rw [smul_inv_smul] at t
  have u : R.d (g • X) X (g • Z) = R.turn g X := by
    rw [t]; unfold d turn; unfold d; rw [front.2]
  refine ⟨(R.grow hx big front).1,?_,u⟩
  apply (R.glue_tight (R.L_smul _ _ hx) ne.symm (fun e => front.1 (smul_left_cancel g e))
    (by rwa [u]) (by rw [u]; exact red _ hx ne)).mpr
  exact ⟨R.adjacent red hx big,ht.smul R g⟩
end EB.Rot
