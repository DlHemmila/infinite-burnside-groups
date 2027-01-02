import InfiniteBurnside.Odd.Frame.TwoLaws.Unique

/-!
A kernel pair must have a projection of size at least a full turn minus
the pinning threshold. This uses the exact transport of violations in
TwoLaws.Turns, so it also works with the sharp half-turn inequality.
-/

set_option autoImplicit false

namespace Sharp.Rot
open Classical
variable {α : Type} {P : Proj α} (R : Rot P) {a z : α}

private theorem small_orbit_eq {z : α} (na : ¬ P.line a) (nz : ¬ P.line z)
    (orb : R.Orbit z a) (N : List α) (cover : ∀ X, P.Viol a z X → X ∈ N)
    (cap : ∀ X, P.Viol a z X → P.d X a z < 2 * P.H - P.a) : z = a := by
  have size := P.sizes
  by_cases hv : ∃ X, P.Viol a z X
  · obtain ⟨X, v⟩ := hv
    obtain ⟨k, low⟩ := R.exists_reduce (o := a) v.1 (P.line_ne na v.1) v.2.1.symm
    have high : P.a < P.d X a (R.rot X k z) := by
      have := R.far v.1 v.2.1.symm v.2.2 low
      have := cap X v
      omega
    have listed : ∀ Y, P.Viol a (R.rot X k z) Y → Y ∈ (N.erase X).map (R.move a X k) := by
      intro Y w
      obtain ⟨U, u, ne, eq, _⟩ := R.exact_old na v high low w
      exact List.mem_map.mpr ⟨U, (List.mem_erase_of_ne ne).mpr (cover U u), eq⟩
    have next : ∀ Y, P.Viol a (R.rot X k z) Y → P.d Y a (R.rot X k z) < 2 * P.H - P.a := by
      intro Y w
      obtain ⟨U, u, _, _, eq⟩ := R.exact_old na v high low w
      rw [eq]
      exact cap U u
    have orb' : R.Orbit (R.rot X k z) a :=
      .step X (-k) v.1 (by rw [R.back' v.1]; exact orb)
    have nz' : ¬ P.line (R.rot X k z) := fun l => nz ((R.line_iff X k z v.1).mp l)
    have eq := small_orbit_eq na nz' orb' _ listed next
    rw [eq] at high
    arith
  · obtain ⟨_, _, _, uniq⟩ := R.representative na nz
    have zero : P.Tight a a := by intro X _ _; arith
    have tight : P.Tight a z := by
      intro X l ne
      have := R.no_tie l (P.line_ne na l) ne.symm
      have bound : ¬ P.H < P.d X a z := fun h => hv ⟨X,l,ne,h⟩
      omega
    exact (uniq _ (.refl z) tight).trans (uniq _ orb zero).symm
termination_by N.length
decreasing_by
  rw [List.length_map]
  have := length_erase_lt (cover X v)
  omega

/-- A nontrivial pair closed by one filling exposes a large angle. -/
theorem closed_exposure (na : ¬ P.line a) (nz : ¬ P.line z)
    (orb : R.Orbit z a) (ne : z ≠ a) :
    ∃ Y, P.line Y ∧ 2 * P.H - P.a ≤ P.d Y a z := by
  apply Classical.byContradiction
  intro h
  obtain ⟨N, cover⟩ := finite (P := P) a z na
  exact ne (R.small_orbit_eq na nz orb N cover
    (fun Y v => Int.lt_of_not_ge (fun ge => h ⟨Y,v.1,ge⟩)))

/-- A large angle on a splice would have to see a large change at
both ends. The geometric proof obtains the two alternatives by
redirecting the source through the earlier of two marked intervals. -/
theorem closed_splice {b o : α} (na : ¬ P.line a) (nz : ¬ P.line z)
    (nb : ¬ P.line b) (orb : R.Orbit z a) (left : P.Tight a b) (right : P.Tight o z)
    (shield : ∀ Y, P.line Y → 2 * P.H - P.a ≤ P.d Y a z →
      P.d Y b z < P.lam ∨ P.d Y a o < P.lam) : z = a := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨Y, l, exposed⟩ := R.closed_exposure na nz orb ne
  have size := P.sizes
  rcases shield Y l exposed with h | h
  · have := left Y l (P.line_ne nb l).symm
    arith
  · have := right Y l (P.line_ne nz l).symm
    arith

end Sharp.Rot
