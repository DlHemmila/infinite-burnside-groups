import InfiniteBurnside.Odd.Frame.TwoLaws.Words

set_option autoImplicit false

/-!
# Every object can be made tight

`Cover z N L`: every violation at `z` is in the list `N`, or is light and in the list `L`.
A light violation has an angle of at most `H + lam`; a turn there leaves more than `a` and
changes nothing else.  The induction is on the length of `N`, then on the angle of some
violation in `N`, then on the length of `L`.
-/
namespace Sharp
namespace Rot
open Classical
variable {α : Type} {P : Proj α} (R : Rot P) {o z X Y U : α} {N L M : List α} {k : Int}

/-- `N` contains all violations but light ones, `L` the remaining light ones. -/
def Cover (P : Proj α) (o z : α) (N L : List α) : Prop :=
  ∀ U, P.Viol o z U → U ∈ N ∨ (P.d U o z ≤ P.H + P.lam ∧ U ∈ L)

theorem Cover.sub (no : ¬ P.line o) (c : Cover P o z N L) (v : P.Viol o z Y) :
    Cover P o Y (N.erase Y) (L.erase Y) := by
  intro U hU
  obtain ⟨u, _, e⟩ := v.sub no hU
  have ne := hU.2.1
  rcases c U u with h | ⟨h, h'⟩
  · exact .inl ((List.mem_erase_of_ne ne).mpr h)
  · exact .inr ⟨by omega, (List.mem_erase_of_ne ne).mpr h'⟩

/-- Leave out one more line that is not a violation there. -/
theorem Cover.drop (c : Cover P o z N L) (h : ¬ P.Viol o z X) : Cover P o z (N.erase X) L := by
  intro U hU
  have ne : U ≠ X := by rintro rfl; exact h hU
  rcases c U hU with h | h
  · exact .inl ((List.mem_erase_of_ne ne).mpr h)
  · exact .inr h

/-- The turn at a light violation is exact. -/
theorem light (no : ¬ P.line o) (v : P.Viol o z Y) (l : P.d Y o z ≤ P.H + P.lam) :
    ∃ k, P.a < P.d Y o (R.rot Y k z) ∧ P.d Y o (R.rot Y k z) < P.H := by
  obtain ⟨k, hk⟩ := R.exists_reduce (o := o) v.1 (P.line_ne no v.1) v.2.1.symm
  have f := R.far v.1 v.2.1.symm v.2.2 hk
  have := P.sizes
  exact ⟨k, by omega, hk⟩

theorem Cover.exact (no : ¬ P.line o) (v : P.Viol o z Y)
    (big : P.a < P.d Y o (R.rot Y k z)) (small : P.d Y o (R.rot Y k z) < P.H)
    (c : Cover P o z N L) :
    Cover P o (R.rot Y k z) ((N.erase Y).map (R.move o Y k)) ((L.erase Y).map (R.move o Y k)) := by
  intro U hU
  obtain ⟨U₀, u, ne, m, e⟩ := R.exact_old no v big small hU
  rcases c U₀ u with h | ⟨h, h'⟩
  · exact .inl (List.mem_map.mpr ⟨U₀, (List.mem_erase_of_ne ne).mpr h, m⟩)
  · exact .inr ⟨by omega, List.mem_map.mpr ⟨U₀, (List.mem_erase_of_ne ne).mpr h', m⟩⟩

/-- Without light violations: after any turn the old violations are listed, new ones
are light or `Mid`. -/
theorem Cover.turned (no : ¬ P.line o) (v : P.Viol o z X) (c : Cover P o z N [])
    (small : P.d X o (R.rot X k z) < P.H) (vU : P.Viol o (R.rot X k z) U) :
    U ∈ (N.erase X).map (R.move o X k) ∨ P.d U o (R.rot X k z) ≤ P.H + P.lam ∨
      P.Mid o (R.rot X k z) X U := by
  have UX : U ≠ X := by
    rintro rfl
    have := vU.2.2
    omega
  have zX : R.rot X k z ≠ X := R.rot_ne v.1 v.2.1.symm
  by_cases h : P.H < P.d U o X ∨ P.H < P.d U X (R.rot X k z)
  · left
    obtain ⟨U₀, u, ne, m, _⟩ := R.old no v vU.1 UX vU.2.1 h
    rcases c U₀ u with h | ⟨_, h⟩
    · exact List.mem_map.mpr ⟨U₀, (List.mem_erase_of_ne ne).mpr h, m⟩
    · cases h
  · right
    have t1 := R.no_tie vU.1 (P.line_ne no vU.1) UX.symm
    have t2 := R.no_tie vU.1 UX.symm vU.2.1.symm
    by_cases l : P.d U o (R.rot X k z) ≤ P.H + P.lam
    · exact .inl l
    · exact .inr ⟨vU.1, UX, vU.2.1, by omega, by omega, by omega⟩

/-- All objects with at most `n` violations that are not light. -/
def All (o : α) (n : Nat) : Prop :=
  ∀ z N L, Cover P o z N L → N.length ≤ n → R.Good o z

/-- The same when one listed violation has an angle of at most `D`. -/
def Bound (o : α) (n : Nat) (D : Int) : Prop :=
  ∀ z N L, Cover P o z N L → N.length ≤ n →
    (∃ U, P.Viol o z U ∧ U ∈ N ∧ P.d U o z ≤ D) → R.Good o z

theorem length_erase_lt {X : α} (h : X ∈ N) : (N.erase X).length + 1 = N.length := by
  have := List.length_erase_of_mem h
  have := List.length_pos_of_mem h
  omega

/-- Only light violations. -/
theorem all_zero (no : ¬ P.line o) : R.All o 0 := by
  intro z N L c hN
  obtain ⟨m, hm⟩ : ∃ m, L.length ≤ m := ⟨_, Nat.le_refl _⟩
  induction m generalizing z N L with
  | zero =>
    apply Good.of_none R _ no
    intro U hU
    rcases c U hU with h | ⟨_, h⟩
    · have := List.length_pos_of_mem h; omega
    · have := List.length_pos_of_mem h; omega
  | succ m ih =>
    by_cases ex : ∃ Y, P.Viol o z Y
    · obtain ⟨Y, v⟩ := ex
      have empty : N = [] := List.length_eq_zero_iff.mp (by omega)
      subst empty
      obtain ⟨l, mem⟩ := (c Y v).resolve_left (by simp)
      have len := length_erase_lt mem
      obtain ⟨k, big, small⟩ := R.light no v l
      refine Good.turn R (ih Y _ _ (c.sub no v) (by simp) (by omega)) v.1 k ?_
      exact ih _ _ _ (c.exact R no v big small) (by simp) (by rw [List.length_map]; omega)
    · exact Good.of_none R (fun U hU => ex ⟨U, hU⟩) no

end Rot
end Sharp
