import InfiniteBurnside.Statement
import InfiniteBurnside.Main

/-!
# The statements are proved

The first five theorems below have the statements of `InfiniteBurnside/Statement.lean` as their types and no other hypothesis.
Then come the power law and the two problems from Lean Eval.
-/

namespace InfiniteBurnside

theorem odd_from_93 : OddFrom93 := fun m n hm hn odd => by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact EB.all_odd (α := Fin m) (dvd_refl n) hn (Nat.odd_iff.mp odd)

theorem even_from_366 : EvenFrom366 := fun m n hm hn _ => EB.all365 m n hm (by omega)

theorem all_from_365 : AllFrom365 := fun m n hm hn => EB.all365 m n hm hn

theorem eight_from_240 : EightFrom240 := fun m n hm hn h => by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact EB.inf_of (α := Fin m) (dvd_refl n) (EB.infinite_free_burnside hn h)

theorem from_233 : From233 := fun m n hm hn h => by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact EB.all_mod (α := Fin m) hn (by by_cases e : n % 8 = 4 <;> [exact .inr (h e); exact .inl e])

/-- Every element of the free Burnside group satisfies `x ^ n = 1`. -/
theorem power_trivial {α : Type} {n : ℕ} (x : FreeBurnside α n) : x ^ n = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨w, rfl⟩)

/-- If the free Burnside group is infinite, it is an infinite group with `m` generators in which every `n`-th power is trivial. The two theorems below
ask for a group of this kind. -/
theorem bounded {m n : ℕ} (inf : Infinite (FreeBurnside (Fin m) n)) :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ (∃ g : Fin m → G, Subgroup.closure (Set.range g) = ⊤) ∧ ∀ x : G, x ^ n = 1 := by
  refine ⟨FreeBurnside (Fin m) n, inferInstance, inf, ⟨fun i => QuotientGroup.mk' _ (FreeGroup.of i), ?_⟩, power_trivial⟩
  have e : Set.range (fun i => QuotientGroup.mk' (Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) (FreeGroup.of i)) =
      (QuotientGroup.mk' _) '' Set.range (FreeGroup.of (α := Fin m)) := by
    rw [← Set.range_comp]; rfl
  rw [e, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact QuotientGroup.mk'_surjective _

/-- The bounded Burnside problem for odd exponents from 665 on (Novikov and Adian, with Adian's bound), in the form in which
it is posed at <https://lean-lang.org/eval/problems/novikov_adian_burnside_odd/>. The statement is taken from there (Apache 2.0). It follows from `odd_from_93`. -/
theorem novikov_adian_burnside_odd {m n : ℕ} (hm : 2 ≤ m) (hodd : Odd n) (hn : 665 ≤ n) :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ (∃ g : Fin m → G, Subgroup.closure (Set.range g) = ⊤) ∧ ∀ x : G, x ^ n = 1 :=
  bounded (odd_from_93 m n hm (by omega) hodd)

/-- The bounded Burnside problem for even exponents (Ivanov, for `n ≥ 2 ^ 48` divisible by `2 ^ 9`), in the form in which
it is posed at <https://lean-lang.org/eval/problems/ivanov_burnside_even/>. The statement is taken from there (Apache 2.0). It follows from `eight_from_240`,
so the odd half of this project is not used. -/
theorem ivanov_burnside_even {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ^ 48 ≤ n) (hdvd : 2 ^ 9 ∣ n) :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ (∃ g : Fin m → G, Subgroup.closure (Set.range g) = ⊤) ∧ ∀ x : G, x ^ n = 1 :=
  bounded (eight_from_240 m n hm (by omega) (by omega))

end InfiniteBurnside

#print axioms InfiniteBurnside.odd_from_93
#print axioms InfiniteBurnside.even_from_366
#print axioms InfiniteBurnside.all_from_365
#print axioms InfiniteBurnside.eight_from_240
#print axioms InfiniteBurnside.from_233
#print axioms InfiniteBurnside.power_trivial
#print axioms InfiniteBurnside.novikov_adian_burnside_odd
#print axioms InfiniteBurnside.ivanov_burnside_even
