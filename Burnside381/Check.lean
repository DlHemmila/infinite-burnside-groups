import Burnside381.Statement
import Burnside381.Main

/-!
# The statements are proved

Each theorem below has one of the statements of `Burnside381/Statement.lean` as its type and no other hypothesis.
-/

namespace Burnside381

theorem odd_from_97 : OddFrom97 := fun m n hm hn odd => by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact EB.all_odd (α := Fin m) (dvd_refl n) hn (Nat.odd_iff.mp odd)

theorem even_from_382 : EvenFrom382 := fun m n hm hn _ => EB.all381 m n hm (by omega)

theorem all_from_381 : AllFrom381 := fun m n hm hn => EB.all381 m n hm hn

theorem eight_from_312 : EightFrom312 := fun m n hm hn h => by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact EB.all_mod (α := Fin m) (by omega) (.inl (by omega))

theorem from_305 : From305 := fun m n hm hn h => by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact EB.all_mod (α := Fin m) hn (by by_cases e : n % 8 = 4 <;> [exact .inr (h e); exact .inl e])

/-- Every element of the free Burnside group satisfies `x ^ n = 1`. -/
theorem power_trivial {α : Type} {n : ℕ} (x : FreeBurnside α n) : x ^ n = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨w, rfl⟩)

/-- The bounded Burnside problem for odd exponents from 665 on (Novikov and Adian, with Adian's bound), in the form in which
it is posed at <https://lean-lang.org/eval/problems/novikov_adian_burnside_odd/>. The statement is taken from there (Apache 2.0). It follows from `odd_from_97`. -/
theorem novikov_adian_burnside_odd {m n : ℕ} (hm : 2 ≤ m) (hodd : Odd n) (hn : 665 ≤ n) :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ (∃ g : Fin m → G, Subgroup.closure (Set.range g) = ⊤) ∧ ∀ x : G, x ^ n = 1 := by
  refine ⟨FreeBurnside (Fin m) n, inferInstance, odd_from_97 m n hm (by omega) hodd,
    ⟨fun i => QuotientGroup.mk' _ (FreeGroup.of i), ?_⟩, power_trivial⟩
  have e : Set.range (fun i => QuotientGroup.mk' (Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) (FreeGroup.of i)) =
      (QuotientGroup.mk' _) '' Set.range (FreeGroup.of (α := Fin m)) := by
    rw [← Set.range_comp]; rfl
  rw [e, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact QuotientGroup.mk'_surjective _

end Burnside381

#print axioms Burnside381.odd_from_97
#print axioms Burnside381.even_from_382
#print axioms Burnside381.all_from_381
#print axioms Burnside381.eight_from_312
#print axioms Burnside381.from_305
#print axioms Burnside381.power_trivial
#print axioms Burnside381.novikov_adian_burnside_odd
