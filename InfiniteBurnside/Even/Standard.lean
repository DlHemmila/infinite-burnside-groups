import InfiniteBurnside.Even.Quotient
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Identify the target by mapping the usual free-group quotient onto
the signed-word quotient. Only surjectivity is needed for infinitude. -/
namespace EB.Standard
open EOdd

abbrev Bur (n : ℕ) : Type := FreeGroup Bool ⧸
  Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n}

variable {n : ℕ}

local instance groupWords : Group (EOdd.Burnside n) where
  one := EPaths.Grp.one
  mul := EPaths.Grp.mul
  inv := EPaths.Grp.inv
  mul_assoc := EPaths.mul_assoc
  one_mul := EPaths.one_mul
  mul_one := EPaths.mul_one
  inv_mul_cancel := EPaths.inv_mul

theorem power (a : EOdd.Burnside n) (k : ℕ) : a ^ k = EPaths.gpow a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', ih]; rfl

def eval (n : ℕ) : FreeGroup Bool →* EOdd.Burnside n := FreeGroup.lift (EOdd.generator n)

theorem onto_eval (n : ℕ) : Function.Surjective (eval n) := by
  intro a
  refine Quotient.inductionOn (s := EOdd.burnSetoid n) a ?_
  intro w
  change ∃ g, eval n g = classOf n w
  have gen (i : Bool) : eval n (FreeGroup.of i) = EOdd.generator n i :=
    FreeGroup.lift_apply_of
  induction w with
  | nil => exact ⟨1, map_one _⟩
  | cons a w ih =>
    obtain ⟨g, hg⟩ := ih
    change ∃ u, eval n u = classOf n [a] * classOf n w
    rcases a with ⟨i, _ | _⟩
    · refine ⟨(FreeGroup.of i)⁻¹ * g, ?_⟩
      rw [map_mul, map_inv, gen, hg]
      have h : EOdd.generator n i * classOf n [(i, false)] = 1 :=
        Quotient.sound (s := EOdd.burnSetoid n) ((EOdd.burnCongruence n).cancel (i, true))
      rw [inv_eq_of_mul_eq_one_right h]
    · exact ⟨FreeGroup.of i * g, by rw [map_mul, gen, hg]; rfl⟩

theorem lift_inf (h : Infinite (EOdd.Burnside n)) : Infinite (Bur n) := by
  let N := Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n}
  have ker : N ≤ (eval n).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    change eval n (w ^ n) = 1
    rw [map_pow, power]
    exact EOdd.Burnside.exponent _
  let φ := QuotientGroup.lift N (eval n) ker
  have surj : Function.Surjective φ := by
    intro a
    obtain ⟨g, hg⟩ := onto_eval n a
    exact ⟨QuotientGroup.mk g, hg⟩
  exact Infinite.of_surjective φ surj

end EB.Standard
