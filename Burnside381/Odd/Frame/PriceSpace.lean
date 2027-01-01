import Burnside381.Odd.Frame.CrossMarks
import Burnside381.Odd.Frame.RidgeLast
import Burnside381.Odd.Frame.SceneReadings

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} (K : Policy C) {X Y Z U V : Observer C}

open Classical in
noncomputable def side (X Y Z : Observer C) : Int :=
  if X=Y ∨ X=Z then 0 else dst (K.grid X.val Y.val) (K.grid X.val Z.val)

theorem side_eq (l : X ≠ Y) (r : X ≠ Z) :
    side K X Y Z = dst (K.grid X.val Y.val) (K.grid X.val Z.val) := by
  rw [side, if_neg (by simp [l,r])]

theorem side_zero (h : K.grid X.val Y.val = K.grid X.val Z.val) :
    side K X Y Z = 0 := by
  unfold side dst;split <;> omega

theorem side_dist {v : Int} (e : v < side K X Y Z) (a : 0 ≤ v) :
    X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ v < dst (K.grid X.val Y.val) (K.grid X.val Z.val) := by
  unfold side at e
  split at e
  · omega
  next l =>
    refine ⟨fun r => l (.inl r),fun r => l (.inr r),?_,e⟩
    rintro rfl;unfold dst at e;omega

theorem side_sym (X Y Z : Observer C) : side K X Y Z = side K X Z Y := by
  by_cases a : X=Y
  · subst Y;simp [side]
  by_cases b : X=Z
  · subst Z;simp [side]
  rw [side_eq K a b,side_eq K b a]
  unfold dst;omega

theorem side_tri (X Y Z V : Observer C) (h : X ≠ Z) :
    side K X Y V ≤ side K X Y Z + side K X Z V := by
  have pos (A B : Observer C) : 0 ≤ side K X A B := by unfold side dst;split <;> omega
  have := pos Y Z;have := pos Z V
  by_cases a : X=Y
  · have : side K X Y V = 0 := by rw [side,if_pos (.inl a)]
    omega
  by_cases b : X=V
  · have : side K X Y V = 0 := by rw [side,if_pos (.inr b)]
    omega
  rw [side_eq K a b,side_eq K a h,side_eq K h b];unfold dst;omega

end Paths.Scene.Measure
