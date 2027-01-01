import Burnside381.Odd.Frame.SpinChangeN

/-! # A lift that moves no line too far

Each element of the next group has a lift `t` with fewer than `n / 2` laps between the
prices of `t⁻¹ X` and `t X` on each line `X` which it moves (`small_lift`). See (8.9) of
docs/odd.md. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure.SpinN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1)
local notation "π" => coord r₀ d n hn
local notation "K" => Policy.safePolicy (allScene r₀) d
local notation "P" => ridge111 (K) d n (roomy hn)
local notation "𝕃" => Observer (allScene r₀)
local notation "g" => spins r₀ d n hn

/-- A lift of the quotient element measures strictly less than half
a turn between the previous and next images of each moving line. -/
def SmallAt (t : G) : Prop :=
  ∀ X, IsLine X → X ≠ act t⁻¹ X → (π).d X (act t⁻¹ X) (act t X) < (π).H

include odd in
theorem small_lift (a : G) : ∃ t, toNew R n t = toNew R n a ∧ SmallAt r₀ d n hn t := by
  let F : Ridge.Motion (P) → Prop := fun h =>
    ∃ t : G, toNew R n t = toNew R n a ∧ g t = h
  have stable : Ridge.Motion.Stable F := by
    rintro _ ⟨t,eq,rfl⟩ X h
    obtain ⟨f,e,ch⟩ := change r₀ d n hn odd t X h
    exact ⟨_,⟨f,e.trans eq,rfl⟩,ch⟩
  have c := extra111 (K) d n (roomy hn) odd
  obtain ⟨_,⟨t,eq,rfl⟩,small⟩ := stable.select c (trail111 (K) d n (roomy hn)) ⟨g a,a,rfl,rfl⟩
  refine ⟨t,eq,fun X l nX => ?_⟩
  let W : 𝕃 := ⟨X,l⟩
  have ne : W ≠ move r₀ t⁻¹ W := fun e => nX (congrArg Subtype.val e)
  have m : W ≠ move r₀ t W := by
    intro e
    have := congrArg (move r₀ t⁻¹) e
    rw [move_back] at this
    exact ne this.symm
  have s := small W
  have notie : (g t).angle W ≠ (P).H := c.untied _ _ _
  have h : (g t).angle W < (P).H := by omega
  rw [angle,obs r₀ d n hn _ _ _ ne m] at h
  exact h

end Paths.Scene.Measure.SpinN
