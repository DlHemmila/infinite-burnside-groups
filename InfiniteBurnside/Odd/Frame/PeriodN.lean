import InfiniteBurnside.Odd.Frame.PassN

/-! # Powers at the next stage

The statement (8.9) of docs/odd.md passes to the next stage (`periodic_step`). -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false

namespace Paths.Scene.Measure.SpinN
open RealN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
variable [Ungapped O] [Narrow O] {r₀ : Raw R} {markSize : 6 ≤ O.d} {n : Int} {hn : Room O.d n} {odd : n % 2 = 1}

/-- The geometric step for preferred words also propagates periods.
All selection, inverse and long-window bounds are internal. -/
theorem periodic_step (step : FrameStep r₀ markSize n hn odd) (framed : Framed O)
    (old : O.Periods n.toNat) : (advance step).Periods n.toNat := by
  intro z hz
  obtain ⟨a, rfl⟩ : ∃ a, toNew R n a = z := Quotient.exists_rep z
  obtain ⟨f, hf', s⟩ := small_lift r₀ markSize n hn odd a
  rw [← hf'] at hz ⊢
  have hf : gpow f n.toNat ≠ 1 := by
    intro h; apply hz; rw [new_pow, h, toNew_one]
  obtain ⟨U, W, Z, a, m, lap, w, hm, e⟩ := old f hf
  have d := congrArg (toNew R n) e
  rw [toNew_mul, toNew_mul, ← new_pow] at d
  have size := hn.size
  have late : ¬ R.Cur U := by
    intro cur
    have v := kills_current r₀ (n := n) (by omega) cur w
    have u := gp_swap d n.toNat
    rw [gp_mul, Nat.mul_comm, ← gp_mul, v, gp_unit, mul_one] at u
    exact hz (mul_right_cancel (u.trans (one_mul _).symm))
  obtain ⟨L, T, p⟩ := passes r₀ markSize n hn framed odd step lap late w hm (small_change r₀ markSize n hn e s)
  refine ⟨U, L, T, toNew R n a, m, ⟨lap, late⟩, p, hm, ?_⟩
  rw [new_ev]
  exact d

end Paths.Scene.Measure.SpinN
