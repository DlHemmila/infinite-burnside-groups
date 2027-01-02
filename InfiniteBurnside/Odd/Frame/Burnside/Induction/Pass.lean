import InfiniteBurnside.Odd.Frame.Burnside.Induction.Stride
import InfiniteBurnside.Odd.Frame.Burnside.Paths.Framework

set_option autoImplicit false
set_option linter.unusedSectionVars false

/- A common finite bound on all the observers, assuming small local turns. -/
namespace Paths.Scene
open Tight
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) [Paths.Scene.Ungapped O]
variable {p q : Obj R → Int} {t x y : G}

theorem walk_reverse (t : G) (k : Int) : walk t⁻¹ (-k) = walk t k := by
  by_cases h : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, k = ↑m := ⟨k.toNat, by omega⟩
    rw [walk_minus, walk_nat, inv_inv]
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, k = -(m : Int) := ⟨(-k).toNat, by omega⟩
    rw [Int.neg_neg, walk_nat, walk_minus]

end Paths.Scene

/- Preserve the periodic assertion through an actual filling. Only the
   small-turn selection lemma is needed in addition to Old and Ranks. -/

/- The periodic induction step. A current mark kills the element.
   A later mark passes unchanged once the lift has small local turns. -/
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}

namespace Scene
variable (R) (n : Int)

theorem new_pow (g : G) (j : Nat) : gpow (toNew R n g) j = toNew R n (gpow g j) := by
  induction j with
  | zero => rfl
  | succ i ih => rw [gpow, ih, gpow, toNew_mul]

theorem tau_gap (X : Obj R) (i : Int) : toNew R n (tau X (i * n)) = 1 := by
  rw [← toNew_one]
  exact Eq.symm (toNew_eq.mpr ⟨_, Ker.of_tau _ _ _, (mul_one _).symm⟩)

theorem kills_lap (hn : 0 ≤ n) (q : Quotient (rawSetoid R)) :
    gpow (toNew R n (S.ev (pickRep q).ln.V)) n.toNat = 1 := by
  let a : Raw R := pickRep q
  have h := a.turn_vtx n 0
  have e := a.ln.vtx_sg (show (0 : Int) ≤ 0 + (n.toNat : Int) * a.ln.p from
    Int.le_add_of_nonneg_right (Int.mul_nonneg (by omega) (by omega)))
  rw [a.ln.sg_phase a.ln.phase_zero n.toNat rfl, S.ev_wpow, Int.toNat_of_nonneg hn] at e
  have he : a.ln.vtx 0 * gpow (S.ev a.ln.V) n.toNat = a.turn n * a.ln.vtx 0 := by
    rw [← e, ← h]; group; rfl
  have t := tau_gap R n (.line q) 1
  rw [Int.one_mul] at t
  change toNew R n (a.turn n) = 1 at t
  have b := congrArg (toNew R n) he
  rw [toNew_mul, toNew_mul, t, one_mul] at b
  rw [new_pow]
  exact mul_left_cancel (b.trans (mul_one _).symm)

variable {R n}
theorem kills_current (r₀ : Raw R) {U W Z : List A} (hn : 0 ≤ n) (cur : R.Cur U)
    (w : O.Pref (W ++ wpow U O.d ++ Z)) : gpow (toNew R n (S.ev U)) n.toNat = 1 := by
  obtain ⟨X, ℓ, i, l, h, _, rfl, _⟩ := allScene_full r₀ U W Z cur w 1
  obtain ⟨q, rfl⟩ := (isLine_iff X).mp l
  rcases h with rfl | rfl
  · exact kills_lap R n hn q
  · rw [Line.rev_V, S.ev_winv, toNew_inv, gp_inv]
    change (gpow (toNew R n (S.ev (pickRep q).ln.V)) n.toNat)⁻¹ = 1
    rw [kills_lap R n hn q, inv_one]

variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) [Paths.Scene.Ungapped O]

end Scene
end Paths
