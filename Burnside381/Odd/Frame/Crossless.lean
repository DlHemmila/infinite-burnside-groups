import Burnside381.Odd.Frame.AllLaps
import Burnside381.Odd.Frame.AdvanceN

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# No whole later lap in the overlap of two preferred paths

`Separated` (file `AllLaps`): if `a → b` and `o → a` are preferred and both contain the same directed lap, then not at the same
place. Here it is proved for the words of the next stage, from a real filling: `filling` is the interface `Pass` for
`advance s`. It needs the rule of three laps and the room for `n`, and nothing about `Separated` at the stage before.
-/

namespace Paths.Scene.Measure
open NoReturn (Same)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {u v : Point C} [Ungapped O] [Narrow O]

omit [Ungapped O] [Narrow O] in
theorem Same.dep {L : Line O} {a b : G} (h : Same L a b) : ∃ i, Dep L (fun _ => a) i ∧ Dep L (fun _ => b) i := by
  obtain ⟨i, D, E, x, y⟩ := h
  exact ⟨i, ⟨0, fun _ _ => ⟨_, x⟩⟩, ⟨0, fun _ _ => ⟨_, y⟩⟩⟩

/-- **Two points which leave a line at the same place, seen from either end of it, have prices at most `d + 3` laps apart.** -/
theorem same_price (K : Policy C) (h : Same (C.ln X.1) (C.pt u.1) (C.pt v.1) ∨ Same (C.ln X.1).rev (C.pt u.1) (C.pt v.1)) :
    Tight.dst (K.lap X.1 u.1) (K.lap X.1 v.1) ≤ O.d + 3 := by
  rcases h with h | h
  · obtain ⟨i, x, y⟩ := Same.dep h
    have e : raw X u = raw X v := by
      unfold raw; rw [(point_dep X u).unique x, (point_dep X v).unique y]
    have a := point_cost10 K X u
    have b := point_cost10 K X v
    unfold Tight.dst; omega
  · obtain ⟨i, x, y⟩ := Same.dep h
    have a := K.fullRange X.2 (point_ne u X) (.inl ⟨u.2, rfl⟩) (point_dep X u) x
    have b := K.fullRange X.2 (point_ne v X) (.inl ⟨v.2, rfl⟩) (point_dep X v) y
    have a' := Narrow.three _ _ _ _ (point_dep X u) x
    have b' := Narrow.three _ _ _ _ (point_dep X v) y
    unfold Line.width at a b a' b'
    unfold Tight.dst; omega

end Paths.Scene.Measure

namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} [Ungapped O] [Narrow O]
    {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n} {odd : n % 2 = 1}

/-- The next stage as a filling of this one. -/
def filling (s : FrameStep r₀ d n hn odd) : NoReturn.Pass R (advance s) (turns r₀ d n hn odd) where
  pt := fun x => .point x
  inj := fun h => Obj.point.inj h
  plain := fun _ h => h
  depth := rfl
  sub := fun w h => ((path_iff (r₀ := r₀) (d := d) (hn := hn) (odd := odd) w).mp h).1
  later := fun _ h => h
  tight := fun w h x => by
    have t := close_move x ((path_iff (r₀ := r₀) (d := d) (hn := hn) (odd := odd) w).mp h).2
    rw [mul_one] at t
    exact t
  kernel := fun w h => by
    rw [new_ev, ← toNew_one] at h
    obtain ⟨g, k, e⟩ := toNew_eq.mp h
    exact pointOrbit.mpr ⟨g, k, congrArg Obj.point e⟩
  view := by
    intro a z Y line far
    have room := hn.lift
    have five := hn.five
    have ge := ReadingModel.gates O.d d
    have top := Policy.safe_top (allScene r₀) d
    change 2 * (10050 * n) - 20100 * (O.d + 6 + (Policy.safePolicy (allScene r₀) d).top : Int) ≤
      Tight.dst ((Policy.safePolicy (allScene r₀) d).grid Y (.point a)) ((Policy.safePolicy (allScene r₀) d).grid Y (.point z)) at far
    rw [top] at far
    obtain ⟨ℓ, q, _, _, way, t⟩ := showsN (Policy.safePolicy (allScene r₀) d) ⟨Y, line⟩ ⟨.point a, fun h => h⟩ ⟨.point z, fun h => h⟩
      (k := O.d) (Nat.le_refl _) (by
        refine Int.lt_of_lt_of_le ?_ far
        omega)
    have ph : ℓ.Phase q := t.str.choose_spec.2.phase
    refine ⟨ℓ, q, way.cur line, ph, t.block, fun u v h => ?_⟩
    have p := same_price (X := ⟨Y, line⟩) (u := ⟨.point u, fun h => h⟩) (v := ⟨.point v, fun h => h⟩) (Policy.safePolicy (allScene r₀) d) (by
      rcases way with rfl | rfl
      · exact h
      · rw [Line.rev_rev] at h; exact h.symm)
    change Tight.dst ((Policy.safePolicy (allScene r₀) d).grid Y (.point u)) ((Policy.safePolicy (allScene r₀) d).grid Y (.point v)) <
      20100 * (O.d + 3 : Int) + 1
    change Tight.dst ((Policy.safePolicy (allScene r₀) d).lap Y (.point u)) ((Policy.safePolicy (allScene r₀) d).lap Y (.point v)) ≤ O.d + 3 at p
    unfold Policy.grid Tight.dst at *
    omega

end Paths.Scene.Measure.RealN
