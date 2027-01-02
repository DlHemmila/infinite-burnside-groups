import InfiniteBurnside.Odd.Frame.Loss121
import InfiniteBurnside.Odd.Frame.PeriodN

/-! # What is lost

A preferred word that is not preferred at the next stage contains a high power of a
remaining lap. This is (8.10) of docs/odd.md. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}
namespace Scene.Measure
variable {u v t : G} {i j h : Nat} {r : Int}

namespace RealN
open Policy.SafeN
variable [Ungapped O] [Narrow O] {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n} {odd : n % 2 = 1}

theorem loss (step : FrameStep r₀ d n hn odd) {w : List A} (hw : O.Pref w)
    (lost : ¬ (advance step).Pref w) (k : Nat) (hk : 2 * (k : Int) + 6 * O.e ≤ n + 1) :
    ∃ U L T, O.Lap U ∧ w = L ++ wpow U k ++ T := by
  have size := hn.size
  have tops := model121.gates _ d
  have de : O.d = O.e+1 := rfl
  have b : ¬ Close r₀ d n hn 1 (S.ev w) := fun t => lost ((path_iff (odd:=odd) _).mpr ⟨hw,t⟩)
  obtain ⟨X,l,far⟩ : ∃ X, IsLine X ∧ (coord r₀ d n hn).H ≤
      (coord r₀ d n hn).d X (.point 1) (.point (S.ev w)) := by
    apply Classical.byContradiction
    intro miss
    exact b (fun X l _ => Int.lt_of_not_ge fun h => miss ⟨X,l,h⟩)
  let J := Policy.safePolicy (allScene r₀) d
  change 10050 * n ≤ Tight.dst (J.grid X (.point 1)) (J.grid X (.point (S.ev w))) at far
  obtain ⟨m,p,i,j,_,L,T,_,_,_,e,_⟩ := display_loss J ⟨X,l⟩
    ⟨.point 1, fun h => h⟩ ⟨.point (S.ev w), fun h => h⟩ (k:=max k O.d) (by omega)
    (show 20100 * ((↑(max k O.d) : Int) + 3 * O.e - 1) <
       Tight.dst (J.grid X (.point 1)) (J.grid X (.point (S.ev w))) by omega)
  change O.pref ((1:G)⁻¹ * S.ev w) = _ at e
  rw [inv_one, one_mul, hw.eq, show max k O.d = k + (max k O.d - k) by omega, wpow_add] at e
  exact ⟨_,L,wpow m.V (max k O.d - k) ++ T,m.lapV,by simpa only [List.append_assoc] using e⟩
end RealN
end Scene.Measure
end Paths
