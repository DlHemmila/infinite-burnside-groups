import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Position

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Two small lemmas on the periodic word of a later lap -/

namespace Paths.Scene

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
  {a u z : G} {P₀ P : List A} {w : Int → A} {v m : Nat} {nn : Line O} {q : Int}
  {r₀ : Raw R} {markSize : 6 ≤ O.d} {n : Int} [Paths.Scene.Ungapped O]

omit [Paths.Scene.Ungapped O] in
theorem reversed_late (L : Late R w v) :
    Late R (rv S.bar w) v := by
  have eq : seg (rv S.bar w) 0 v = S.winv (seg w 0 v) := by
    rw [seg_rv, show -(0 : Int) - v = -1 * (v : Int) by omega, L.lap_at]
  refine ⟨L.v_pos, ?_, by rw [eq]; exact O.lap_inv _ L.lap, ?_, ?_⟩
  · intro i
    unfold rv
    rw [show -(i + (v : Int)) - 1 = -i - 1 - v by omega, L.per.sub]
  · rw [eq]
    intro h
    have hh := R.cur_inv _ h
    rw [S.winv_winv] at hh
    exact L.later hh
  · obtain ⟨P, T, h⟩ := L.occurs
    refine ⟨S.winv T, S.winv P, ?_⟩
    have hi := h.inv
    rw [S.winv_append, S.winv_append, S.winv_wpow, ← List.append_assoc] at hi
    rw [eq]
    exact hi

end Paths.Scene

namespace Paths.Scene
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {w : Int → A} {v k : Nat} {U V : List A} {x y : Int}

theorem takePower {U : List A} {x : Int} {k d : Nat}
    (hw : seg w x (k * U.length) = wpow U k) (le : d ≤ k) :
    seg w x (d * U.length) = wpow U d := by
  obtain ⟨r, hr⟩ : ∃ r, k = d + r := ⟨k - d, by omega⟩
  rw [hr, Nat.add_mul, seg_add, wpow_add] at hw
  exact (List.append_inj hw (by rw [length_seg, length_wpow])).1

end Paths.Scene
