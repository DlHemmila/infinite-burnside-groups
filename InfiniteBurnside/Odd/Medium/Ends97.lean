import InfiniteBurnside.Odd.Medium.Cut97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # Lines with their ends on both sides of a part of the strip -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Tight (dst)
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b c u z : Point C} {w : Int → A} {v k m : Nat} {x s y : Int} {P D U : List A}

variable {V : List A} {p q : Nat}

private theorem take_seg {p n : Nat} (h : p ≤ n) : seg w 0 n = seg w 0 p ++ seg w (p : Int) (n - p) := by
  conv => lhs; rw [show n = p + (n - p) by omega]
  rw [seg_add, Int.zero_add]

/-- The remote points of a line that separates `c` from `t`. -/
def Remote2 (O : Old S) (n : Line O) (g x y y' : G) : Prop :=
  Shared n.rev g x y ∧ Shared n g x y'

theorem Remote2.left {n : Line O} {g x y y' : G} (T : Stage R g x P w v D) (r : Remote2 O n g x y y') (h : p ≤ 6 * v)
    (no : ¬ Rch O g P w y p) : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O g P w (n.back l) p := by
  obtain ⟨l₀, e⟩ := r.1.eventual
  refine ⟨l₀, fun l hl bad => no ?_⟩
  have s := e l hl (P ++ seg w 0 p) (by
    refine ⟨seg w (p : Int) (6 * v - p) ++ D, ?_⟩
    rw [T.base, take_seg h]; simp only [List.append_assoc])
  obtain ⟨E, t⟩ := bad
  rw [Line.rev_rev] at s
  obtain ⟨E', t'⟩ := s.mpr ⟨E, by rw [t, List.append_assoc]⟩
  exact ⟨E', by rw [← t', List.append_assoc]⟩

/-- A current line cannot cover the last six laps of a maximal run together with the letter behind it. -/
theorem Spot.clash_right (sp : Spot R w v U k x s y) (d : O.d = 6) {L : Line O} {δ : Int} (cl : R.Cur L.V) {i : Nat} (hi : i + 6 ≤ k)
    (on : ∀ j, s + ((i * U.length : Nat) : Int) ≤ j → j ≤ y → w j = L.lab (j + δ)) : False := by
  have c := sp.yl; have e := sp.yu
  have u0 := sp.pos
  have m := Nat.mul_le_mul_right U.length hi
  rw [Nat.add_mul] at m
  have len := same_len d sp.cur cl (sp.part (i := i) (j := 6) hi) (fun j h1 h2 => on j h1 (by omega))
  apply sp.right
  rw [on (y - U.length) (by omega) (by omega), on y (by omega) (Int.le_refl _)]
  have := L.per (y - U.length + δ)
  rw [← this, len]; congr 1; omega

end Paths.Scene.Measure
