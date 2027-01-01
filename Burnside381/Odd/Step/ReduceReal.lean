import Burnside381.Odd.Step.Reduce
import Burnside381.Odd.Step.Inside

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Long runs, part A, for real paths

* `Beyond.end_of` (A2): a point which sticks out on `X` by `d + 4` departures leaves `a → b` exactly like the remote points of `X` in that direction, seen from `a`
  and from `b`. The direction is the one of `C.ln X` if the point lies above, and the opposite one if it lies below.
* `Points.ends`: in the two-point case `c` and `c'` leave `a → b` like the two ends of the middle line.
* `Points.runs`: whole laps on `a → b`, for the middle line (A4) and for the outer ones. `Spent.run`: (A5).
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X Y Z : Observer C} {a b c c' t : Point C} {h : Int} {k : Nat}

/-- `t` leaves `a → b` and `b → a` like all remote points of the line `n` in its direction. -/
def LikeEnd (O : Old S) (n : Line O) (a b t : G) : Prop :=
  ∃ l₀ : Nat, ∀ l, l₀ ≤ l → SameExit O a b t (n.rev.back l) ∧ SameExit O b a t (n.rev.back l)

theorem Shared.like {n : Line O} {x y s : G} (q : Shared n x y s) : LikeEnd O n x y s := by
  obtain ⟨l₀, e⟩ := q.eventual
  obtain ⟨l₁, f⟩ := q.swap.eventual
  exact ⟨l₀ + l₁, fun l hl => ⟨e l (by omega), f l (by omega)⟩⟩

/-- **(A2)** -/
theorem Beyond.shared [Narrow O] (q : Reading.Beyond (O.d + 4) (raw X a) (raw X b) (raw X t)) :
    (max (raw X a) (raw X b) + (O.d + 4) ≤ raw X t ∧ Shared (C.ln X.1) (C.pt a.1) (C.pt b.1) (C.pt t.1)) ∨
    (raw X t + (O.d + 4) ≤ min (raw X a) (raw X b) ∧ Shared (C.ln X.1).rev (C.pt a.1) (C.pt b.1) (C.pt t.1)) := by
  let L := C.ln X.1
  rcases q with low | high
  · right
    refine ⟨low, ?_⟩
    have f : L.Phase ((raw X t + 3) * L.p) := ⟨_, rfl⟩
    have l (e : Point C) (he : raw X t + (O.d + 4) ≤ raw X e) :
        ∃ P, Str O (C.pt e.1) (C.pt t.1) L.rev (-((raw X t + 3) * L.p + O.d * L.p)) O.d P := by
      have v := block3 (X := X) (a := t) (b := e) (k := O.d) (Nat.le_refl _) (i := raw X t + 3) (Int.le_refl _) (by omega)
      exact Str.of_shows ⟨L.rev_phase (f.add O.d), 0, fun _ _ => v.flip f⟩
    obtain ⟨P, x⟩ := l a (by omega)
    obtain ⟨Q, y⟩ := l b (by omega)
    exact ⟨_, _, _, x, y⟩
  · left
    refine ⟨high, ?_⟩
    let j := max (raw X a) (raw X b) + 3
    have g : L.Phase (j * L.p) := ⟨_, rfl⟩
    have r (e : Point C) (he : raw X e + 3 ≤ j) : ∃ P, Str O (C.pt e.1) (C.pt t.1) L (j * L.p) O.d P := by
      have v := block3 (X := X) (a := e) (b := t) (k := O.d) (Nat.le_refl _) he (by unfold j; omega)
      exact Str.of_shows ⟨g, 0, fun _ _ => v⟩
    obtain ⟨P, x⟩ := r a (by unfold j; omega)
    obtain ⟨Q, y⟩ := r b (by unfold j; omega)
    exact ⟨_, _, _, x, y⟩

theorem Beyond.end_of [Narrow O] (q : Reading.Beyond (O.d + 4) (raw X a) (raw X b) (raw X t)) :
    ∃ n, C.Way X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt t.1) := by
  rcases Beyond.shared q with ⟨_, s⟩ | ⟨_, s⟩
  · exact ⟨_, .inl rfl, s.like⟩
  · exact ⟨_, .inr rfl, s.like⟩

/-- Two points which stick out on opposite sides leave `a → b` like the two ends of the line. -/
theorem Across.ends [Ungapped O] [Narrow O] (K : Policy C) (q : (views111 K).Across a b c t X) :
    ∃ n, C.Way X.1 n ∧ LikeEnd O n.rev (C.pt a.1) (C.pt b.1) (C.pt c.1) ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt t.1) := by
  have pick : ∀ {x y : Point C}, raw X x + (O.d + 4) ≤ min (raw X a) (raw X b) → max (raw X a) (raw X b) + (O.d + 4) ≤ raw X y →
      Shared (C.ln X.1).rev (C.pt a.1) (C.pt b.1) (C.pt x.1) ∧ Shared (C.ln X.1) (C.pt a.1) (C.pt b.1) (C.pt y.1) := by
    intro x y l r
    constructor
    · rcases Beyond.shared (X := X) (a := a) (b := b) (t := x) (.inl l) with ⟨o, _⟩ | ⟨_, s⟩
      · omega
      · exact s
    · rcases Beyond.shared (X := X) (a := a) (b := b) (t := y) (.inr r) with ⟨_, s⟩ | ⟨o, _⟩
      · exact s
      · omega
  rcases q with ⟨l, r⟩ | ⟨l, r⟩
  · obtain ⟨s, s'⟩ := pick (show raw X c + (O.d + 4) ≤ _ from l) (show _ ≤ raw X t from r)
    exact ⟨_, .inl rfl, s.like, s'.like⟩
  · obtain ⟨s, s'⟩ := pick (show raw X t + (O.d + 4) ≤ _ from l) (show _ ≤ raw X c from r)
    exact ⟨_, .inr rfl, by rw [Line.rev_rev]; exact s'.like, s.like⟩

/-- `k` whole laps of `X` lie on `a → b`. -/
def Run (k : Nat) (a b : Point C) (X : Observer C) : Prop := ∃ n q H, C.Way X.1 n ∧ Str O (C.pt a.1) (C.pt b.1) n q k H

/-- **(A5)** If `b` and `c` leave `X` at the same place, `X` has `h - d - 6` laps on the base. At 97 these are 36. -/
theorem Spent.run [Ungapped O] [Narrow O] (K : Policy C) (q : (views111 K).Spent h a b X c) (e : raw X c = raw X b) (k7 : O.d ≤ k)
    (big : (k : Int) + O.d + 6 ≤ h) : Run k a b X := by
  have f : h + 1 - (O.d + 3) ≤ dst (raw X a) (raw X b) := q.base_far e
  exact wide_laps k7 (by omega)

namespace Points
variable [Ungapped O] [Narrow O] {K : Policy C} (P : (views111 K).Points h a b X Y Z c c')
include P

/-- `c` and `c'` leave `a → b` like the two ends of the middle line. -/
theorem ends (g : Reading.Fit (O.d + 3) (K.top + 4) h) :
    ∃ n, C.Way Y.1 n ∧ LikeEnd O n.rev (C.pt a.1) (C.pt b.1) (C.pt c.1) ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt c'.1) :=
  Across.ends K (P.across g)

/-- The outer lines have `h - 2 d - 9` laps on the base. At 97 these are 27. -/
theorem outer_runs (g : Reading.Fit (O.d + 3) (K.top + 4) h) (k7 : O.d ≤ k) (big : (k : Int) + 2 * O.d + 9 ≤ h) : Run k a b X ∧ Run k a b Z := by
  have l : h + 1 - 2 * (O.d + 3) ≤ dst (raw X a) (raw X b) := (P.outer g).2.2
  have r : h + 1 - 2 * (O.d + 3) ≤ dst (raw Z b) (raw Z a) := (P.flip.outer g).2.2
  exact ⟨wide_laps k7 (by omega), wide_laps k7 (by unfold dst at *; omega)⟩

/-- **(A4)** Whole laps of the middle line on the base. At 97 these are 17, with one exact sight 26, with both 35. -/
theorem middle_run (g : Reading.Fit (O.d + 3) (K.top + 4) h) (k7 : O.d ≤ k) (big : (k : Int) + 2 * K.top + 2 * O.d + 15 ≤ 2 * h) : Run k a b Y := by
  have m : 2 * h + 1 - 2 * ((K.top : Int) + 4 - 1) - 2 * (O.d + 3) ≤ dst (raw Y a) (raw Y b) := (P.middle g).1
  exact wide_laps k7 (by omega)

theorem middle_run_one (g : Reading.Fit (O.d + 3) (K.top + 4) h) (k7 : O.d ≤ k) (big : (k : Int) + 2 * K.top + O.d + 12 ≤ 2 * h)
    (e : sight Y X = raw Y a ∨ sight Y Z = raw Y b) : Run k a b Y := by
  have m : 2 * h + 1 - 2 * ((K.top : Int) + 4 - 1) - (O.d + 3) ≤ dst (raw Y a) (raw Y b) := (P.middle g).2.1 e
  exact wide_laps k7 (by omega)

theorem middle_run_two (g : Reading.Fit (O.d + 3) (K.top + 4) h) (k7 : O.d ≤ k) (big : (k : Int) + 2 * K.top + 9 ≤ 2 * h)
    (e : sight Y X = raw Y a) (e' : sight Y Z = raw Y b) : Run k a b Y := by
  have m : 2 * h + 1 - 2 * ((K.top : Int) + 4 - 1) ≤ dst (raw Y a) (raw Y b) := (P.middle g).2.2 e e'
  exact wide_laps k7 (by omega)

end Points

end Paths.Scene.Measure
