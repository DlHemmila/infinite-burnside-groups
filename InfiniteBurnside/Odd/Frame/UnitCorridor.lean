import InfiniteBurnside.Odd.Frame.ReducedPeel

set_option autoImplicit false
namespace Sharp
variable {α : Type} {P : Proj α} {R : Rot P} {a b u v z X Y : α} {k : Int}

namespace Proj

/-- From every observer at least one of the two endpoints is short. -/
def Between (P : Proj α) (a b u : α) : Prop :=
  ∀ Y, P.line Y → P.d Y u a < P.H ∨ P.d Y u b < P.H

/-- A point tight from the pivot and far from a on it cannot be
far from both a and b elsewhere if the readings of a and b separate. -/
theorem between_pivot (x : P.line X) (nu : ¬ P.line u) (na : ¬ P.line a)
    (nb : ¬ P.line b) (t : P.Tight u X) (high : P.H < P.d X u a)
    (low : P.d X u b < P.H) : P.Between a b u := by
  intro Y y
  by_cases e : X = Y
  · subst Y; exact .inr low
  have size := P.sizes
  have ux := line_ne nu x
  have uy := line_ne nu y
  have ax := line_ne na x
  have ay := line_ne na y
  have bx := line_ne nb x
  have by' := line_ne nb y
  have short := t Y y (Ne.symm e)
  apply Classical.byContradiction
  intro bad
  have farA : P.H ≤ P.d Y u a := Int.le_of_not_gt fun h => bad (.inl h)
  have farB : P.H ≤ P.d Y u b := Int.le_of_not_gt fun h => bad (.inr h)
  have near : P.d Y X u ≤ P.a := by
    apply Int.le_of_not_gt
    intro h
    have h1 := P.S X Y u x y e ux uy h
    have h2 := P.S Y X a y x (Ne.symm e) ay ax (by rw [h1];arith)
    arith
  have wx : P.d X Y a ≤ 2 * P.lam := by
    apply Int.le_of_not_gt
    intro big
    have w := P.W Y X a y x (Ne.symm e) ay ax big
    arith
  have w := P.W Y X u y x (Ne.symm e) uy ux (by arith)
  have h1 := P.S X Y a x y e ax ay (by arith)
  have h2 := P.S X Y b x y e bx by' (by arith)
  arith

end Proj

namespace Rot

structure Unit (R : Rot P) (a b X u v : α) : Prop where
  pivot : P.line X
  short : P.Tight u X
  atA : P.d X u a < P.H
  atB : P.d X v b < P.H
  pastB : P.H < P.d X u b
  pastA : P.H < P.d X v a
  turn : ∃ k : Int, (k = 1 ∨ k = -1) ∧ v = R.rot X k u

theorem unit_turn (R : Rot P) (nu : ¬ P.line u) (nb : ¬ P.line b)
    (t : P.Tight a b) (x : P.line X) (s : P.Tight u X)
    (left : P.d X u a < P.H) (past : P.H < P.d X u b)
    (right : P.d X (R.rot X k u) b < P.H) :
    R.Unit a b X u (R.rot X k u) := by
  have h := P.sizes
  have mid := t X x (P.line_ne nb x).symm
  have sh := R.shift X k u x (P.line_ne nu x)
  have k0 : k ≠ 0 := by
    intro e
    rw [e, R.zero X u x] at right
    omega
  have past' : P.H < P.d X (R.rot X k u) a := by
    have := (R.crosses (o := a) x (P.line_ne nu x) k0 (by arith)).2.2
    arith
  refine ⟨x,s,left,right,past,past',k,?_,rfl⟩
  by_cases big : 2 ≤ k
  · have := Int.mul_le_mul_of_nonneg_right big (show 0 ≤ 2 * P.H by omega)
    arith
  by_cases small : k ≤ -2
  · have := Int.mul_le_mul_of_nonneg_right small (show 0 ≤ 2 * P.H by omega)
    arith
  omega

/-- A finite chain of full turns in order, with a good lift at every vertex. -/
inductive Corridor (R : Rot P) (a b : α) : α → α → Prop where
  | stop {u} : ¬ P.line u → P.Tight u b → Corridor R a b u u
  | step {u v z X} : ¬ P.line u → P.Between a b u → R.Unit a b X u v →
    Corridor R a b v z → Corridor R a b u z

theorem Peeling.corridor (p : R.Peeling b u z) (na : ¬ P.line a) (nb : ¬ P.line b)
    (t : P.Tight a b) (good : P.Between a b u) : R.Corridor a b u z := by
  induction p with
  | done nu q => exact .stop nu q
  | @turn u z X k nu x s hi lo _ ih =>
    have left := (good X x).resolve_right (Int.not_lt_of_ge (Int.le_of_lt hi))
    have arc := R.unit_turn nu nb t x s left hi lo
    have t' := R.tight_transport x nu s k
    rw [R.fix X k x] at t'
    have new : ¬ P.line (R.rot X k u) := fun h => nu ((R.line_iff _ _ _ x).mp h)
    exact .step nu good arc (ih (Proj.between_pivot x new na nb t' arc.pastA lo))

/-- Short lifts of one target at the ends of one short side are linked by
a finite chain of signed unit turns. Applies at every scale of Sharp.Rot. -/
theorem corridor (p : R.Orbit u z) (nu : ¬ P.line u) (na : ¬ P.line a) (nb : ¬ P.line b)
    (t : P.Tight a b) (tu : P.Tight a u) (tz : P.Tight b z) : R.Corridor a b u z := by
  apply (peel_to p nu nb tz).corridor na nb t
  intro Y y
  have q := tu Y y (P.line_ne nu y).symm
  left
  arith

end Rot
end Sharp
