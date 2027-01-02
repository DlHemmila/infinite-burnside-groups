import InfiniteBurnside.Odd.Step.Pivot

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# What a chain of turns looks like when every wide line is a left line or a right line

Only the reading rules `Views L f` are used, with `Fit L f h`. `s` is a bound with `s < f`. A line is *narrow* if `a` and `b` leave it at
most `s` laps apart. Suppose that every visible line which is not narrow is a left line (`Lf`) or a right line (`Rt`). Then every chain
from `u` to `z` gives one of the pictures of `Fork`. `X` is a left line, `Z` a right line, `T` a narrow one.

`F.Spent h a b X c`: `c` is the end of the turn about `X`, up to turns which `X` does not see. On `X` the prices are in the order
`a, b, c`, all different, `a` and `c` more than `h` apart and `b` and `c` at most `h`. So `X` misreads `c`.
`F.Spent h b a Z c`: the same from the other side, `c` is the start of the turn about `Z`.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h s : Int} {I Z' : Type} {F : Views L f I Z'} {X Y T Z : I} {a b c t u v x y z : Z'}

/-- (8.5) in departures. -/
theorem Turn.raw_far (q : F.Turn h a b X u z) :
    h + 1 - L ≤ dst (F.r X b) (F.r X u) ∧ h + 1 - L ≤ dst (F.r X a) (F.r X z) := ⟨q.long.2, q.long.1⟩

/-- (6.6) *Arms.* On a line with departures less than `f` apart both ends of the turn stick out by more than the error. -/
theorem Turn.arms_of (g : Fit L f h) (q : F.Turn h a b X u z) (small : dst (F.r X a) (F.r X b) < f) :
    (∀ t, F.p X t = F.p X u → Beyond (L + 1) (F.r X a) (F.r X b) (F.r X t)) ∧
    (∀ t, F.p X t = F.p X z → Beyond (L + 1) (F.r X a) (F.r X b) (F.r X t)) := by
  have := F.cost X a
  have := F.cost X b
  have ord := q.order
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := q
  constructor <;> intro t e <;> have := F.cost X t <;> unfold Beyond <;> unfold dst at * <;> omega

/-- (6.6) Two visible turns in a row are never both about lines with departures less than `f` apart. -/
theorem two_short (g : Fit L f h) {u₁ z₁ u₂ z₂ : Z'} (p : F.Pulse h a b X u₁ z₁) (q : F.Pulse h a b Y u₂ z₂)
    (e : F.Equal a b z₁ u₂) (s1 : dst (F.r X a) (F.r X b) < f) (s2 : dst (F.r Y a) (F.r Y b) < f) : False :=
  p.touch q e (w := z₁) ((p.turn.arms_of g s1).2 z₁ rfl) ((q.turn.arms_of g s2).1 z₁ (e Y q.live))

/-- The line of such a turn separates all points with the prices of the two ends. -/
theorem Pulse.across_of (g : Fit L f h) (q : F.Pulse h a b X x y) (e : F.Equal a b u x) (k : F.Equal a b y z)
    (small : dst (F.r X a) (F.r X b) < f) : F.Across a b u z X := by
  obtain ⟨a1, a2⟩ := q.turn.arms_of g small
  have b1 := a1 u (e X q.live)
  have b2 := a2 z (k X q.live).symm
  have ord := q.turn.order
  have e1 := e X q.live
  have e2 := k X q.live
  have ca := F.cost X a
  have cb := F.cost X b
  have cu := F.cost X u
  have cz := F.cost X z
  unfold Beyond at b1 b2
  unfold Across
  omega

/-- A turn about a narrow line `T` leads from `c` to `t`, up to turns which `T` does not see. -/
structure Turned (F : Views L f I Z') (h s : Int) (a b : Z') (T : I) (c t : Z') : Prop where
  narrow : dst (F.r T a) (F.r T b) ≤ s
  /-- `c` and `t` stick out on `T` by `L + 1` laps, on opposite sides of `a` and `b` -/
  across : F.Across a b c t T
  start : F.Spent h b a T c
  finish : F.Spent h a b T t

theorem Turned.flip (q : F.Turned h s a b T c t) : F.Turned h s b a T t c := by
  refine ⟨by have := q.narrow; unfold dst at *; omega, ?_, q.finish, q.start⟩
  have := q.across
  unfold Across at *; omega

theorem Pulse.turned (g : Fit L f h) (sf : s < f) (q : F.Pulse h a b T x y) (e : F.Equal a b c x) (k : F.Equal a b y t)
    (small : dst (F.r T a) (F.r T b) ≤ s) : F.Turned h s a b T c t :=
  ⟨small, q.across_of g e k (by omega), q.flip.spent e.swap, q.spent k⟩

/-- **The pictures of a chain from `u` to `z`.** -/
inductive Fork (F : Views L f I Z') (h s : Int) (Lf Rt : I → Prop) (a b u z : Z') : Prop where
  /-- one point is misread by a left line and by a right line -/
  | pair {X Z : I} {c : Z'} : Lf X → Rt Z → F.Spent h a b X c → F.Spent h b a Z c → Fork F h s Lf Rt a b u z
  /-- a narrow line between a left line and a right line, with the actual ends `c` and `t` of its turn -/
  | between {X T Z : I} {c t : Z'} : Lf X → Rt Z → F.Spent h a b X c → F.Pulse h a b T c t → dst (F.r T a) (F.r T b) ≤ s →
      F.Spent h b a Z t → Fork F h s Lf Rt a b u z
  /-- there is no left line, and the right line misreads `u` -/
  | noLeft {Z : I} : Rt Z → F.Spent h b a Z u → Fork F h s Lf Rt a b u z
  /-- there is no left line, but a narrow line before the right line -/
  | noLeftTurn {T Z : I} {c : Z'} : Rt Z → F.Turned h s a b T u c → F.Spent h b a Z c → Fork F h s Lf Rt a b u z
  /-- there is no right line, and the left line misreads `z` -/
  | noRight {X : I} : Lf X → F.Spent h a b X z → Fork F h s Lf Rt a b u z
  /-- there is no right line, but a narrow line behind the left line -/
  | noRightTurn {X T : I} {c : Z'} : Lf X → F.Spent h a b X c → F.Turned h s a b T c z → Fork F h s Lf Rt a b u z

/-- How a point inside the chain was reached. -/
private inductive State (F : Views L f I Z') (h s : Int) (Lf : I → Prop) (a b u : Z') : Z' → Prop where
  | left {X c} : Lf X → ¬ F.Pinned X a b → F.Spent h a b X c → State F h s Lf a b u c
  | first {T x y c} : dst (F.r T a) (F.r T b) ≤ s → F.Equal a b u x → F.Pulse h a b T x y → F.Equal a b y c →
      State F h s Lf a b u c
  | after {X T x y c} : Lf X → F.Spent h a b X x → dst (F.r T a) (F.r T b) ≤ s → F.Pulse h a b T x y →
      F.Equal a b y c → State F h s Lf a b u c

private theorem walk (g : Fit L f h) (sf : s < f) {Lf Rt : I → Prop}
    (kind : ∀ X, ¬ F.Pinned X a b → s < dst (F.r X a) (F.r X b) → Lf X ∨ Rt X) {i : Nat}
    (q : F.Sequence h a b c z i) (st : State F h s Lf a b u c) :
    F.Fork h s Lf Rt a b u z ∨ ∃ T, dst (F.r T a) (F.r T b) ≤ s ∧ F.Across a b u z T := by
  induction q with
  | done e =>
    cases st with
    | left l v x => exact .inl (.noRight l (x.eq (e _ v)))
    | first n e₁ p e₂ => exact .inr ⟨_, n, p.across_of g e₁ (e₂.trans e) (Int.lt_of_le_of_lt n sf)⟩
    | after l x n p e₂ => exact .inl (.noRightTurn l x (p.turned g sf (fun _ _ => rfl) (e₂.trans e) n))
  | @step c x y _ Y _ e p _ ih =>
    by_cases n : dst (F.r Y a) (F.r Y b) ≤ s
    · cases st with
      | left l v q => exact ih (.after l (q.eq (e _ v)) n p (fun _ _ => rfl))
      | first n' e₁ p' e₂ => exact (two_short g p' p (e₂.trans e) (Int.lt_of_le_of_lt n' sf) (Int.lt_of_le_of_lt n sf)).elim
      | after l q n' p' e₂ => exact (two_short g p' p (e₂.trans e) (Int.lt_of_le_of_lt n' sf) (Int.lt_of_le_of_lt n sf)).elim
    · rcases kind Y p.live (by omega) with l | r
      · exact ih (.left l p.live (p.spent (fun _ _ => rfl)))
      · cases st with
        | left l _ q => exact .inl (.pair l r q (p.flip.spent e.swap))
        | first n' e₁ p' e₂ => exact .inl (.noLeftTurn r (p'.turned g sf e₁ e₂ n') (p.flip.spent e.swap))
        | after l q n' p' e₂ => exact .inl (.between l r q p' n' (p.flip.spent (e₂.trans e).swap))

/-- **Every chain of `Row.cases` gives one of the pictures,** or one narrow line (visible or not) separates `u` and `z`, or `u = z`. -/
theorem fork (g : Fit L f h) (sf : s < f) (Ls : L ≤ s) {Lf Rt : I → Prop}
    (kind : ∀ X, ¬ F.Pinned X a b → s < dst (F.r X a) (F.r X b) → Lf X ∨ Rt X)
    (chain : u = z ∨ (∃ X, F.Pinned X a b ∧ F.Across a b u z X) ∨ ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ F.Sequence h a b u z i) :
    F.Fork h s Lf Rt a b u z ∨ (∃ T, dst (F.r T a) (F.r T b) ≤ s ∧ F.Across a b u z T) ∨ u = z := by
  rcases chain with e | ⟨X, p, ac⟩ | ⟨i, i1, _, q⟩
  · exact .inr (.inr e)
  · exact .inr (.inl ⟨X, by have := p.close; omega, ac⟩)
  · cases q with
    | done => omega
    | @step _ x y _ Y _ e p q =>
      by_cases n : dst (F.r Y a) (F.r Y b) ≤ s
      · exact (walk g sf kind q (.first n e p (fun _ _ => rfl))).imp_right .inl
      · rcases kind Y p.live (by omega) with l | r
        · exact (walk g sf kind q (.left l p.live (p.spent (fun _ _ => rfl)))).imp_right .inl
        · exact .inl (.noLeft r (p.flip.spent e.swap))

/-- (8.7), (5.4) If the departures on narrow lines are close enough together, the picture `between` has one point which serves
both lines. So it is a `pair`. -/
theorem between_one (g : Fit L f h) (few : 2 * f + 2 * L + s ≤ 2 * h + 2) (q : F.Pulse h a b T c t)
    (small : dst (F.r T a) (F.r T b) ≤ s) (x : F.Spent h a b X c) (y : F.Spent h b a Z t) :
    ∃ c', F.Spent h a b X c' ∧ F.Spent h b a Z c' := by
  by_cases chX : F.p X t = F.p X c
  · exact ⟨t, x.eq chX.symm, y⟩
  by_cases chY : F.p Z c = F.p Z t
  · exact ⟨c, x, y.eq chY.symm⟩
  have l1 := q.turn.latch g x chX
  have l2 := q.turn.flip.latch g y chY
  have b1 := between x.active (x.ne q.turn)
  have b2 := between y.active (y.ne q.turn.flip)
  have spin := q.turn.spin
  unfold dst at *; omega

/-- The pictures without `between`, if there is not enough room for it. -/
theorem Fork.short {Lf Rt : I → Prop} (q : F.Fork h s Lf Rt a b u z) (g : Fit L f h) (few : 2 * f + 2 * L + s ≤ 2 * h + 2) {P : Prop}
    (pair : ∀ X Z c, Lf X → Rt Z → F.Spent h a b X c → F.Spent h b a Z c → P)
    (noLeft : ∀ Z, Rt Z → F.Spent h b a Z u → P)
    (noLeftTurn : ∀ T Z c, Rt Z → F.Turned h s a b T u c → F.Spent h b a Z c → P)
    (noRight : ∀ X, Lf X → F.Spent h a b X z → P)
    (noRightTurn : ∀ X T c, Lf X → F.Spent h a b X c → F.Turned h s a b T c z → P) : P := by
  cases q with
  | pair l r x y => exact pair _ _ _ l r x y
  | between l r x t n y =>
    obtain ⟨c, x, y⟩ := between_one g few t n x y
    exact pair _ _ _ l r x y
  | noLeft r y => exact noLeft _ r y
  | noLeftTurn r t y => exact noLeftTurn _ _ _ r t y
  | noRight l x => exact noRight _ l x
  | noRightTurn l x t => exact noRightTurn _ _ _ l x t

end Views
end Reading
