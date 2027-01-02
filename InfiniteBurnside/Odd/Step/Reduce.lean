import InfiniteBurnside.Odd.Step.OnlyInside

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Long runs, part A: one point, or the two ends of a middle turn

Section A of docs/long-runs.md, for `Views L f` with `Fit L f h`, so for every number of laps. `Q` is any property of the lines of the chain, for example to be from inside.

A chain with one to three visible turns is one of these (`Few`):
* `one`: one visible turn, about `X`. It leads from `u` to `z`, and one of the two arms is longer than the error.
* `point`: `X` is the first line, `Z` the last one, and `c` has the finish price on `X` and the start price on `Z`.
* `points`: three lines `X`, `Y`, `Z`, and `c`, `c'` are the **actual** ends of the turn about `Y`. Both outer prices change across `Y`. What follows is in `Points`.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h : Int} {I Z' : Type} {F : Views L f I Z'} {X Y Z T H : I} {a b c c' s t u x y z : Z'} {Q : I → Prop}

theorem Spent.price_far (q : F.Spent h a b T s) : h + 1 ≤ dst (F.p T s) (F.p T a) ∧ F.p T s ≠ F.p T b := by
  obtain ⟨_, f, _, o⟩ := q
  unfold dst at *; omega

/-- (A5) -/
theorem Spent.raw_far (q : F.Spent h a b X c) : h + 1 - L ≤ dst (F.r X c) (F.r X a) := by
  have := q.price_far.1
  have := F.cost X a
  have := F.cost X c
  unfold dst at *; omega

/-- (A5) If `b` and `c` leave `X` at the same place, `X` has a long run on the base. -/
theorem Spent.base_far (q : F.Spent h a b X c) (e : F.r X c = F.r X b) : h + 1 - L ≤ dst (F.r X a) (F.r X b) := by
  have := q.raw_far
  rw [e] at this
  unfold dst at *; omega

/-- **(A1)** `H` turns from `s` to `t` behind a visible turn about `T`. -/
theorem Turn.arm (g : Fit L f h) (q : F.Turn h a b H s t) (prev : F.Spent h a b T s) :
    L + 1 ≤ dst (F.p H t) (F.p H b) ∧ Beyond (L + 1) (F.r H a) (F.r H b) (F.r H t) := by
  refine ⟨?_, q.apart g prev⟩
  have := q.margin g prev
  unfold dst at *; omega

/-- A point with the finish price on `X` which does not stick out on `X` leaves `X` near `b`. -/
theorem Spent.close (g : Fit L f h) (q : F.Spent h a b X c) (no : ¬ Beyond (L + 1) (F.r X a) (F.r X b) (F.r X c)) :
    dst (F.r X c) (F.r X b) ≤ L ∧ dst (F.p X c) (F.p X b) ≤ 2 * L ∧ h + 1 - 2 * L ≤ dst (F.r X a) (F.r X b) := by
  obtain ⟨_, far, near, off⟩ := q
  have := F.cost X a
  have := F.cost X b
  have := F.cost X c
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  unfold Beyond at no
  unfold dst at *
  omega

/-- The two-point case: three visible turns, and both outer prices change across the middle one. `c`, `c'` are the actual ends of the turn about `Y`. -/
structure Points (F : Views L f I Z') (h : Int) (a b : Z') (X Y Z : I) (c c' : Z') : Prop where
  pulse : F.Pulse h a b Y c c'
  left : F.Spent h a b X c
  right : F.Spent h b a Z c'
  liveX : ¬ F.Pinned X a b
  liveZ : ¬ F.Pinned Z a b
  changeX : F.p X c' ≠ F.p X c
  changeZ : F.p Z c ≠ F.p Z c'

namespace Points
variable (P : F.Points h a b X Y Z c c')
include P

theorem flip : F.Points h b a Z Y X c' c :=
  ⟨P.pulse.flip, P.right, P.left, fun k => P.liveZ k.flip, fun k => P.liveX k.flip, P.changeZ, P.changeX⟩

theorem neX : Y ≠ X := P.left.ne P.pulse.turn
theorem neZ : Y ≠ Z := P.right.ne P.pulse.flip.turn

/-- Both ends stick out on `Y`, on opposite sides. -/
theorem across (g : Fit L f h) : F.Across a b c c' Y := by
  have p := (P.pulse.turn.arm g P.left).2
  have q := (P.pulse.flip.turn.arm g P.right).2
  have ord := P.pulse.turn.order
  have ca := F.cost Y a
  have cb := F.cost Y b
  have cc := F.cost Y c
  have cc' := F.cost Y c'
  have s1 := P.pulse.turn.longStart
  have s2 := P.pulse.turn.longFinish
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  unfold Across
  unfold Beyond at p q
  unfold dst at *
  omega

/-- The outer arms are short: `c` leaves `X` at most `L` from `b`, the price gap is at most `2 L`, and the run of `X` on the base is long. -/
theorem outer (g : Fit L f h) :
    dst (F.r X c) (F.r X b) ≤ L ∧ dst (F.p X c) (F.p X b) ≤ 2 * L ∧ h + 1 - 2 * L ≤ dst (F.r X a) (F.r X b) := by
  refine P.left.close g fun out => ?_
  have q := Beyond.flip (P.pulse.flip.turn.arm g P.right).2
  exact (F.conflict X Y a b c P.neX.symm out q).elim P.liveX P.pulse.live

/-- **(A3)** -/
theorem latch (g : Fit L f h) : dst (F.r Y c) (F.D Y X) < f ∧ dst (F.r Y c') (F.D Y Z) < f := by
  have l := P.pulse.turn.latch g P.left P.changeX
  have r := P.pulse.flip.turn.latch g P.right P.changeZ
  unfold dst at *; omega

/-- The sights from `Y` are within `L` of the interval between the departures of `a` and `b`. -/
theorem sights : (min (F.r Y a) (F.r Y b) - L ≤ F.D Y X ∧ F.D Y X ≤ max (F.r Y a) (F.r Y b) + L) ∧
    (min (F.r Y a) (F.r Y b) - L ≤ F.D Y Z ∧ F.D Y Z ≤ max (F.r Y a) (F.r Y b) + L) := by
  have r := between P.right.active P.neZ
  exact ⟨between P.left.active P.neX, by omega⟩

/-- **(A4)** The departures of `a` and `b` on the middle line are far apart. At 93, where `f = 29`, `L = 9`, `h = 46`: at least 19 in general, at least 28 if one
sight is exact, and at least 37 if both are. -/
theorem middle (g : Fit L f h) :
    2 * h + 1 - 2 * (f - 1) - 2 * L ≤ dst (F.r Y a) (F.r Y b) ∧
    (F.D Y X = F.r Y a ∨ F.D Y Z = F.r Y b → 2 * h + 1 - 2 * (f - 1) - L ≤ dst (F.r Y a) (F.r Y b)) ∧
    (F.D Y X = F.r Y a → F.D Y Z = F.r Y b → 2 * h + 1 - 2 * (f - 1) ≤ dst (F.r Y a) (F.r Y b)) := by
  have spin := P.pulse.turn.spin
  have ⟨l, r⟩ := P.latch g
  have ⟨s1, s2⟩ := P.sights
  have ac := P.across g
  have L0 := g.pos
  unfold Across at ac
  unfold dst at *
  refine ⟨by omega, ?_, ?_⟩
  · intro e; rcases e with e | e <;> omega
  · intro e e'; omega

end Points

/-- **The cases of a chain with one to three visible turns** (A2, A3). -/
inductive Few (F : Views L f I Z') (h : Int) (Q : I → Prop) (a b u z : Z') : Prop where
  | one {X x y} : Q X → F.Pulse h a b X x y → F.Equal a b u x → F.Equal a b y z →
      (L + 1 ≤ dst (F.p X u) (F.p X a) ∨ L + 1 ≤ dst (F.p X z) (F.p X b)) → Few F h Q a b u z
  | point {X Z c} : Q X → Q Z → X ≠ Z → ¬ F.Pinned X a b → ¬ F.Pinned Z a b → F.Spent h a b X c → F.Spent h b a Z c →
      F.Spent h b a X u → F.Spent h a b Z z → L + 1 ≤ dst (F.p X u) (F.p X a) → L + 1 ≤ dst (F.p Z z) (F.p Z b) → Few F h Q a b u z
  | points {X Y Z c c'} : Q X → Q Y → Q Z → X ≠ Z → F.Points h a b X Y Z c c' →
      F.Spent h b a X u → F.Spent h a b Z z → L + 1 ≤ dst (F.p X u) (F.p X a) → L + 1 ≤ dst (F.p Z z) (F.p Z b) → Few F h Q a b u z

private theorem Spent.two (x : F.Spent h a b X c) (y : F.Spent h b a Z c) : X ≠ Z := by
  rintro rfl
  exact Int.not_le_of_gt x.far y.near

/-- **(A2), (A3)** -/
theorem ChainOf.few {i : Nat} (g : Fit L f h) (q : F.ChainOf h Q a b u z i) (i1 : 1 ≤ i) (i3 : i ≤ 3) : F.Few h Q a b u z := by
  cases q with
  | done => omega
  | @step _ x₁ y₁ _ X _ qX e₁ p₁ q =>
    have startX : F.Spent h b a X u := p₁.flip.spent e₁.swap
    cases q with
    | done e₂ =>
      refine .one qX p₁ e₁ e₂ ?_
      have ord := p₁.turn.order
      have full := p₁.turn.full
      have mid := p₁.turn.middle
      have a1 := e₁ X p₁.live
      have a2 := e₂ X p₁.live
      obtain ⟨g1, g2, g3, g4, g5⟩ := g
      unfold dst at *
      omega
    | @step _ x₂ y₂ _ Y _ qY e₂ p₂ q =>
      have fenceX : L + 1 ≤ dst (F.p X u) (F.p X a) := by
        have := (p₁.flip.turn.arm g (p₂.flip.spent e₂.swap)).1
        rwa [e₁ X p₁.live]
      have c₂ : F.Spent h a b X x₂ := p₁.spent e₂
      have sY : F.Spent h b a Y x₂ := p₂.flip.spent (fun _ _ => rfl)
      cases q with
      | done e₃ =>
        have fenceY : L + 1 ≤ dst (F.p Y z) (F.p Y b) := by
          have := (p₂.turn.arm g c₂).1
          rwa [← e₃ Y p₂.live]
        exact .point qX qY (c₂.two sY) p₁.live p₂.live c₂ sY startX (p₂.spent e₃) fenceX fenceY
      | @step _ x₃ y₃ _ Z _ qZ e₃ p₃ q =>
        cases q with
        | step => omega
        | done e₄ =>
          have c₃ : F.Spent h a b Y x₃ := p₂.spent e₃
          have sZ : F.Spent h b a Z y₂ := p₃.flip.spent e₃.swap
          have fenceZ : L + 1 ≤ dst (F.p Z z) (F.p Z b) := by
            have := (p₃.turn.arm g c₃).1
            rwa [← e₄ Z p₃.live]
          have finZ : F.Spent h a b Z z := p₃.spent e₄
          by_cases chX : F.p X y₂ = F.p X x₂
          · have cX := c₂.eq chX.symm
            exact .point qX qZ (cX.two sZ) p₁.live p₃.live cX sZ startX finZ fenceX fenceZ
          by_cases chZ : F.p Z x₂ = F.p Z y₂
          · have cZ := sZ.eq chZ.symm
            exact .point qX qZ (c₂.two cZ) p₁.live p₃.live c₂ cZ startX finZ fenceX fenceZ
          have pts : F.Points h a b X Y Z x₂ y₂ := ⟨p₂, c₂, sZ, p₁.live, p₃.live, chX, chZ⟩
          refine .points qX qY qZ ?_ pts startX finZ fenceX fenceZ
          rintro rfl
          -- one line cannot be both the first and the last one: on it `c` is at `b` and `c'` at `a`
          have o1 := (pts.outer g).2.1
          have o2 := (pts.flip.outer g).2.1
          have move := p₂.turn
          have n1 := pts.neX
          have l := pts.latch g
          have sp := p₂.turn.spin
          have s := pts.sights
          have f1 := c₂.price_far.1
          have f2 := sZ.price_far.1
          have t1 := F.freeze Y X x₂ n1
          have t2 := F.freeze Y X y₂ n1
          have ac := pts.across g
          obtain ⟨g1, g2, g3, g4, g5⟩ := g
          unfold Across at ac
          unfold dst at *
          omega

theorem Sequence.few {i : Nat} (g : Fit L f h) (q : F.Sequence h a b u z i) (i1 : 1 ≤ i) (i3 : i ≤ 3) : F.Few h (fun _ => True) a b u z :=
  (q.all fun _ _ _ _ _ _ _ _ => trivial).few g i1 i3

end Views
end Reading
