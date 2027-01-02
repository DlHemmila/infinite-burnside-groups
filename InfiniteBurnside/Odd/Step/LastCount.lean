import InfiniteBurnside.Odd.Step.Reduce

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Long runs, E4 and E3: the last counts

Only arithmetic for the reading rules. `m` is the bound of (E4b), 14 at 93, where also `L = 9`, `f = 29`, `h ≥ 46`. The facts about the paths are hypotheses here.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h m k : Int} {I Z' : Type} {F : Views L f I Z'} {X Y Z : I} {a b c c' : Z'}

/-- The facts about the middle line in the case T: orientation, (E4a) and (E4b). -/
structure Last (F : Views L f I Z') (h m : Int) (a b : Z') (X Y Z : I) (c c' : Z') : Prop where
  points : F.Points h a b X Y Z c c'
  raw : F.r Y b < F.r Y a
  price : F.p Y b < F.p Y a
  /-- `d(Z) = d(b)` -/
  sightZ : F.D Y Z = F.r Y b
  /-- `P_Y(X) = p_Y(a)` -/
  priceX : F.P Y X = F.p Y a
  /-- (E4b) -/
  arm : F.D Y Z - F.r Y c' ≤ m

namespace Last
variable (T : F.Last h m a b X Y Z c c')
include T

theorem spin (g : Fit L f h) : F.r Y c = F.r Y c' + (2 * h + 1) := by
  have ac := T.points.across g
  have ord := T.points.pulse.turn.order
  have s := T.points.pulse.turn.spin
  have s1 := T.points.pulse.turn.longStart
  have s2 := T.points.pulse.turn.longFinish
  have p1 := T.raw
  have p2 := T.price
  have c0 := F.cost Y a
  have c1 := F.cost Y b
  have c2 := F.cost Y c
  have c3 := F.cost Y c'
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  unfold Across at ac
  unfold dst at *
  omega

/-- The basic count of step 2 and of step 5. -/
theorem count (g : Fit L f h) : 2 * h + 1 ≤ (f - 1) + (F.p Y a - F.r Y b) + m := by
  have s := T.spin g
  have l := (T.points.latch g).1
  have q := F.line Y X T.points.neX
  have e := T.sightZ
  have e' := T.priceX
  have r := T.arm
  unfold dst at l
  omega

/-- **Step 2.** If the run of `Y` on the base has `k` laps, then `k` is large: at least 38 at 93. -/
theorem long (g : Fit L f h) (run : F.r Y a - F.r Y b ≤ k + 4) : 2 * h + 1 - (f - 1) - L - 4 - m ≤ k := by
  have := T.count g
  have := F.cost Y a
  omega

/-- **(E4d)** `c` lies far beyond the sight of `X` on `Y`: at least 24 departures at 93. -/
theorem beyond_sight (g : Fit L f h) : h + 1 - L - m ≤ F.r Y c - F.D Y X := by
  have s := T.spin g
  have q := F.line Y X T.points.neX
  have e := T.sightZ
  have e' := T.priceX
  have r := T.arm
  have mid := T.points.pulse.turn.middle
  have cb := F.cost Y b
  unfold dst at mid
  omega

/-- **Step 5.** If `b` is read raw on `Y`, the case T is impossible. At 93 this needs `h ≥ 42`. -/
theorem no_raw (g : Fit L f h) (big : f + m ≤ h + 1) (rb : F.p Y b = F.r Y b) : False := by
  have := T.count g
  have mid := T.points.pulse.turn.middle
  unfold dst at mid
  omega

end Last

end Views
end Reading
