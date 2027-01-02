import InfiniteBurnside.Odd.Medium.Edge93

/-! The medium input to the six-copy induction at 93.
The medium range starts at 15 and excludes runs of 25 laps. -/
set_option autoImplicit false
namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
attribute [local instance] gates93

theorem medium93 {n : Nat} (big : 93 ≤ n) : Medium93 n := by
  apply medium93_of_edge big
  intro i u fr l3 sep cov r
  letI : Ungapped u.O := fr.rules l3
  letI : Narrow u.O := l3.narrow
  intro a b c X Z w v P D U x s y m T sp x2 y4 left right ir ac
  exact Lap15.edge fr cov (by rw [u.clock]; rfl) (allScene_full r)
    (fun t => ⟨act t, act_moves r t⟩) (a:=a) (b:=b) (c:=c) T sp x2 y4 left right ir ac

end Paths.TowerD
