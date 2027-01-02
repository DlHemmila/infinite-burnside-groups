import InfiniteBurnside.Odd.ThreeLaps.D97Middle
import InfiniteBurnside.Odd.Assembly.Parts93
import InfiniteBurnside.Odd.ThreeLaps.TwoPoints

/-!
# Closing the three-lap rule

Keep the full two outer turns given by `ChainOf.ends`. The positions of the
three missed translates and the readings of their ends play separate roles.
Reverse the entire row and its two turns together, before identifying any
lines. This keeps both distances and both turn lengths in the right order.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Paths.Scene.Measure
variable [ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b u z : Point C}
    {h s : Int} {v k m i j : Nat} {w : Int → A} {P D U : List A}
    {f g t : Mounted C (C.pt a.1) (C.pt b.1)}
    [Ungapped O] [Narrow O] {d : 6 ≤ O.d}

namespace DRow97
local notation "K" => Policy.safePolicy C d

/-- On an oriented strip the price constraints recover exactly the
observers required by the one-point and two-point contradictions. -/
theorem closeFaced93 (B : DRow97 a b u z P w v D U k s m i j f g t)
    (cover : NoReturn.Covered O) (H : Range97 K h) (full : C.Full) (mv : ∀ r, ∃ F, Moves C r F)
    (orient : Oriented C) (face : Faced f) {Q : Observer C → Prop}
    (interior : ∀ X, Q X → ¬ LeftLine (K).low a b P X ∧ ¬ RightLine (K).low a b D X)
    (ends : (views111 K).Ends h Q a b u z) : False := by
  have strip : Strip97 K h a b u z P w v D U k s m i j f g t :=
    ⟨H,full,mv,orient,B.run,B.base,B.count,B.li,B.lj,B.pf,B.pg,B.pt,face,B.ml,B.mr⟩
  cases ends with
  | @one X x y _ pulse left right arm =>
    obtain ⟨_, missed⟩ := B.run.flanks H.six full B.count (by decide) B.li B.lj B.base B.ml B.mr
    exact missed.single (X := X) H (by decide)
      (arm.imp (fun e => ⟨e, pulse.spent right⟩) (fun e => ⟨e, pulse.flip.spent left.swap⟩))
  | @point X Z c qx qz _ _ _ fin st su sz fx fz o₁ o₃ spin₁ spin₃ =>
    obtain ⟨big,rfl,rfl⟩ := B.one H (X := X) (Z := Z) (c := c)
      ⟨fx,fin⟩ (interior _ qx).1 ⟨fz,st⟩ (interior _ qz).2
    exact strip.one_point cover big fin st su sz o₁ o₃ spin₁ spin₃
  | @points X Y Z c c' qx _ qz _ mid su sz fx fz o₁ o₃ spin₁ spin₃ =>
    obtain ⟨rfl,rfl,rfl⟩ := B.two H mid full ⟨fx,mid.left⟩ ⟨fz,mid.right⟩
      (interior _ qx).1 (interior _ qz).2 su sz
    exact strip.two_points mid su sz o₁ o₃ spin₁ spin₃

theorem closeEnds93 (B : DRow97 a b u z P w v D U k s m i j f g t)
    (cover : NoReturn.Covered O) (H : Range97 K h) (full : C.Full) (mv : ∀ r, ∃ F, Moves C r F)
    (orient : Oriented C)
    (ends : (views111 K).Ends h (fun X => ¬ LeftLine (K).low a b P X ∧
      ¬ RightLine (K).low a b D X) a b u z) : False := by
  rcases t.way with e | e
  · have face : Faced t.flip := by
      change t.B.L.rev.rev = C.ln t.X.1
      rw [Line.rev_rev, e]
    refine B.flip.closeFaced93 cover H full mv orient face ?_ ends.flip
    intro X q
    refine ⟨q.2, ?_⟩
    unfold RightLine
    rw [S.winv_winv]
    exact q.1
  · have face : Faced t := by unfold Faced; rw [e, Line.rev_rev]
    exact B.closeFaced93 cover H full mv orient
      (turned_same orient face (B.pt.name.trans B.pf.name.symm)) (fun _ q => q) ends
end DRow97

namespace RealN
theorem closeInside93 (r : Raw R) (n : Int)
    (cover : NoReturn.Covered O) (H : Range97 (Policy.safePolicy (allScene r) d) (n / 2)) : InsideLoss r d n := by
  intro a b u z w v m i j P D late long hm base ku kz ml mr len small large chain
  rw [H.top] at long
  obtain ⟨_,_,_,_,_,_,B⟩ :=
    DRow97.make H.six (allScene_full r) late long hm base ku kz ml mr
  exact B.closeEnds93 cover H (allScene_full r) (fun x => ⟨_, act_moves r x⟩)
    (all_oriented r) (chain.ends H.fit small large)
end RealN
end Paths.Scene.Measure

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
attribute [local instance] gates93

theorem inside93 {n : Nat} (big : 93 ≤ n) : Inside93 n := by
  intro i u fr l3 sep cover r
  letI : Ungapped u.O := fr.rules l3
  letI : Narrow u.O := l3.narrow
  have six : u.O.d = 6 := by rw [u.clock]; rfl
  intro a b x z w v m j l P D late long hm base ku kz ml mr
  exact closeInside93 r n (d := clocked six_laps u)
    cover ⟨fr,l3,six,(by rw [Policy.safe_top, six]; rfl),by omega,sep,fun x => ⟨_, act_moves r x⟩,allScene_full r,all_oriented r⟩
    late long hm base ku kz ml mr

end Paths.TowerD
