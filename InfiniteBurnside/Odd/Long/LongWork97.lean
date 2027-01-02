import InfiniteBurnside.Odd.Long.LongC2

/-! The long case of the six-copy rule, as a term of the interface in `Step/Pieces`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
namespace Paths.Scene.Measure
open Pin
open Tight (dst)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b u z c c' : Point C} {X Y Z : Observer C}
    {K : Policy C} {h : Int} {L : Line O} {k v m i j : Nat} {P D U : List A} {w : Int → A} {s : Int}
    {f g t : Mounted C (C.pt a.1) (C.pt b.1)}

variable [Ungapped O] [Narrow O]

theorem Fails.long_test (M : Fails R C a b u z P w v D) (full : C.Full) (orient : Oriented C)
    (H : Range97 K h) (long : ¬ Short R w 25) (E : Test97 K h a b u z c c' X Z) :
    False := by
  by_cases short : Short R w 30
  · obtain ⟨U,t,cur,pow⟩ := witness97 long
    obtain ⟨k,_,s,_,T,_,_⟩ := exists_long M.late cur (by decide : 25 ≤ 25) pow
    obtain ⟨l,r,J,e,_⟩ := Joint97.make T H.six full M
    exact J.small H full orient E (by rw [e];exact short)
  · obtain ⟨U,k,s,T,big,peak⟩ := choose97 M.late short
    obtain ⟨l,r,J,e,f⟩ := Joint97.make T H.six full M
    exact J.large H E big (by rw [e,f];exact peak)

theorem Fails.long_few {Q : Observer C → Prop} (M : Fails R C a b u z P w v D)
    (full : C.Full) (orient : Oriented C) (H : Range97 K h)
    (long : ¬ Short R w 25) (row : (views111 K).Few h Q a b u z) : False := by
  cases row with
  | @one X x y _ pulse left right arm =>
    obtain ⟨U,t,cur,pow⟩ := witness97 long
    obtain ⟨k,_,s,_,T,_,_⟩ := exists_long M.late cur (by decide : 25 ≤ 25) pow
    obtain ⟨l,r,J,_,_⟩ := Joint97.make T H.six full M
    rcases arm with fence|fence
    · exact J.single H (X:=X) ⟨fence,pulse.spent right⟩
    · exact J.flip.single H (X:=X) ⟨fence,pulse.flip.spent left.swap⟩
  | @point X Z c _ _ _ _ _ x z' _ _ fx fz =>
    exact M.long_test full orient H long
      (show Test97 K h a b u z c c X Z from ⟨⟨fx,x⟩,⟨fz,z'⟩,.inl rfl⟩)
  | @points X Y Z c c' _ _ _ _ mid _ _ fx fz =>
    exact M.long_test full orient H long
      (show Test97 K h a b u z c c' X Z from ⟨⟨fx,mid.left⟩,⟨fz,mid.right⟩,.inr ⟨Y,mid⟩⟩)

namespace RealN
/-- The case with six copies. The cap uses separation at the old stage. -/
theorem long_work93 (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int)
    (sep : NoReturn.Separated O) (fr : Framed O) (l3 : Lost3 O) (d6 : O.d = 6)
    (top : (Policy.safePolicy (allScene r₀) d).top = 25) (big : 93 ≤ n) :
    LongWork r₀ d n := by
  let K := Policy.safePolicy (allScene r₀) d
  have H : Range97 K (n / 2) := ⟨fr,l3,d6,top,by omega,sep,fun x => ⟨_, act_moves r₀ x⟩,allScene_full r₀,all_oriented r₀⟩
  intro a b u z w v P D M long i one three q
  rw [top] at long
  exact M.long_few (allScene_full r₀) (all_oriented r₀) H long (q.few H.fit one three)

end RealN
end Paths.Scene.Measure
