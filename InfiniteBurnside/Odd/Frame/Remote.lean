import InfiniteBurnside.Odd.Frame.Crossing
import InfiniteBurnside.Odd.Frame.EdgeBarrier

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false

namespace Paths.Scene.Measure
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {a b u z x y : G} {L : Line O} {D W H : List A}

def OnLine (R : Ranks O) (W : List A) : Prop :=
  ∃ (L : Line O) (t : Int), R.Cur L.V ∧ seg L.lab t W.length = W

theorem OnLine.straight {w : Int → A} {i j : Int} (p : OnLine R W)
    (size : j = i + W.length) (word : seg w i W.length = W) : Pin.Straight R w i j := by
  obtain ⟨L,t,cur,s⟩ := p
  refine ⟨L,t-i,cur,fun k l r => ?_⟩
  have h := seg_get (s.trans word.symm) (x:=k-i) (by omega) (by omega)
  rwa [show t+(k-i) = t-i+k by omega,show i+(k-i)=k by omega] at h

end Paths.Scene.Measure
