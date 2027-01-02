import InfiniteBurnside.Odd.Frame.GateBound
import InfiniteBurnside.Odd.Frame.Seams

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths.Scene.Measure
theorem Both7.deepPath {G : Type} [Grp G] {A : Type} {pref : G → List A} {V : List A}
    {k : Nat} (h : Both7 pref k V) : Deep pref k V := by
  intro g l P D eq
  rcases h g l P D eq with front | ⟨W,y,T,last,back⟩
  · exact .inl front
  · exact .inr ⟨W,y,T ++ y :: W,last,by simp [back,last]⟩
end Paths.Scene.Measure

set_option autoImplicit false
set_option maxHeartbeats 1200000
