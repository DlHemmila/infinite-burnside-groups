import InfiniteBurnside.Odd.Frame.TurnOrder
import InfiniteBurnside.Odd.Frame.Crossing
import InfiniteBurnside.Odd.Frame.CrossMarks
import InfiniteBurnside.Odd.Frame.RidgeLast
import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Pass

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}
namespace Scene.Measure
variable {u v t : G} {i j h : Nat} {r : Int}

variable {r₀ : Raw R} {M : Obj R}

theorem moved_way (t : G) (lx : IsLine M) (w : (allScene r₀).Way M ℓ) :
    ∃ m r, (allScene r₀).Way (act t M) m ∧ Line.Trans t ℓ m r := by
  obtain ⟨j,e⟩ := (act_moves r₀ t).ln M lx
  rcases w with rfl|rfl
  · exact ⟨_,_,.inl rfl,e⟩
  exact ⟨_,_,.inr rfl,e.rev⟩

theorem OneOn.move (t : G) (l : IsLine M) (e : OneOn (allScene r₀) M a b) :
    OneOn (allScene r₀) (act t M) (t*a) (t*b) := by
  obtain ⟨ℓ,p,i,j,w,h⟩ := e
  obtain ⟨m,r,g,f⟩ := moved_way t l w
  exact ⟨_,_,i,j,g,h.translated f⟩

end Scene.Measure
end Paths

set_option autoImplicit false
set_option maxHeartbeats 1100000
