import InfiniteBurnside.Odd.Frame.Outside

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}
    {ℓ Y : Line O} {a b x : Point C} {X : Observer C} {w : Int → A} {l r o t : Int} {v : Nat}
variable {s e q : Int} {U J P D H F Y : List A} {A₀ B₀ Z : G}

variable {V V₀ V₁ L N : List A}

theorem from_late (l : Late R w v) :
    ∃ s e U J, Slot R w v s e U J := by
  obtain ⟨U,i,cur,room,pow⟩ := l.mark
  let e : Int := i+↑(O.d*U.length)
  refine ⟨i,e,U,seg w e (v-O.d*U.length), l,cur,?_,rfl,by omega,by unfold e; omega,?_,?_⟩
  · simpa using pow 0
  · rw [length_seg]; omega
  · rw [length_seg]

end Paths.Scene.Measure
