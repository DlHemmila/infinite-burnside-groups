import InfiniteBurnside.Odd.Frame.PlaceLap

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

theorem Both7.deep (h : Both7 O.pref O.d V) : Deep O.pref O.d V := by
  intro g k P D eq
  rcases h g k P D eq with front | ⟨W,y,T,last,back⟩
  · exact .inl front
  · exact .inr ⟨W,y,T ++ y :: W,last,by simp [back,last]⟩

theorem periodic_slide (P D V : List A) (l k r : Nat) :
    P ++ wpow V (l+k+r) ++ D =
      P ++ wpow V l ++ wpow V k ++ (wpow V r ++ D) := by
  rw [wpow_add, wpow_add]
  simp only [List.append_assoc]

end Paths.Scene.Measure
