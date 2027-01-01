import Burnside381.Odd.Frame.PlaceLap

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

theorem Both7.clip (h : Both7 O.pref O.d V)
    (block : O.Pref (P ++ wpow V (2*O.e+O.d) ++ D)) (lf : O.Pref L) (rt : O.Pref N)
    (eq : S.ev (P ++ wpow V (2*O.e+O.d) ++ D) = S.ev L * S.ev N) :
    (P ++ wpow V O.d <+: L) ∨ (wpow V O.d ++ D <:+ N) := by
  have mid := h (S.ev L) (S.ev N) (P ++ wpow V O.e) (wpow V O.e ++ D)
    (by rw [←eq,block,show 2*O.e+O.d = O.e+O.d+O.e by omega]; exact periodic_slide _ _ _ O.e O.d O.e)
  rw [lf,rt] at mid
  rcases mid with ⟨x,W,T,_,eqL⟩ | ⟨W,y,T,_,eqR⟩
  · exact .inl ⟨x::T, by rw [eqL,show O.d = O.e+1 from rfl,wpow_succ']; simp only [List.append_assoc]⟩
  · exact .inr ⟨T ++ [y], by rw [eqR,show O.d = O.e+1 from rfl,wpow_succ]; simp only [
      List.append_assoc,List.cons_append,List.nil_append]⟩

theorem Framed.clip (h : Framed O) : Clip R :=
  fun V c _ _ _ _ b l r eq => (h V (R.cur_lap V c)).clip b l r eq

end Paths.Scene.Measure
