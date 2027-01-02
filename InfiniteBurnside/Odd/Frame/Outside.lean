import InfiniteBurnside.Odd.Frame.FacingTrace
import InfiniteBurnside.Odd.Frame.ReverseSlot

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

theorem Short.outside {g : Nat} (short : Short R w g)
    (cur : R.Cur ℓ.V) (base : O.pref (A₀⁻¹*B₀) = P ++ sg w s r ++ D)
    (span : s ≤ r) (st : Str O A₀ B₀ ℓ q g H)
    (word : O.pref (A₀⁻¹*B₀) = H ++ (wpow ℓ.V g ++ F)) :
    H.length ≤ P.length ∨ F.length ≤ D.length := by
  by_cases l : H.length ≤ P.length
  · exact .inl l
  right
  apply Nat.le_of_not_gt
  intro gt
  have size := congrArg List.length (word.symm.trans base)
  rw [List.length_append,List.length_append,length_wpow,ℓ.length_V,
    List.length_append,List.length_append] at size
  have len := length_sg w span
  have read : sg ℓ.lab q (q+↑(g*ℓ.p:Nat)) = wpow ℓ.V g :=
    ℓ.sg_phase st.phase _ (by omega)
  rw [← read,← List.append_assoc] at word
  let t := s+H.length-P.length
  have eq : seg ℓ.lab q (g*ℓ.p) = seg w t (g*ℓ.p) :=
    mid (word.symm.trans base) (Int.le_refl _) (Int.le_refl _) (by unfold t;omega)
      (by unfold t;omega) (by unfold t;omega)
  apply short _ cur t
  rw [ℓ.length_V,←eq,←sg_eq_seg,read]

theorem flip_run {k : Nat} (st : Str O A₀ B₀ ℓ q k H)
    (word : O.pref (A₀⁻¹*B₀) = H ++ (wpow ℓ.V k ++ F)) :
    Str O B₀ A₀ ℓ.rev (-(q+k*ℓ.p)) k (S.winv F) := by
  refine ⟨ℓ.rev_phase (st.phase.add k),⟨S.winv H,?_⟩,?_⟩
  · rw [reflect O A₀ B₀,word]
    simp only [S.winv_append,S.winv_wpow,ℓ.rev_V,List.append_assoc]
  · rw [Line.rev_vtx,Int.neg_neg,S.ev_winv]
    have eq := Line.end_of st.phase word st.src
    rw [←eq];group

end Paths.Scene.Measure
