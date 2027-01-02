import InfiniteBurnside.Odd.Frame.GateBound
import InfiniteBurnside.Odd.Frame.Burnside.Free.Grading

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
namespace Paths.Free
open Scene.Measure

/-- The strengthened rule of `d` laps holds at the root of the induction. -/
theorem first_framed [T₀ : Turns] : Framed first := by
  intro U hU x y P T e
  change (x*y).val = P ++ wpow U (T₀.f+3) ++ T at e
  change Flank U P T x.val y.val
  have ne := first.lap_ne _ hU
  obtain ⟨L,F,X,Y,h,i,j⟩ := triangle x.val y.val x.property y.property
  rw [S.ev_append,pref_ev,pref_ev,e] at h
  by_cases c : P.length + U.length < L.length
  · left
    cases U with
    | nil => contradiction
    | cons a u =>
      have g : (P ++ (a :: u)) ++ [a] ++ (u ++ wpow (a :: u) (T₀.f+1) ++ T) = L ++ F := by
        simpa only [wpow_succ, List.append_assoc, List.cons_append, List.nil_append] using h
      obtain ⟨M, d, _⟩ := prefix_cut g (by simp; simp at c; omega)
      exact ⟨a, u, M ++ X, rfl, by rw [i, d]; simp⟩
  right
  obtain ⟨b,v,rfl⟩ := split_last ne
  have g : L ++ F = P ++ wpow (v ++ [b]) (T₀.f+1) ++ v ++ (b :: ((v ++ [b]) ++ T)) := by
    rw [←h,wpow_succ' _ (T₀.f+2),wpow_succ' _ (T₀.f+1)]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have l := congrArg List.length g
  simp only [List.length_append,length_wpow,List.length_cons,List.length_nil] at l c
  have sz : (T₀.f+3) * (v.length + (0 + 1)) = T₀.f * (v.length + (0 + 1)) + 3 * (v.length + (0 + 1)) := by rw [← Nat.add_mul]
  have s1 : (T₀.f+1) * (v.length + (0 + 1)) = T₀.f * (v.length + (0 + 1)) + 1 * (v.length + (0 + 1)) := by rw [← Nat.add_mul]
  obtain ⟨M,d,_⟩ := suffix_cut g (by simp; omega)
  exact ⟨v,b,Y ++ M,rfl,by simp only [j,d,List.append_assoc]⟩

end Paths.Free
