import InfiniteBurnside.Odd.Short.AlignmentD

/-! Translated six-lap cap of (5.2). This part is pure word geometry.
Factor the proposed six laps out of M J M and substitute that
factorization into the next copy of M J M. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin SixWindow
attribute [local instance] LapD.leastModel
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b c : G} {w : Int → A} {s e r o t : Int} {v : Nat}
    {U J P D : List A} {z u : C.Dest X}
namespace ShortD
variable {B X₀ Q F H : List A} {q E : Int}
local notation "M" => wpow U O.d

variable {V W : List A} {y : G}

/-- Both extremal laps of V stick out past U's marks. -/
theorem protrude (cur : R.Cur V) (cu : R.Cur U) (lt : U.length < V.length)
    (eq : M ++ J ++ M = H ++ wpow V O.d ++ F) :
    M <+: H ++ V ∧ M <:+ V ++ F := by
  constructor
  · have lm : M <+: M++J++M := ⟨J++M,List.append_assoc _ _ _ |>.symm⟩
    have lv : H++V <+: M++J++M :=
      ⟨wpow V O.e ++ F,by rw [eq,show wpow V O.d = V ++ wpow V O.e from rfl];simp only [List.append_assoc]⟩
    rcases List.prefix_or_prefix_of_prefix lm lv with done | ⟨A₀,g⟩
    · exact done
    · exact False.elim (no_fit cur cu lt _ g.symm)
  · have lm : M <:+ M++J++M := ⟨_,rfl⟩
    have lv : V++F <:+ M++J++M :=
      ⟨H++wpow V O.e,by rw [eq,show wpow V O.d = wpow V O.e ++ V from wpow_succ' V O.e];simp only [List.append_assoc]⟩
    rcases List.suffix_or_suffix_of_suffix lm lv with done | ⟨A₀,g⟩
    · exact done
    · exact False.elim (no_fit (P:=A₀) (D:=F) cur cu lt _ (by rw [List.append_assoc];exact g.symm))

/-- The X,Z and pivot cases use the very same cap. -/
theorem shift_six (fr : Framed O) (cur : R.Cur V) (cu : R.Cur U)
    (lt : U.length < V.length)
    (base : O.pref (a⁻¹*b) = H ++ (M++J++M) ++ J ++ M ++ D)
    (left : ¬ H ++ (M++J++M) <+: O.pref (a⁻¹*c))
    (right : ¬ M ++ D <:+ O.pref (c⁻¹*b))
    (seen : H ++ (M++J++M) <+: O.pref (a⁻¹*y))
    (placed : H.length ≤ Q.length)
    (onC : Q ++ wpow V O.d <+: O.pref (a⁻¹*c)) :
    ¬ Q ++ wpow V O.d <+: O.pref (a⁻¹*y) := by
  intro onY
  rcases List.prefix_or_prefix_of_prefix seen onY with ge | le
  · exact left (ge.trans onC)
  obtain ⟨F,h⟩ := le
  rw [List.append_assoc] at h
  obtain ⟨B,_,rest⟩ := prefix_cut h.symm placed
  rw [←List.append_assoc] at rest
  obtain ⟨⟨W,hL⟩,⟨W',hR⟩⟩ := protrude cur cu lt rest
  have trans : O.pref (a⁻¹*c * (c⁻¹*b)) =
      (H++M++J++B) ++ wpow V O.d ++ (F++D) := by
    rw [show a⁻¹*c*(c⁻¹*b) = a⁻¹*b by group,base]
    rw [show H ++ (M++J++M) ++ J ++ M ++ D = (H++M++J) ++ (M++J++M) ++ D by simp only [List.append_assoc],rest]
    simp only [List.append_assoc]
  rcases fr _ (R.cur_lap _ cur) _ _ _ _ trans with ⟨x,Q,L,_,g⟩|⟨Q,x,L,_,g⟩
  · apply left
    refine ⟨W++x::L,?_⟩
    rw [g,←List.append_assoc H, List.append_assoc (H++M++J) B V,←hL]
    simp only [List.append_assoc]
  · apply right
    refine ⟨L++[x]++W',?_⟩
    rw [g,←List.append_assoc V,←hR]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- A carrier meeting the two blocks and observed on a → c gives
the crossed contact with the opposite back end. -/
theorem shell {L N : Line O} {q : Int} (d : O.d = 6) (fr : Framed O)
    (cur : R.Cur L.V) (cu : R.Cur U) (lt : U.length < L.V.length)
    (base : O.pref (a⁻¹*b) = H ++ (M++J++M) ++ J ++ M ++ D)
    (left : ¬ H ++ (M++J++M) <+: O.pref (a⁻¹*c))
    (right : ¬ M ++ D <:+ O.pref (c⁻¹*b))
    (seen : ∃ i₀, ∀ i : Nat, i₀ ≤ i → H ++ (M++J++M) <+: O.pref (a⁻¹*N.back i))
    (placed : H.length ≤ Q.length) (ph : L.Phase q)
    (word : O.pref (a⁻¹*c) = Q ++ wpow L.V 15 ++ B)
    (addr : L.vtx (q + 15*L.p) * S.ev B = c) :
    Crossing L N a c := by
  have onC : Q++wpow L.V O.d <+: O.pref (a⁻¹*c) := by
    rw [d]
    exact Head.less (j:=15) ⟨B,word.symm⟩ (by decide)
  obtain ⟨i₀,hit⟩ := seen
  refine ⟨q,15,Q,B,by decide,ph,word,addr,i₀,fun i ge => ?_⟩
  have off := shift_six fr cur cu lt base left right (hit i ge) placed onC
  rw [d] at off
  exact off

end ShortD
end Paths.Scene.Measure
