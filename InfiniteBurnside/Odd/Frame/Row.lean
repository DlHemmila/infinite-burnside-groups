import InfiniteBurnside.Odd.Frame.Barrier
import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Branch

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}

variable {a b u z : G} {P Q D E U : List A}
    {v k m i j s r : Nat} {w : Int → A}

/-- Redirection through an earlier mark preserves the address of every
later display. -/
theorem Str.afterMark (p : Str O a b ℓ e O.d P) (t : Str O a b n q k Q)
    (le : P.length + O.d*ℓ.p ≤ Q.length) : Line.Shows ℓ.back n q k b := by
  obtain ⟨V,f⟩ := p.word
  obtain ⟨T,g⟩ := t.word
  have addr := Line.end_of p.phase f p.src
  have pref := O.pref_pref (a⁻¹*b)
  rw [f,← List.append_assoc] at pref
  obtain ⟨i,h⟩ := Line.far_of_mark pref p.phase addr
  obtain ⟨M,_,tail⟩ := prefix_cut (show (P ++ wpow ℓ.V O.d) ++ V = Q ++ (wpow n.V k ++ T) by
    rw [List.append_assoc,← f,g]) (by rw [List.length_append,length_wpow,ℓ.length_V];exact le)
  refine ⟨t.phase,i,fun j hj => ?_⟩
  obtain ⟨_,word⟩ := h j hj
  refine ⟨ℓ.W ++ sg ℓ.lab (ℓ.pos j) (e+O.d*ℓ.p) ++ M,T,?_,Line.end_of t.phase g t.src⟩
  change ℓ.far j b = _
  rw [word,tail];simp only [List.append_assoc]

namespace Scene

/-- Put an actual directed line on a specified run inside the later word. -/
theorem nameBlock (full : C.Full) {k : Nat} (hk : O.d ≤ k) (cur : R.Cur U)
    (pow : seg w i (k*U.length) = wpow U k)
    (fit : i+k*U.length+j = m*v)
    (side : O.pref (a⁻¹*b) = D ++ (seg w 0 (m*v) ++ S.winv E)) :
    ∃ (Z : α) (n : Line O) (q : Int) (Q T : List A), C.line Z ∧ C.Way Z n ∧ n.V = U ∧
      Q.length = D.length+i ∧ T.length = E.length+j ∧
      n.Phase q ∧ O.pref (a⁻¹*b) = Q ++ (wpow n.V k ++ T) ∧ n.vtx q = a*S.ev Q := by
  let Q := D ++ seg w 0 i
  let T := seg w ((i:Int) + (k*U.length:Nat)) j ++ S.winv E
  have word : O.pref (a⁻¹*b) = Q ++ (wpow U k ++ T) := by
    rw [side,←fit,seg_add,seg_add,Int.zero_add,pow,Int.natCast_add,Int.zero_add]
    unfold Q T;simp only [List.append_assoc]
  have pref := O.pref_pref (a⁻¹*b)
  rw [word,show k=O.d+(k-O.d) by omega,wpow_add] at pref
  have hp : O.Pref (Q ++ wpow U O.d ++ (wpow U (k-O.d) ++ T)) := by
    simpa only [List.append_assoc] using pref
  obtain ⟨Z,n,q,l,way,ph,eq,src⟩ := full U Q _ cur hp (a*S.ev Q)
  refine ⟨Z,n,q,Q,T,l,way,eq,?_,?_,ph,by rw [eq];exact word,src⟩
  · unfold Q;rw [List.length_append,length_seg]
  · unfold T;rw [List.length_append,length_seg,S.length_winv];omega
end Scene
end Paths
