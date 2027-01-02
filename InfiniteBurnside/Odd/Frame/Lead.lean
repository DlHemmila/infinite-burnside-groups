import InfiniteBurnside.Odd.Frame.Rendezvous

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

variable {A₀ B₀ Z : G} {H P V D Y₀ : List A} {q : Int}

/-- If the prefix out to D follows a current line starting before P,
then D itself occurs on this line. -/
theorem fragment (cur : R.Cur ℓ.V) (le : H.length ≤ P.length)
    (e : P ++ D ++ Y₀ = H ++ sg ℓ.lab l r ++ V)
    (reach : P.length + D.length ≤ H.length + (sg ℓ.lab l r).length)
    (range : l ≤ r) : OnLine R D := by
  let i := l+P.length-H.length
  have size := length_sg ℓ.lab range
  have lo : l ≤ i := by unfold i;omega
  have hi : i + D.length ≤ r := by unfold i;omega
  rw [sg_split _ lo (show i ≤ r by omega),
    sg_split _ (show i ≤ i+D.length by omega) hi,sg_eq_seg] at e
  have eq : P ++ (D ++ Y₀) = (H ++ sg ℓ.lab l i) ++
      (seg ℓ.lab i D.length ++ (sg ℓ.lab (i+D.length) r ++ V)) := by
    simpa only [List.append_assoc] using e
  have sub := (List.append_inj eq (by
    have := length_sg ℓ.lab lo
    rw [List.length_append];unfold i at *;omega)).2
  exact ⟨ℓ,i,cur,(List.append_inj sub (length_seg _ _ _).symm).1.symm⟩

theorem front_tail (st : Str O A₀ B₀ ℓ q O.d H)
    (read : O.pref (A₀⁻¹*B₀) = H ++ V) : TailAt ℓ B₀ V := by
  obtain ⟨T,e⟩ := st.word
  have eq := List.append_cancel_left (read.symm.trans e)
  have good := O.pref_pref (A₀⁻¹*B₀)
  rw [e,←List.append_assoc] at good
  obtain ⟨k,h⟩ := Line.far_of_mark good st.phase (Line.end_of st.phase e st.src)
  refine ⟨k,fun i hi => ?_⟩
  obtain ⟨lo,far⟩ := h i hi
  have le : q ≤ q+(O.d:Int)*ℓ.p := by
    have := Int.mul_nonneg (show (0:Int) ≤ O.d by omega) (show (0:Int) ≤ ℓ.p by omega)
    omega
  refine ⟨ℓ.W ++ sg ℓ.lab (ℓ.pos i) q,?_⟩
  rw [far,eq,sg_split _ lo le,ℓ.sg_mark st.phase]
  simp only [List.append_assoc]

/-- If the displayed route and the test route agree through a forbidden
piece, a forward observer that starts earlier can splice into the test. -/
theorem forward (cur : R.Cur ℓ.V)
    (st : Str O A₀ B₀ ℓ q O.d H) (read : O.pref (A₀⁻¹*B₀) = P ++ D ++ V)
    (le : H.length ≤ P.length) (ban : ¬OnLine R D)
    (seen : O.pref (A₀⁻¹*Z) = P ++ D ++ Y₀) : TailAt ℓ Z (D ++ Y₀) := by
  obtain ⟨T,e⟩ := st.word
  rw [←List.append_assoc] at e
  have lt : (H ++ wpow ℓ.V O.d).length < (P++D).length := by
    apply Nat.lt_of_not_ge
    intro bad
    have hi : q ≤ q+(O.d:Int)*ℓ.p := by
      have := Int.mul_nonneg (show (0:Int) ≤ O.d by omega) (show (0:Int) ≤ ℓ.p by omega)
      omega
    rw [← ℓ.sg_mark st.phase] at e bad
    rw [List.length_append,List.length_append] at bad
    exact ban (fragment cur le (read.symm.trans e) bad hi)
  obtain ⟨F,m,_⟩ := prefix_cut (e.symm.trans read) (Nat.le_of_lt lt)
  have e' : O.pref (A₀⁻¹*Z) = H ++ (wpow ℓ.V O.d ++ (F ++ Y₀)) := by
    simp only [seen,m,List.append_assoc]
  have alt : Str O A₀ Z ℓ q O.d H := ⟨st.phase,⟨_,e'⟩,st.src⟩
  obtain ⟨B,p,u⟩ := prefix_cut (e'.symm.trans (show O.pref (A₀⁻¹*Z) =
    P ++ (D ++ Y₀) by rw [seen,List.append_assoc])) le
  exact (front_tail alt e').thin ⟨B,u.symm⟩

end Paths.Scene.Measure
