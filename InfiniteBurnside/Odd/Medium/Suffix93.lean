import InfiniteBurnside.Odd.Medium.Transport93
import InfiniteBurnside.Odd.Medium.SingleArm93

/-! Why the back end E cannot show a sixth common lap of C. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e t : G} {U L M N P D I K Q H : List A} {R : Ranks O}
  {n : Line O} {w : Int → A} {q s : Int}

/-- A six-lap suffix followed by at least one more period inside a
current ray forces a seventh lap. Use the actual start of the mark,
not an assumed phase on the ray. -/
theorem seventh (d : O.d = 6) (cu : R.Cur U) (cn : R.Cur n.V)
    (pw : seg w s (6*U.length) = wpow U 6) {l h : Int}
    (room : l + 6*U.length + N.length ≤ h + D.length)
    (le : D.length + n.p ≤ N.length)
    (eq : K ++ (wpow U 6 ++ N) = n.W ++ sg n.lab l h ++ D) :
    U <+: N := by
  let i := h + D.length - N.length - 6 * U.length
  have pl : l ≤ i := by unfold i;omega
  have ph : i + 6*U.length + n.p ≤ h := by unfold i;omega
  have len := congrArg List.length eq
  have lens := length_sg n.lab (show l ≤ h by omega)
  simp only [List.length_append,length_wpow] at len
  have eq' : K ++ sg w s (s + ((6 * U.length : Nat):Int)) ++ N = n.W ++ sg n.lab l h ++ D := by
    rw [sg_eq_seg, pw,List.append_assoc,eq]
  have r := mid (u₁:=s) (u₂:=i) (k:=6*U.length) eq' (by omega) (by omega) pl (by omega) (by unfold i;omega)
  have same := same_len d (δ:=i-s) cu cn pw (by
    intro j g f
    have p := seg_get r (x:=j-s) (by omega) (by omega)
    rwa [show s+(j-s)=j by omega,show i+(j-s)=j+(i-s) by omega] at p)
  have base : seg n.lab i U.length = U := by
    rw [pw] at r
    exact (first_last97 (by decide : 0 < 6) r.symm).1
  have next : sg n.lab (i+6*U.length) (i+6*U.length+U.length) = U := by
    rw [sg_eq_seg,show i+6*(U.length:Int) = i + 6 * (n.p:Int) by omega,seg_per n.per,base]
  rw [sg_split n.lab pl (by omega : i ≤ h), sg_split n.lab (by omega : i ≤ i+6*U.length)
      (by omega : i+6*(U.length:Int) ≤ h),sg_split n.lab (by omega : i+6*(U.length:Int) ≤ i+6*U.length+U.length)
      (by omega : i+6*(U.length:Int)+U.length ≤ h), next] at eq
  have size : (K ++ wpow U 6).length = (n.W ++ sg n.lab l i ++ sg n.lab i (i+6*U.length)).length := by
    have l1 := length_sg n.lab pl
    have l2 := length_sg n.lab (show i ≤ i+6*(U.length:Int) by omega)
    simp only [List.length_append,length_wpow]
    unfold i at *;omega
  rw [←List.append_assoc,←List.append_assoc n.W,←List.append_assoc, List.append_assoc _ (U ++ _),
    List.append_assoc U] at eq
  exact ⟨_, ((List.append_inj eq size).2).symm⟩

theorem back_misses (d : O.d = 6) (cu : R.Cur U) (cn : R.Cur n.V)
    (pw : seg w s (6*U.length) = wpow U 6)
    (ac : O.pref (a⁻¹*c) = L ++ wpow U 10 ++ N)
    (pre : L ++ wpow U 10 <+: O.pref (a⁻¹*b))
    (out : ¬ L ++ wpow U 11 <+: O.pref (a⁻¹*c))
    (st : Str O a c n q 15 H) (dep : ¬ H ++ wpow n.V 6 <+: O.pref (a⁻¹*b)) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ¬ wpow U 6 ++ N <:+ O.pref ((n.back j)⁻¹*c) := by
  obtain ⟨D,r⟩ := st.word
  have long : D.length + n.p ≤ N.length := by
    have short : (L ++ wpow U 10).length < (H ++ wpow n.V 6).length := by
      apply Nat.lt_of_not_ge
      intro le
      apply dep
      refine (before_take97 (V:=O.pref (a⁻¹*c)) ?_ ?_ le).trans pre
      · exact ⟨wpow n.V 9 ++ D, by rw [r,show (15:Nat) = 6+9 by decide,wpow_add];simp only [List.append_assoc]⟩
      · exact ⟨N,ac.symm⟩
    have := congrArg List.length (ac.symm.trans r)
    simp only [List.length_append, length_wpow, n.length_V] at short this
    omega
  have last : Str O a c n (q+((9:Nat):Int)*n.p) O.d (H ++ wpow n.V 9) := by
    refine ⟨st.phase.add _, ⟨D, ?_⟩, ?_⟩
    · rw [d,r,show (15:Nat) = 9+6 by decide,wpow_add];simp only [List.append_assoc]
    · have := n.vtx_sg (show q ≤ q + ((9:Nat):Int)*n.p by omega)
      rw [n.sg_phase st.phase 9 rfl,st.src,mul_assoc,← S.ev_append] at this
      exact this
  let h := q+((9:Nat):Int)*n.p + (O.d:Int)*n.p
  have word : O.pref (a⁻¹*c) = (H ++ wpow n.V 9) ++ (wpow n.V O.d ++ D) := by
    rw [d,r,show (15:Nat)=9+6 by decide,wpow_add];simp only [List.append_assoc]
  have pr := O.pref_pref (a⁻¹*c)
  rw [word, ←List.append_assoc _ (wpow n.V O.d)] at pr
  obtain ⟨j₀,far⟩ := Line.far_of_mark pr last.phase (Line.end_of last.phase word last.src)
  refine ⟨j₀+(-h).toNat+6*U.length+N.length, fun j hj bad => ?_⟩
  obtain ⟨K,g⟩ := bad
  obtain ⟨_,rj⟩ := far j (by omega)
  have rj : O.pref ((n.back j)⁻¹*c) = n.W ++ sg n.lab (n.pos j) h ++ D := rj
  have more := seventh d cu cn pw (by have := n.pos_le j;omega) long (g.trans rj)
  obtain ⟨T,hT⟩ := more
  exact out ⟨T,by rw [ac,wpow_succ' U 10,←List.append_assoc L,List.append_assoc _ U,hT]⟩

end Paths.Scene.Measure.Lap15
