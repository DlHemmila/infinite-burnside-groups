import InfiniteBurnside.Odd.Medium.Strip93

/-! Compare a remote point with both sides at the **sixth** lap.
This avoids splitting on the position of that lap on the second path. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e t : G} {U L M N P D I K Q H J T W Y B X : List A} {R : Ranks O}
  {n : Line O} {w : Int → A} {x s z : Int} {v : Nat}

/-- A preferred word cannot repeat an addressed lap. -/
theorem unique_lap (cov : NoReturn.Covered O) (lap : O.Lap J)
    (f : O.pref (a⁻¹*b) = X ++ J ++ T) (g : O.pref (a⁻¹*b) = Y ++ J ++ W)
    (ad : a * S.ev X = a * S.ev Y) : X = Y := by
  have aux : ∀ {L M N P}, O.pref (a⁻¹*b) = L ++ J ++ M → O.pref (a⁻¹*b) = N ++ J ++ P →
      a * S.ev L = a * S.ev N → N.length ≤ L.length → L = N := by
    intro L M N P h k eq le
    obtain ⟨D,hd,_⟩ := prefix_cut (k.symm.trans h) (by simp only [List.length_append];omega)
    have r := cov lap h k eq k (Y:=D ++ P) (Z:=L ++ J) (by rw [hd,List.append_assoc]) rfl
    exact List.append_cancel_right (List.append_cancel_right r)
  rcases Nat.le_total Y.length X.length with h|h
  · exact aux f g ad h
  · exact (aux g f ad.symm h).symm

/-- The base and the way from t have a common tail M. The other two ways
keep the suffixes from J and the way from t keeps M up to D. Then the
way from b also keeps M up to D, even if J ends before M starts. -/
theorem square_prefix (cov : NoReturn.Covered O) (lap : O.Lap J)
    (ba : O.pref (b⁻¹*a) = B ++ D ++ M)
    (ta : O.pref (t⁻¹*a) = T ++ D ++ M)
    (tc : T ++ D <+: O.pref (t⁻¹*c))
    (ba' : O.pref (b⁻¹*a) = X ++ J ++ W)
    (bc' : O.pref (b⁻¹*c) = X ++ J ++ N)
    (ta' : O.pref (t⁻¹*a) = Y ++ J ++ W)
    (tc' : O.pref (t⁻¹*c) = H ++ J ++ N) :
    B ++ D <+: O.pref (b⁻¹*c) := by
  by_cases le : (B ++ D).length ≤ (X ++ J).length
  · obtain ⟨V,hv,_⟩ := prefix_cut (ba.symm.trans ba') le
    exact ⟨V ++ N, by rw [bc',hv];simp only [List.append_assoc]⟩
  obtain ⟨V,hv,hw⟩ := prefix_cut (ba'.symm.trans ba) (by omega)
  have e := ta.symm.trans ta'
  rw [hw,←List.append_assoc (Y ++ J)] at e
  have ey := List.append_cancel_right e
  obtain ⟨Z,hz⟩ := tc
  rw [ey,List.append_assoc (Y ++ J)] at hz
  have ad := (cut_address (by rw [List.append_assoc] at ta';exact ta')
    (by rw [List.append_assoc] at ba';exact ba')).trans
    (cut_address (by rw [List.append_assoc] at bc';exact bc')
      (by rw [List.append_assoc] at tc';exact tc'))
  have same := unique_lap cov lap hz.symm tc' ad
  subst H
  have nn := List.append_cancel_left (hz.trans tc')
  exact ⟨Z,by rw [bc',hv,List.append_assoc,nn]⟩

theorem lap_inside (R : Ranks O) (ju : O.Lap J) (iu : O.Lap I) {k : Nat}
    (eq : wpow I k = X ++ J ++ Y) : J.length ≤ I.length := by
  obtain ⟨f,p,t⟩ := exists_seq (O.lap_ne _ iu)
  have part : seg f 0 (k*I.length) = X ++ J ++ Y := by rw [seg_pow p,t,eq]
  have sizes := congrArg List.length part
  simp only [length_seg,List.length_append] at sizes
  have hit : seg f X.length J.length = J := by
    have h := part
    rw [show k*I.length = X.length + (J.length + Y.length) by omega,seg_add,
      Int.zero_add,seg_add,List.append_assoc] at h
    exact (List.append_inj (List.append_inj h (length_seg ..)).2 (length_seg ..)).1
  apply Classical.byContradiction;intro bad
  exact lap_no_border97 R (k:=J.length) (s:=X.length) (w:=f) (i:=J.length - I.length)
    (by rw [hit];exact ju) (by omega) (by have := List.length_pos_iff.mpr (O.lap_ne _ iu);omega)
    (by rw [show ((J.length - (J.length-I.length) : Nat) : Int) = 1 * (I.length:Int) by omega,seg_per p])

theorem in_middle (eq : X ++ W ++ Y = L ++ M ++ N) (lo : L.length ≤ X.length)
    (hi : N.length ≤ Y.length) : ∃ V Z, M = V ++ W ++ Z := by
  simp only [List.append_assoc] at eq
  obtain ⟨V,_,ev⟩ := prefix_cut eq.symm lo
  rw [←List.append_assoc] at ev
  obtain ⟨Z,_,ez⟩ := suffix_cut ev.symm hi
  exact ⟨_,_,ez⟩

theorem six_after_one (jp : O.Lap J) (e : I.length = J.length)
    (short : B ++ I <+: H ++ wpow J 15 ++ W)
    (lo : H.length ≤ B.length) (hi : B.length + 6*I.length ≤ H.length + 15*J.length) :
    B ++ wpow I 6 <+: H ++ wpow J 15 ++ W := by
  obtain ⟨f,p,t⟩ := exists_seq (O.lap_ne _ jp)
  let u := B.length - H.length
  have h : wpow J 15 = seg f 0 u ++ seg f u (6*I.length) ++ seg f (u+(↑(6*I.length:Nat):Int)) (15*J.length-u-6*I.length) := by
    have r := seg_pow p 0 15
    rw [t] at r
    rw [←r,show 15*J.length = u + (6*I.length + (15*J.length-u-6*I.length)) by unfold u;omega,seg_add,Int.zero_add,seg_add,List.append_assoc]
    congr 3;omega
  have first : seg f u I.length = I := by
    obtain ⟨C,g⟩ := short
    rw [h, show (6:Nat)=1+5 by decide,Nat.add_mul,Nat.one_mul,seg_add] at g
    simp only [List.append_assoc] at g
    rw [←List.append_assoc H] at g
    exact (List.append_inj (List.append_inj g.symm (by rw [List.length_append,length_seg];unfold u;omega)).2 (length_seg ..)).1
  have per : Per f (I.length:Int) := by rwa [e]
  rw [h,seg_pow per,first]
  obtain ⟨C,g⟩ := short
  rw [h] at g
  simp only [List.append_assoc] at g
  rw [←List.append_assoc H] at g
  rw [(List.append_inj g (by rw [List.length_append,length_seg];unfold u;omega)).1]
  refine ⟨seg f (u+(↑(6*I.length:Nat):Int)) (15*J.length-u-6*I.length) ++ W, ?_⟩
  simp only [List.append_assoc]

end Paths.Scene.Measure.Lap15

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e t : G} {U L M N P D I K Q H J T W Y B X : List A} {R : Ranks O}
  {n : Line O} {w : Int → A} {x s z : Int} {v : Nat}

/-- Use both copies of the forced sixth lap. A long extension of the
central line on the remote side leaves no room for the competing run.
I is the reverse central lap, J the competing lap. -/
theorem no_six (d : O.d = 6) (cov : NoReturn.Covered O)
    (cu : R.Cur I) (cj : R.Cur J) {k : Nat}
    (room : B.length + I.length ≤ k*I.length)
    (ba : O.pref (b⁻¹*a) = B ++ wpow I 15 ++ D)
    (no16 : ¬ wpow I 16 ++ D <:+ O.pref (b⁻¹*a))
    (ta : O.pref (t⁻¹*a) = P ++ wpow I k ++ wpow I 15 ++ D)
    (tc : P ++ wpow I k ++ I <+: O.pref (t⁻¹*c))
    (bc : O.pref (b⁻¹*c) = H ++ wpow J 15 ++ N)
    (miss : ¬ B ++ wpow I 6 <+: O.pref (b⁻¹*c))
    (out : ¬ H ++ wpow J 15 <+: O.pref (b⁻¹*a))
    (ba' : O.pref (b⁻¹*a) = H ++ wpow J 6 ++ W)
    (ta' : O.pref (t⁻¹*a) = Y ++ J ++ W)
    (tc' : O.pref (t⁻¹*c) = X ++ J ++ (wpow J 9 ++ N)) : False := by
  have ip := R.cur_lap _ cu
  have jp := R.cur_lap _ cj
  have hp := cur_pos97 R cu
  have bc' : O.pref (b⁻¹*c) = H ++ wpow J 6 ++ (wpow J 9 ++ N) := by
    rw [bc,show (15:Nat)=6+9 by decide,wpow_add];simp only [List.append_assoc]
  have sh : H.length + 6*J.length < B.length + 6*I.length := by
    apply Nat.lt_of_not_ge
    intro h
    apply miss
    apply List.IsPrefix.trans _ (show H ++ wpow J 6 <+: O.pref (b⁻¹*c) from ⟨_,bc'.symm⟩)
    refine before_take97 (V:=O.pref (b⁻¹*a)) ?_ ⟨_,ba'.symm⟩ (by simp only [List.length_append,length_wpow];omega)
    exact ⟨wpow I 9 ++ D, by rw [ba,show (15:Nat)=6+9 by decide,wpow_add];simp only [List.append_assoc]⟩
  have l := congrArg List.length (ba.symm.trans ba')
  have l' := congrArg List.length (ta.symm.trans ta')
  simp only [List.length_append,length_wpow] at l l'
  have le : J.length ≤ I.length := by
    have wt : Y ++ J ++ W = P ++ wpow I (k+15) ++ D := by
      rw [←ta',ta,wpow_add];simp only [List.append_assoc]
    obtain ⟨V,Z,g⟩ := in_middle wt (by omega) (by omega)
    exact lap_inside R jp ip g
  have lo : H.length ≤ B.length := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨V,Z,g⟩ := in_middle (ba'.symm.trans ba) (by omega) (by omega)
    apply R.shorter _ _ cj cu (by omega) 15 V Z
    rwa [d]
  have mid : B ++ I <+: O.pref (b⁻¹*c) := by
    apply square_prefix (M:=wpow I 14 ++ D) (X:=H ++ wpow J 5) cov jp _ _ tc _ _ ta' tc'
    · rw [ba,wpow_succ I 14];simp only [List.append_assoc]
    · rw [ta,wpow_succ I 14];simp only [List.append_assoc]
    · rw [ba',wpow_succ' J 5];simp only [List.append_assoc]
    · rw [bc',wpow_succ' J 5];simp only [List.append_assoc]
  have next : B.length + I.length < H.length + 15*J.length := by
    apply Nat.lt_of_not_ge
    intro h
    apply out
    refine List.IsPrefix.trans (before_take97 (V:=O.pref (b⁻¹*c)) ⟨_,bc.symm⟩ mid
      (by simp only [List.length_append,length_wpow];omega)) ?_
    exact ⟨wpow I 14 ++ D,by rw [ba,wpow_succ I 14];simp only [List.append_assoc]⟩
  have eq : I.length = J.length := by
    obtain ⟨V,Z,g⟩ := in_middle (show B ++ I ++ _ = _ from (Exists.choose_spec mid).trans bc)
      lo (by
        have h := congrArg List.length ((Exists.choose_spec mid).trans bc)
        simp only [List.length_append,length_wpow] at h;omega)
    have := lap_inside R ip jp g
    omega
  have room' : B.length + 6*I.length ≤ H.length + 15*J.length := by
    apply Nat.le_of_not_gt
    intro h
    apply no16
    have k0 : 1 ≤ k := by cases k with
      | zero => simp only [Nat.zero_mul] at room;omega
      | succ => omega
    have pre : wpow I 16 ++ D <:+ O.pref (t⁻¹*a) := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le k0
      exact ⟨P ++ wpow I z,by rw [ta,show 1+z=z+1 by omega,wpow_succ' I z,wpow_succ I 15];simp only [List.append_assoc]⟩
    have suf : W <:+ O.pref (t⁻¹*a) := ⟨_,ta'.symm⟩
    exact (after_take97 pre suf (by simp only [List.length_append,length_wpow];omega)).trans ⟨_,ba'.symm⟩
  apply miss
  rw [bc] at mid ⊢
  exact six_after_one jp eq mid lo room'

end Paths.Scene.Measure.Lap15
