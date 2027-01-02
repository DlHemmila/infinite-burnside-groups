import InfiniteBurnside.Odd.Long.Boundary95

/-! A lap seen beyond the exit on one side and before
the final suffix on the other side permits the covered path test. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
namespace Paths.Scene.Measure
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {L N : Line O} {x b a : G} {e f u q w : Int} {V T W : List A}

private theorem lap_word (ph : L.Phase q) : sg L.lab q (q + L.p) = L.V := by
  rw [L.sg_phase ph 1 (by simp), wpow_succ, wpow_zero, List.append_nil]

/-- Write the ray through a prescribed phase and the lap starting there. -/
theorem ray_lap95 {i : Nat} (_ray : L.IsRay b e V) (ph : L.Phase q)
    (lo : L.pos i ≤ q) (hi : q + L.p ≤ e)
    (read : L.far i b = L.W ++ sg L.lab (L.pos i) e ++ V) :
    L.far i b = (L.W ++ sg L.lab (L.pos i) q) ++ L.V ++ (sg L.lab (q + L.p) e ++ V) ∧
    L.back i * S.ev (L.W ++ sg L.lab (L.pos i) q) = L.vtx q := by
  constructor
  · rw [read,sg_split L.lab lo (by omega : q ≤ e),sg_split L.lab (by omega : q ≤ q + L.p) hi,lap_word ph]
    simp only [List.append_assoc]
  · rw [Line.back,S.ev_append,L.vtx_sg lo]; group

/-- Split the six complete laps ending at the right edge of the lap at w.
The extra letter on the prefix side matters at equality. -/
theorem suffix95 (fr : Framed O) (d : O.d = 6) (ph : L.Phase w)
    (_rb : L.IsRay b f T) (ru : L.IsRay x u W)
    (later : w + L.p ≤ f) (early : u ≤ w - 4 * L.p)
    {i : Nat} (lo : L.pos i ≤ w - 5 * L.p) (lo' : L.pos i ≤ u)
    (read : L.far i b = L.W ++ sg L.lab (L.pos i) f ++ T)
    (read' : L.far i x = L.W ++ sg L.lab (L.pos i) u ++ W) :
    L.V ++ (sg L.lab (w + L.p) f ++ T) <:+ O.pref (x⁻¹ * b) := by
  let h := w - 5 * L.p
  have phase : L.Phase h := by simpa [h,Int.sub_eq_add_neg] using ph.add (-5)
  let P := L.W ++ sg L.lab (L.pos i) h
  let D := sg L.lab (w + L.p) f ++ T
  have path : O.pref (((L.back i)⁻¹*x)*(x⁻¹*b)) = P ++ wpow L.V O.d ++ D := by
    rw [show ((L.back i)⁻¹*x)*(x⁻¹*b) = (L.back i)⁻¹*b by group]
    change L.far i b = _
    have p := L.p_pos
    rw [read,sg_split L.lab lo (by omega : w - 5 * L.p ≤ f),
      sg_split L.lab (by omega : w - 5 * L.p ≤ w + L.p) later,
      L.sg_phase phase O.d (by unfold h; rw [d]; omega)]
    simp only [P,h,D,List.append_assoc]
  rcases fr _ L.lapV _ _ _ _ path with ⟨x',U,Q,hx,l⟩|⟨_,y,Q,_,r⟩
  · have hb : L.W ++ sg L.lab (L.pos i) f ++ T = P ++ L.V ++ (wpow L.V 5 ++ D) := by
      rw [← read]
      rw [show ((L.back i)⁻¹*x)*(x⁻¹*b) = (L.back i)⁻¹*b by group,d,wpow_succ] at path
      simpa only [Line.far,List.append_assoc] using path
    have hu : L.W ++ sg L.lab (L.pos i) u ++ W = P ++ L.V ++ x' :: Q := read'.symm.trans l
    have : 0 < L.p := L.p_pos
    -- Apply the stop test to a prefix containing the first extra letter.
    rw [wpow_succ,hx] at hb
    rw [hx] at hu
    have le := stop_len (s:=L.lab) (lo:=L.pos i) (e:=u) (e':=f) (W:=L.W) (R:=W) (R':=T) (X:=P ++ (x'::U) ++ [x']) (Y:=Q) (Y':=U ++ wpow (x'::U) 4 ++ D)
      (by simpa only [List.append_assoc,List.singleton_append] using hu)
      (by simpa only [List.append_assoc,List.singleton_append,List.cons_append] using hb) ru.stop lo' (by omega)
    have := length_sg L.lab lo
    have := length_sg L.lab lo'
    have len := L.length_V
    rw [hx] at len
    simp only [P,h,List.length_append,List.length_cons,List.length_nil] at le len
    omega
  · exact ⟨Q ++ [y],by rw [r,List.append_assoc,List.singleton_append]⟩

/-- If the forward exit reaches w and the back exit is at least
one lap beyond w, a shared N lap would make an excursion at w. -/
theorem cross95 [ReadingModel] (fr : Framed O) (d : O.d = 6) (cover : NoReturn.Covered O)
    (cur : R.Cur L.V) (cur' : R.Cur N.V) (diff : L.Differ N) (per : L.p = N.p)
    (ph : L.Phase w) (phase : N.Phase q)
    (ra : L.IsRay a e V) (rb : L.IsRay b f T) (du : Dep L N.back u)
    (lo : w ≤ e) (lt : e < f) (hi : w + L.p ≤ f) (early : u ≤ w - 4 * L.p)
    (showA : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P Q, L.far i a = P ++ N.V ++ Q ∧
      L.back i * S.ev P = N.vtx q ∧ L.W.length ≤ P.length)
    (showB : ∃ e' V', N.IsRay b e' V' ∧ q + N.p ≤ e') : False := by
  obtain ⟨e',V',ray,far⟩ := showB
  obtain ⟨j₀,dr⟩ := du
  let D := sg L.lab (w + L.p) f ++ T
  obtain ⟨j,jh,jlo,jword⟩ := ray.at (j₀ + (-q).toNat + (-e').toNat + (L.V ++ D).length)
  have pos := N.pos_le j
  have jl : N.pos j ≤ q := by omega
  obtain ⟨K₀,addr⟩ := ray_lap95 ray phase jl far jword
  let K := N.W ++ sg N.lab (N.pos j) q
  let C := sg N.lab (q + N.p) e' ++ V'
  have right : O.pref ((N.back j)⁻¹ * b) = K ++ N.V ++ C := K₀
  obtain ⟨W,ru⟩ := dr j (by omega)
  obtain ⟨i₀,A₀⟩ := showA
  obtain ⟨i₁,ur⟩ := ru.reads
  obtain ⟨i,ih,⟨il,aw⟩,⟨_,bw⟩⟩ := ra.at₂ rb (i₀+i₁+(-(w-5*L.p)).toNat)
  obtain ⟨ul,uw⟩ := ur i (by omega)
  obtain ⟨P,Q,left,ad,plen⟩ := A₀ i (by omega)
  have ip := L.pos_le i
  have iw : L.pos i ≤ w := by omega
  let H := L.W ++ sg L.lab (L.pos i) w
  obtain ⟨base,src⟩ := ray_lap95 rb ph iw hi bw
  have endJ : (L.W ++ sg L.lab (L.pos i) e).length < (P ++ N.V).length := by
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨_,hit⟩ := Line.lap_on phase ad plen il (aw.symm.trans left) le
    have := longer_of_lap cur' diff.symm phase hit.symm
    omega
  have beginJ : H.length ≤ (P ++ N.V).length := by
    have := length_sg L.lab iw
    have := length_sg L.lab il
    unfold H
    rw [List.length_append] at endJ ⊢
    omega
  have pref : H <+: P ++ N.V := by
    have aH : H <+: L.far i a := ⟨sg L.lab w e ++ V, by
      rw [aw,sg_split L.lab iw lo]; simp only [H,List.append_assoc]⟩
    exact before_take aH (⟨Q,left.symm⟩ : P ++ N.V <+: L.far i a) beginJ
  obtain ⟨J,rwJ⟩ := suffix95 fr d ph rb ru hi early (by omega) ul bw uw
  have eq : N.W ++ sg N.lab (N.pos j) e' ++ V' = J ++ L.V ++ D := by
    rw [←jword]; exact ((List.append_assoc _ _ _).trans rwJ).symm
  have jsrc : N.back j * S.ev J = L.vtx w := by
    rw [←src]
    apply mul_right_cancel (b := S.ev (L.V ++ D))
    have ev := L.ev_far i b
    have ev' := N.ev_far j b
    rw [base,List.append_assoc] at ev
    rw [← show J ++ (L.V ++ D) = N.far j b from rwJ] at ev'
    rw [mul_assoc,mul_assoc,←S.ev_append,←S.ev_append,ev,ev',Line.back,Line.back]; group
  have jlen : N.W.length ≤ J.length := by
    have := length_sg N.lab jlo
    have l := congrArg List.length (jword.symm.trans (show N.far j b = J ++ (L.V ++ D) from rwJ.symm))
    rw [List.length_append,List.length_append,List.length_append (as:=J)] at l
    omega
  have late : (N.W ++ sg N.lab (N.pos j) e').length < (J ++ L.V).length := by
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨_,hit⟩ := Line.lap_on ph jsrc jlen jlo eq le
    have := longer_of_lap cur diff ph hit.symm
    omega
  have kj : K.length ≤ J.length := by
    have := length_sg N.lab jlo
    have := length_sg N.lab jl
    rw [List.length_append,List.length_append,L.length_V] at late
    unfold K; rw [List.length_append]; omega
  have suff : L.V ++ D <:+ N.V ++ C := by
    have r := right.symm.trans rwJ.symm
    rw [List.append_assoc] at r
    obtain ⟨M,_,hm⟩ := prefix_cut r kj
    exact ⟨M,hm.symm⟩
  obtain ⟨M,mp⟩ := pref
  obtain ⟨I,is⟩ := suff
  have crossed := cover (a:=L.back i) (v:=a) (o:=N.back j) (b:=b)
    (L:=H) (M:=L.V ++ D) (Y:=M ++ C) (Z:=P ++ I) N.lapV left right (ad.trans addr.symm)
    (by rw [←List.append_assoc]; exact base) (by rw [←mp,List.append_assoc])
    (by rw [List.append_assoc P,←is,List.append_assoc])
  have same : L.far i b = P ++ N.V ++ C := by rw [crossed,← List.append_assoc]; exact base
  exact Nat.not_le_of_gt endJ (stop_len (aw.symm.trans left) (bw.symm.trans same) ra.stop il lt)

end Paths.Scene.Measure
