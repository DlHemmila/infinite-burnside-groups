import InfiniteBurnside.Odd.Medium.Align93

/-! The remote end V is used twice, once at each copy of the same
six-lap mark. This is the contact on the right. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e t : G} {U L M N P D I K Q H J T W Y B X : List A} {R : Ranks O}
  {n : Line O} {w : Int → A} {x s z : Int} {v : Nat}

theorem sixth [Ungapped O] (d : O.d = 6) (lap : O.Lap J)
    (w : O.pref (b⁻¹*c) = H ++ wpow J 6 ++ N) (miss : ¬ H ++ J <+: O.pref (b⁻¹*t)) :
    ∃ Y, O.pref (t⁻¹*c) = Y ++ J ++ N := by
  rcases Ungapped.framed J lap (b⁻¹*t) (t⁻¹*c) H N (by rw [d, ←w]; congr 1;group)
    with ⟨u,L,T,_,h⟩ | ⟨L,u,T,_,h⟩
  · exact (miss ⟨_,h.symm⟩).elim
  · exact ⟨T ++ [u], by rw [h];simp only [List.append_assoc,List.cons_append,List.nil_append]⟩

theorem back_off (d : O.d = 6) (sep : NoReturn.Separated O) (cj : R.Cur n.V)
    {q : Int} (st : Str O b c n q 15 H) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ¬ H ++ n.V <+: O.pref (b⁻¹*n.back i) := by
  obtain ⟨N,g⟩ := st.word
  have w : O.pref (b⁻¹*c) = H ++ (wpow n.V O.d ++ (wpow n.V 9 ++ N)) := by
    rw [d,g,show (15:Nat)=6+9 by decide,wpow_add,List.append_assoc (wpow _ _)]
  have h := O.pref_pref (b⁻¹*c)
  rw [w,←List.append_assoc H] at h
  obtain ⟨l,far⟩ := Line.far_of_mark h st.phase (Line.end_of st.phase w st.src)
  refine ⟨l,fun i hi ⟨Z,z⟩ => ?_⟩
  obtain ⟨le,m⟩ := far i hi
  rw [sg_split n.lab le (by rw [d];omega : q ≤ q+O.d*n.p),n.sg_mark st.phase,d,wpow_succ n.V 5] at m
  let Y := n.W ++ sg n.lab (n.pos i) q
  have mf : O.pref ((n.back i)⁻¹*c) = Y ++ n.V ++ (wpow n.V 5 ++ (wpow n.V 9 ++ N)) := by
    unfold Line.far at m; rw [m]; simp only [Y,List.append_assoc]
  rw [d, wpow_succ n.V 5,List.append_assoc n.V] at w
  refine sep (R.cur_lap _ cj) mf z.symm ?_
  exact cut_address (by rw [List.append_assoc Y] at mf;exact mf) w

theorem across_ten (sep : NoReturn.Separated O) (lap : O.Lap U)
    (ab : O.pref (a⁻¹*b) = L ++ wpow U 15 ++ M)
    (ac : L ++ wpow U 10 <+: O.pref (a⁻¹*c)) :
    ¬ S.winv M ++ wpow (S.winv U) 6 <+: O.pref (b⁻¹*c) := by
  intro h
  have e : wpow U 6 ++ M <:+ O.pref (c⁻¹*b) := by
    have h' := h
    rw [reflect O c b] at h'
    exact Tile.inv_pre.mp (by rw [S.winv_append,S.winv_wpow];exact h')
  obtain ⟨W,hw⟩ := e
  obtain ⟨Z,hz⟩ := ac
  rw [show (15:Nat)=9+6 by decide, wpow_add,←List.append_assoc L,List.append_assoc _ (wpow U 6)] at ab
  have ad := cut_address ab hw.symm
  rw [wpow_succ U 5,List.append_assoc U,←List.append_assoc W] at hw
  rw [wpow_succ' U 9,←List.append_assoc L] at hz
  exact sep lap hw.symm hz.symm ad.symm

theorem v_prefix [Ungapped O] (d : O.d = 6) (cu : R.Cur U)
    {k : Nat} (l : 5 ≤ k) (atw : O.pref (a⁻¹*t) = L ++ wpow U 15 ++ wpow U k ++ P)
    (miss : ¬ L ++ wpow U 11 <+: O.pref (a⁻¹*c)) :
    S.winv P ++ wpow (S.winv U) k ++ S.winv U <+: O.pref (t⁻¹*c) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have eq : O.pref (a⁻¹*t) = (L ++ wpow U 5) ++ wpow U 15 ++ (wpow U i ++ P) := by
    rw [atw,wpow_add];simp only [List.append_assoc]
    rw [←List.append_assoc (wpow U 15),←List.append_assoc (wpow U 5) (wpow U 15),←wpow_add,←wpow_add]
  have tail := (clip15 R d cu c eq).resolve_left (by rw [List.append_assoc,←wpow_add];exact miss)
  rw [reflect O c t,←S.winv_wpow,←S.winv_append,←S.winv_append,Tile.inv_pre]
  rw [wpow_succ U 5,List.append_assoc] at tail
  rw [wpow_add,List.append_assoc (wpow U 5)];exact tail

/-- In the late branch F reaches the 20 gate and t misses 15. No
assumption is made on how many laps of the central run b sees. -/
theorem late_off [Ungapped O] (d : O.d = 6) (cov : NoReturn.Covered O)
    (cu : R.Cur U) (cj : R.Cur n.V) {q : Int} {k : Nat}
    (room : (S.winv M).length + (S.winv U).length ≤ k * (S.winv U).length) (k5 : 5 ≤ k)
    (ab : O.pref (a⁻¹*b) = L ++ wpow U 15 ++ M)
    (ac : L ++ wpow U 10 <+: O.pref (a⁻¹*c))
    (miss : ¬ L ++ wpow U 11 <+: O.pref (a⁻¹*c))
    (ban : ¬ L ++ wpow U 16 <+: O.pref (a⁻¹*b))
    (atw : O.pref (a⁻¹*t) = L ++ wpow U 15 ++ wpow U k ++ P)
    (short : ¬ Y <+: O.pref (b⁻¹*t))
    (hit : Y <+: O.pref (b⁻¹*c))
    (far : ∀ i₀ : Nat, ∃ i, i₀ ≤ i ∧ Y <+: O.pref (b⁻¹*n.back i))
    (st : Str O b c n q 15 H)
    (out : ¬ H ++ wpow n.V 15 <+: O.pref (b⁻¹*a)) :
    ¬ H ++ wpow n.V 6 <+: O.pref (b⁻¹*a) := by
  obtain ⟨i₀,off⟩ := back_off d cov.separated cj st
  obtain ⟨i,hi,fi⟩ := far i₀
  obtain ⟨N,bc⟩ := st.word
  rw [←List.append_assoc] at bc
  have h : ¬ H ++ n.V <+: O.pref (b⁻¹*t) := by
    intro f
    have g : H ++ n.V <+: O.pref (b⁻¹*c) :=
      ⟨wpow n.V 14 ++ N,by rw [bc,wpow_succ n.V 14];simp only [List.append_assoc]⟩
    rcases List.prefix_or_prefix_of_prefix g hit with e|e
    · exact off i hi (e.trans fi)
    · exact short (e.trans f)
  rintro ⟨W,ba⟩
  have pref : O.pref (b⁻¹*c) = H ++ wpow n.V 6 ++ (wpow n.V 9 ++ N) := by
    rw [bc,show (15:Nat)=6+9 by decide,wpow_add];simp only [List.append_assoc]
  obtain ⟨X,ve⟩ := sixth d (R.cur_lap _ cj) ba.symm h
  obtain ⟨Z,vc⟩ := sixth d (R.cur_lap _ cj) pref h
  refine no_six (D:=S.winv L) d cov (R.cur_inv _ cu) cj room ?_ ?_ ?_ (v_prefix d cu k5 atw miss) bc
    (across_ten cov.separated (R.cur_lap _ cu) ab ac) out ba.symm ve vc
  · rw [reflect O a b,ab,S.winv_append,S.winv_append,S.winv_wpow,List.append_assoc]
  · rw [reflect O a b,←S.winv_wpow,←S.winv_append,Tile.inv_end];exact ban
  · rw [reflect O a t,atw,S.winv_append,S.winv_append,S.winv_append,S.winv_wpow,S.winv_wpow]
    simp only [List.append_assoc]

end Paths.Scene.Measure.Lap15
