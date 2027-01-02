import InfiniteBurnside.Odd.Medium.Peak93
import InfiniteBurnside.Odd.Short.DecidingD

/-! When the first copy is obscured, only five counted laps can lie in
front of its ordinary beginning. A difference in price forces a genuine
difference at the two exits of the root. Thus the reverse observer
misses the very first lap, improving the ordinary nine to five. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

open SixWindow Gates
local notation "𝕋" => tree X.property
local notation "Λ" => Gates.law97.law

theorem kap_order (l : Line O) {i j : Int} (e : l.kap 200 i < l.kap 200 j) : i < j := by
  apply Int.lt_of_not_ge; intro le
  have := l.up_le (Int.le_trans le (l.up_spec i).1)
  unfold Line.kap at e
  omega

theorem price_early [Ungapped O] (d : O.d = 6) (sep : NoReturn.Separated O)
    {B : C.Dir X.1} {j t : Int}
    (on : (𝕋).agree (address X b) ((𝕋).e B) j)
    (le : Gates.L 𝕋 Λ B ≤ j) (jt : j ≤ t)
    (ag : (𝕋).agree (address X b) (address X c) j)
    (ne : value 𝕋 Λ ((C.ln X.1).kap 200) (address X b) ≠ value 𝕋 Λ ((C.ln X.1).kap 200) (address X c))
    (only : ∀ n, (𝕋).agree (address X b) ((𝕋).e n) (Gates.L 𝕋 Λ n) →
        Gates.L 𝕋 Λ n ≤ t → n ≠ B → (𝕋).a B < (𝕋).σ n) :
    (𝕋).D (address X b) < (𝕋).cut B 1 := by
  haveI := good97 (T:=𝕋) (d97 d X.2)
  have w := lag97 (C:=C) d X.2
  have fo : (𝕋).D ((𝕋).e B) < (𝕋).cut B (𝕋).d := (𝕋).off B
  have dB := d_le_L (T:=𝕋) (Γ:=Λ) B
  have db := (𝕋).dep _ _ _ ((𝕋).symm _ _ _ on) (by omega)
  have dc := (𝕋).dep _ _ _ ag (by omega)
  have rr : ∃ n, (Starts 𝕋 Λ (address X b) n ∨ Starts 𝕋 Λ (address X c) n) ∧
      (𝕋).D (address X b) < (𝕋).D ((𝕋).e ((𝕋).rev n)) := by
    rcases Int.lt_or_gt_of_ne ne with l|l
    · obtain ⟨n,h,lt,_⟩ := Short97.raised w (three_first (w:=9) (lo:=15) (mid:=20) (hi:=25)) dc.symm l
      exact ⟨n,.inr h.1,by rw [←dc]; exact kap_order _ lt⟩
    · obtain ⟨n,h,lt,_⟩ := Short97.raised w (three_first (w:=9) (lo:=15) (mid:=20) (hi:=25)) dc l
      exact ⟨n,.inl h.1,kap_order _ lt⟩
  obtain ⟨n,root,lt⟩ := rr
  have bn : (𝕋).b n ≤ (𝕋).D (address X b) := by
    rcases root with h|h
    · rw [h.dep]; exact h.root
    · rw [← dc,h.dep]; exact h.root
  have an : ∀ i, i ≤ Gates.L 𝕋 Λ n → i ≤ j → (𝕋).agree (address X b) ((𝕋).e n) i := by
    intro i lo hi
    rcases root with h|h
    · exact down h.on lo
    · exact (𝕋).trans _ _ _ _ (down ag hi) (down h.on lo)
  have same : n = B := by
    apply Classical.byContradiction;intro h
    rcases Int.le_total (Gates.L 𝕋 Λ B) (Gates.L 𝕋 Λ n) with lo|lo
    · have := w.low B n (Ne.symm h) (swap (down on le) (an _ lo le));omega
    · have f := an _ (Int.le_refl _) (by omega)
      have s := only _ f (by omega) h
      have r := (𝕋).start n;have u := (𝕋).start B
      exact (𝕋).only n B _ 0 h (swap f (down on (by omega))) (by decide) (by omega)
        (by rw [Int.zero_add];exact d_le_L _)
  subst n
  rw [db] at lt ⊢
  have h := LapD.Short97.agree_to_exit (B.e.dep X.2).choose_spec
    ((B.rev.e).dep X.2).choose_spec (Int.le_of_lt lt)
  have l := ((𝕋).birth B _).mp h
  exact Int.lt_of_le_of_lt l (LapD.Short97.early sep X.2 B)

theorem reverse1 {X : α} {hX : C.line X} {z : C.Dest X} {a b : G} {da : Int} (d : O.d = 6) (fr : Framed O) (three : Lost3 O)
    (fix : z.val = fun _ => b) (a0 : Dep (C.ln X) (fun _ => a) da)
    (ahead : (tree hX).D z < da) (n : C.Dir X)
    {m : Nat} (ge : 21 ≤ m) (timed : (tree hX).D z < (tree hX).cut n 1)
    (hit : (tree hX).agree z n.e ((tree hX).cut n m)) :
    Common (C.ln X) a b ((tree hX).cut n 5) := by
  let ℓ := C.ln X
  let db := (tree hX).D z
  have dep : Dep ℓ z.val db := (z.dep hX).choose_spec
  rw [fix] at dep
  obtain ⟨j,h⟩ := a0
  obtain ⟨j',h'⟩ := dep
  obtain ⟨lA,ra⟩ := h j (Nat.le_refl _)
  obtain ⟨lB,rb⟩ := h' j' (Nat.le_refl _)
  obtain ⟨ia,fa⟩ := ra.reads
  obtain ⟨ib,fb⟩ := rb.reads
  obtain ⟨ir,g⟩ := DecidingD.counted (hX:=hX) fix n (i:=0) (m:=m) (by simpa using hit)
  refine ⟨ia+ib+ir,fun i hi => ?_⟩
  obtain ⟨_,fi⟩ := fa i (by omega)
  obtain ⟨early,fj⟩ := fb i (by omega)
  obtain ⟨P,D,word,psize,_⟩ := g i (by omega)
  have miss : ¬ Head P n.1.V (ℓ.far i a) 1 := by
    have len : ℓ.W.length + (db-ℓ.pos i) < ((P++wpow n.1.V 1).length:Int) := by
      rw [List.length_append,length_wpow,n.1.length_V]
      change db < (tree hX).a n + 1*(n.1.p:Int) at timed
      change (P.length:Int) = ℓ.W.length + ((tree hX).a n + (0:Int)*(n.1.p:Int) - ℓ.pos i) at psize
      omega
    have eq : ℓ.far i b = P ++ wpow n.1.V 1 ++ (wpow n.1.V (m-1) ++ D) := by
      rw [word,←List.append_assoc,List.append_assoc P (wpow n.1.V 1),←wpow_add];congr 3;omega
    cases lB with
    | nil =>
      have sz := congrArg List.length (eq.symm.trans fj)
      simp only [List.length_append,List.length_nil] at sz len
      have := length_sg ℓ.lab early
      omega
    | cons x lB =>
      letI := LapD.leastModel
      exact missed_start i lA da db ahead fi eq fj (rb.stop x lB rfl) early len
  have six := fr _ n.1.lapV
  rw [d] at six
  have right : Tail n.1.V D (O.pref (a⁻¹*b)) (m-5) := by
    have e : O.pref ((ℓ.back i)⁻¹ * a * (a⁻¹ * b)) = P ++ wpow n.1.V m ++ D := by
      rwa [show (ℓ.back i)⁻¹ * a * (a⁻¹ * b) = (ℓ.back i)⁻¹ * b by group]
    exact SixWindow.retain (q:=0) six (three _ n.1.lapV ⟨_,_,n.1.crossV⟩) e (by omega) miss
  refine ⟨P ++ wpow n.1.V 5,wpow n.1.V (m-5) ++ D,?_,?_,right⟩
  · rw [word,←List.append_assoc,List.append_assoc P (wpow n.1.V 5),←wpow_add];congr 3;omega
  · rw [List.length_append,length_wpow,n.1.length_V]
    change (P.length:Int) = _ + ((tree hX).a n + (0:Int)*(n.1.p:Int) - _) at psize
    change _ = _ + ((tree hX).a n + 5*(n.1.p:Int) - _)
    omega

theorem earlier_view {o e : Int} {β r : Nat}
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (V : ClockSight X.2 (address X b) w v o β (C.pt a.1*S.ev P))
    (vw : View (C.ln X.1) (C.pt a.1*S.ev P) w β (6*v) D (C.pt b.1))
    (hb : β ≤ 2*v) (cm : Common (C.ln X.1) (C.pt a.1) (C.pt b.1) e)
    (hr : r ≤ 6*v) (le : e ≤ o+r) :
    View (C.ln X.1) (C.pt a.1*S.ev P) w r (6*v) D (C.pt b.1) := by
  obtain ⟨i₀,vl⟩ := vw.length T.late V hb
  obtain ⟨i₁,h⟩ := cm
  refine ⟨i₀+i₁,fun i hi => ?_⟩
  obtain ⟨E,_,eE,len⟩ := vl i (by omega)
  obtain ⟨J,M,m,jl,tail⟩ := h i (by omega)
  have base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) =
      (P ++ seg w 0 r) ++ (seg w r (6*v-r) ++ D) := by
    rw [T.base,show 6*v=r+(6*v-r) by omega,seg_add,Int.zero_add,Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  have t : seg w r (6*v-r) ++ D <:+ M := by
    apply after_take97 (V:=O.pref ((C.pt a.1)⁻¹*C.pt b.1)) ⟨_,base.symm⟩ tail
    have sz := congrArg List.length (eE.symm.trans m)
    simp only [List.length_append,length_seg] at sz ⊢
    omega
  obtain ⟨Q,hq⟩ := t
  rw [←hq,←List.append_assoc J] at m
  refine ⟨_,?_,m⟩
  rw [mul_assoc,← S.ev_append]
  exact cut_address (show O.pref (((C.ln X.1).back i)⁻¹*C.pt b.1) = _ from m) base

theorem exits_strict {l : Line O} {q : Int} {da db : Int} {a b : G}
    {R₁ R₂ : List A} (st : Str O a b l q O.d H)
    (rb : l.rev.IsRay b db R₁) (ra : l.rev.IsRay a da R₂) : db < da := by
  obtain ⟨T,w⟩ := st.word
  have bl : l.Block a b q O.d := ⟨_,_,by rw [w,List.append_assoc],Line.end_of st.phase w st.src⟩
  obtain ⟨e,R',re⟩ := l.exists_ray b
  obtain ⟨f,h⟩ := (Line.block_iff ra re st.phase).mp bl
  apply Int.lt_of_not_ge
  intro le
  obtain ⟨P,T',e1,_⟩ := (Line.block_iff rb re st.phase).mpr ⟨by omega,h⟩
  rw [show b⁻¹*b=1 by group,O.pref_one] at e1
  have := congrArg List.length e1
  rw [List.length_append,List.length_append,length_wpow,l.length_V] at this
  have m := Nat.mul_pos O.d_pos l.p_pos
  simp only [List.length_nil] at this
  omega

/-- Here i counts the laps up to ordinary cut 9. Hence i ≤ 14 says
that the origin of this run has moved back by at most five laps. -/
theorem price_five [Ungapped O] (d : O.d = 6) (sep : NoReturn.Separated O)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2 * (v:Int) < x) (y4 : y < 4*v)
    {l : Line O} {q : Int} (rl : l.rev = C.ln X.1) (st : Str O (C.pt a.1) (C.pt b.1) l q 34 H)
    {o : Int} {β : Nat}
    (hb : (β:Int) = s - 2*v + 9*U.length)
    (V : ClockSight X.2 (address X b) w v o β (C.pt a.1*S.ev P))
    (vw : View (C.ln X.1) (C.pt a.1*S.ev P) w β (6*v) D (C.pt b.1))
    (hid : ∀ r : Nat, (r : Int) = x - 2*v - 1 →
      ¬ View (C.ln X.1) (C.pt a.1*S.ev P) w r (6*v) D (C.pt b.1))
    (n : C.Dir X.1) {i : Nat} (pn : (𝕋).p n = U.length)
    (at9 : (𝕋).cut n i = o + s - 2*v + 9*U.length)
    (on : (𝕋).agree (address X b) ((𝕋).e n) (o + s - 2*v + 15*U.length))
    (only : ∀ m, (𝕋).agree (address X b) ((𝕋).e m) (Gates.L 𝕋 Λ m) →
        Gates.L 𝕋 Λ m ≤ o + 5*v → m ≠ n → o+β < (𝕋).σ m)
    (ag : (𝕋).agree (address X b) (address X c) (o + s - 2*v + 15*U.length))
    (ne : value 𝕋 Λ ((C.ln X.1).kap 200) (address X b) ≠ value 𝕋 Λ ((C.ln X.1).kap 200) (address X c)) :
    i ≤ 14 := by
  apply Nat.le_of_not_gt;intro hi
  have l0 := sp.pos;have xl := sp.xl;have xs := sp.xs;have yl := sp.yl
  have i15 := Int.mul_le_mul_of_nonneg_right (show (15:Int) ≤ i by omega) (show 0 ≤ (U.length:Int) by omega)
  unfold Clock.Tree.cut at at9
  rw [pn] at at9
  have early := price_early d sep on (by show (𝕋).a n + 15 * (𝕋).p n ≤ _;rw [pn];omega)
    (t:=o+5*v) (by omega) ag ne (fun m g z h => by have := only m g z h;omega)
  let e := (𝕋).D (address X a)
  have da : Dep (C.ln X.1) (fun _ => C.pt a.1) e := ((address X a).dep X.2).choose_spec
  have db : Dep (C.ln X.1) (fun _ => C.pt b.1) ((𝕋).D (address X b)) := ((address X b).dep X.2).choose_spec
  have order : (𝕋).D (address X b) < e := by
    obtain ⟨i,g⟩ := da
    obtain ⟨j,r⟩ := db
    obtain ⟨Q,z⟩ := g i (Nat.le_refl _)
    obtain ⟨W,y⟩ := r j (Nat.le_refl _)
    rw [←rl] at z y
    exact exits_strict (st.mono (by omega)) y z
  have cm := reverse1 (hX:=X.2) (z:=address X b) d Ungapped.framed Ungapped.lost rfl da order n
    (m:=i+6) (by omega) early (by
      refine down on ?_
      unfold Clock.Tree.cut; rw [pn,Int.natCast_add,Int.add_mul];omega)
  apply hid (x-2*v-1).toNat (by omega)
  refine earlier_view T V vw (by omega) cm (by omega) ?_
  unfold Clock.Tree.cut;rw [pn];omega

end Paths.Scene.Measure.Lap15
