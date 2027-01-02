import InfiniteBurnside.Odd.Medium.Suffix93

/-!
The occurrence of U in the middle, together with its preceding and
following translates. All three coordinates refer to the same strip.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e t : G} {U L M N P D I K Q H : List A} {R : Ranks O}
  {n : Line O} {w : Int → A} {x s z : Int} {v : Nat}

/-- The unaltered prefix up to the run at position i. -/
def lead (P : List A) (w : Int → A) (i : Int) : List A := P ++ sg w 0 i
def enters (O : Old S) (a t : G) (P : List A) (w : Int → A) (i : Int) (U : List A) (k : Nat) : Prop :=
  lead P w i ++ wpow U k <+: O.pref (a⁻¹*t)

theorem inside (sp : Spot R w v U 15 x s z) (lo : 0 ≤ s) {k m : Nat}
    (mk : (m:Int) = s + (k: Int) * U.length) (sm : k ≤ 15) :
    lead P w s ++ wpow U k = P ++ seg w 0 m := by
  have h := sp.part (i:=0) (j:=k) (by omega)
  simp only [Nat.zero_mul,Int.natCast_zero,Int.add_zero] at h
  rw [lead, ←h, List.append_assoc, seg_eq_sg, ←sg_split w lo (by omega : s ≤ s + ((k*U.length:Nat):Int)),seg_eq_sg]
  congr 2; omega

theorem goes (sp : Spot R w v U 15 x s z) (lo : 0 ≤ s) {k m : Nat}
    (mk : (m:Int) = s + (k: Int) * U.length) (sm : k ≤ 15) :
    enters O a t P w s U k ↔ Rch O a P w t m := by
  rw [enters,inside sp lo mk sm,rch_front]

theorem off16 (sp : Spot R w v U 15 x s z) (lo : 0 ≤ s)
    {i : Nat} (hi : s + 16 * U.length ≤ i) (r : Rch O a P w c i) :
    ¬ enters O a c P w s U 16 := by
  have yl := sp.yl; have yu := sp.yu; have p := sp.pos
  obtain ⟨m,hm⟩ : ∃ m : Nat, (m:Int) = s + 16 * U.length := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  intro hit
  obtain ⟨E,e⟩ := hit
  obtain ⟨J,g⟩ := r.mono (show m ≤ i by omega)
  have seg16 : seg w s (16*U.length) = wpow U 16 := by
    have part : seg w 0 m = sg w 0 s ++ seg w s (16*U.length) := by
      rw [seg_eq_sg, seg_eq_sg, ←sg_split w lo (by omega : s ≤ s+((16*U.length:Nat):Int))]
      congr 1;omega
    rw [lead,g,part] at e
    simp only [List.append_assoc] at e
    exact (List.append_inj (List.append_cancel_left (List.append_cancel_left e)) (by rw [length_wpow,length_seg])).1.symm
  have eq : seg w s (15*U.length) = seg w (s+U.length) (15*U.length) := by
    have h := seg16
    rw [show (16:Nat) = 1+15 by decide,Nat.add_mul,Nat.one_mul,seg_add,wpow_add] at h
    rw [sp.pow, (List.append_inj h (by rw [length_seg,length_wpow,Nat.one_mul])).2]
  have g := seg_get eq (x:=z-s-U.length) (by omega) (by omega)
  rw [show s+(z-s-U.length)=z-U.length by omega,show s+U.length+(z-s-U.length)=z by omega] at g
  exact sp.right g

theorem three_copies (T : Stage R a b P w v D) (sp : Spot R w v U 15 x s z)
    (x2 : 2*(v:Int) < x) (z4 : z < 4*v) :
    ∃ M I,
      lead P w s = lead P w (s-v) ++ wpow U 15 ++ M ∧
      O.pref (a⁻¹*b) = lead P w s ++ wpow U 15 ++ M ++ wpow U 15 ++ I ∧
      S.winv (lead (S.winv D) (rv S.bar w) (-(s+15*U.length)+5*v)) = I := by
  have xl := sp.xs; have yl := sp.yl; have f := sp.fits
  let t : Int := s + 15*U.length
  have e : sg w s t = wpow U 15 := by
    rw [show t = s + ((15*U.length:Nat):Int) by unfold t;omega, sg_eq_seg];exact sp.pow
  have l : v ≤ s := by omega
  have i : s ≤ t := by unfold t;omega
  have j : t ≤ s+v := by unfold t;omega
  have h : t+v ≤ 6*v := by unfold t;omega
  have per := T.late.per
  have eq : sg w (s-v) (t-v) = wpow U 15 := by
    rw [show s-(v:Int) = s + -1*v by omega,show t-(v:Int) = t + -1*v by omega,sg_per per,e]
  have eq' : sg w (s+v) (t+v) = wpow U 15 := by
    rw [show s+(v:Int) = s+1*v by omega,show t+(v:Int) = t+1*v by omega,sg_per per,e]
  let M := sg w t (s+v)
  have bridge : sg w (t-v) s = M := by
    unfold M
    rw [show t-(v:Int)=t+ -1*v by omega,show s = (s+v)+ -1*v by omega]
    rw [sg_per per]; congr 1; omega
  refine ⟨M, sg w (t+v) (6*v) ++ D, ?_, ?_, ?_⟩
  · rw [lead,lead,←eq,←bridge, List.append_assoc P,←sg_split w (by omega : 0 ≤ s-v) (by omega : s-v ≤ t-v),
        List.append_assoc, ←sg_split w (by omega : 0 ≤ t-v) (by omega : t-v ≤ s)]
  · have base : O.pref (a⁻¹*b) = P ++ sg w 0 (6*v) ++ D := by
      rw [T.base,seg_eq_sg,show 0+((6*v:Nat):Int) = 6*(v:Int) by omega,List.append_assoc]
    rw [base,sg_split w (by omega : 0 ≤ s) (by omega : s ≤ 6*v),
      sg_split w i (by omega : t ≤ 6*v), sg_split w j (by omega : s+v ≤ 6*v),
      sg_split w (by omega : s+v ≤ t+v) h,eq',e,lead]
    simp only [M,List.append_assoc]
  · rw [lead, S.winv_append, S.winv_winv, sg_rv, S.winv_winv]
    rw [show -(-(s+15*(U.length:Int))+5*v) = t+v+ -6*v by unfold t;omega,
        show -(0:Int) = 6*(v:Int)+ -6*v by omega, sg_per per]

/-- The geometric consequence of the high left exit. Every point entering
Q through 20 laps from the right must pass lap 11 of C but cannot reach
lap 25. This quantifies over group points, so it also applies far out
on a line. -/
def Barrier (O : Old S) (a b : G) (P D : List A) (w : Int → A) (v : Nat) (s : Int) (U : List A) : Prop :=
  ∀ t : G, enters O b t (S.winv D) (rv S.bar w) (-(s+15*U.length)+5*v) (S.winv U) 20 →
    enters O a t P w s U 11 ∧ ¬ enters O a t P w s U 25

theorem barrier_of_high [Ungapped O] (d : O.d = 6) (cov : NoReturn.Covered O)
    (T : Stage R a b P w v D) (sp : Spot R w v U 15 x s z)
    (x2 : 2*(v:Int) < x) (z4 : z < 4*v)
    (hit : enters O a c P w s U 10) (miss : ¬ enters O a c P w s U 11)
    (cn : R.Cur n.V) {H : List A} {q : Int}
    (st : Str O a c n q 15 H) (dep : ¬ H ++ wpow n.V 6 <+: O.pref (a⁻¹*b))
    (high : ∀ j₀ : Nat, ∃ j, j₀ ≤ j ∧ enters O a (n.back j) P w (s-v) U 20) :
    Barrier O a b P D w v s U := by
  obtain ⟨M,I,rp,ab,rb⟩ := three_copies T sp x2 z4
  have xl := sp.xs; have yl := sp.yl; have f := sp.fits
  obtain ⟨i,hi⟩ : ∃ i : Nat, (i:Int) = s + 10 * U.length := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  have ac := (goes sp (by omega) (k:=10) (by omega : (i:Int) = _) (by decide)).mp hit
  have pre := (goes sp (by omega) (k:=10) (by omega : (i:Int) = _) (by decide)).mpr (T.reach.mono (by omega))
  obtain ⟨N,wc⟩ := hit
  obtain ⟨l,h⟩ := back_misses d sp.cur cn sp.seven wc.symm pre miss st dep
  obtain ⟨j,jl,high⟩ := high l
  obtain ⟨E,we⟩ := high
  have no16 : ¬ enters O a c P w (s-v) U 16 := by
    have first := sp.shift T.late.per (-1)
    rw [show s + -1*(v:Int)=s-v by omega] at first
    exact off16 first (by omega) (by omega) ac
  rw [rp] at ab wc
  intro t htb
  obtain ⟨K,hK⟩ := htb
  have tb : O.pref (t⁻¹*b) = S.winv K ++ wpow U 20 ++ I := by
    rw [reflect O b t, ←hK, S.winv_append, S.winv_append, S.winv_wpow, S.winv_winv,rb,List.append_assoc]
  unfold enters
  rw [rp]
  exact translated_test R d cov sp.cur ab wc.symm we.symm no16 (h j jl) tb

end Paths.Scene.Measure.Lap15
