import InfiniteBurnside.Odd.Medium.Pair93

/-! One period of maximum size per turn, including every spelling of it. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

theorem fixed_phase {m : Nat} (sp : Spot R w v U m x s y)
    (sp' : Spot R w v V k j t z) (eq : V.length = U.length) (st : s < t) :
    s + U.length ≤ t := by
  apply Int.le_of_not_gt
  intro bad
  let i := (t-s).toNat
  have i0 : 0 < i := by unfold i;omega
  have il : i < U.length := by unfold i;omega
  have ht : s+i=t := by unfold i;omega
  let X := seg w s i
  let Y := seg w t (U.length-i)
  have h : U = X ++ Y := by
    have := (first_last97 (show 0<m by have := sp.size;omega) sp.pow).1
    unfold X Y; rw [←ht,←seg_add,Nat.add_sub_of_le (by omega),this]
  have g : V = Y ++ X := by
    have pref : seg w (t + ↑(U.length-i)) i = X := by
      unfold X
      apply seg_congr
      intro l hl
      have := Nat.mul_le_mul_right U.length sp.size
      have a := sp.xs;have b := sp.yl
      rw [sp.per (s+l) (by omega) (by omega)]
      congr 1;omega
    have hl := (first_last97 (show 0<k by have := sp'.size;omega) sp'.pow).1
    rw [eq] at hl
    unfold Y; rw [←pref,←seg_add,Nat.sub_add_cancel (by omega),hl]
  have hU := R.cur_lap _ sp.cur
  have hV := R.cur_lap _ sp'.cur
  have same := R.one_phase X Y (h ▸ hU) (g ▸ hV)
  exact R.unbordered _ hU X Y Y (seg_ne_nil _ _ i0) (seg_ne_nil _ _ (by omega)) h (h.trans same)

theorem coincidence [Ungapped O] (fr : Framed O) (cov : NoReturn.Covered O)
    (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2 * (v:Int) < x) (y4 : y < 4*v)
    (left : Misled C d X a b c P) (right : Misled C d Z b a c (S.winv D))
    (ir : (r:Int) = s + 10*U.length) (ac : Rch O (C.pt a.1) P w (C.pt c.1) r)
    (sp' : Spot R w v V k j t z) (j2 : 2 * (v:Int) < j) (z4 : z < 4*v)
    (eq : V.length = U.length) : t = s ∧ V = U ∧ k = 15 := by
  have xs := sp.xs;have yl := sp.yl;have f := sp.fits;have p := sp.pos
  have hj := sp'.xs;have hz := sp'.yl; have hf := Nat.mul_le_mul_right V.length sp'.size
  have uy := sp.yu
  rcases Int.lt_trichotomy t s with h|h|h
  · have le := fixed_phase sp' sp eq.symm h
    obtain ⟨_,_,_,w0,st,low,ne⟩ := left
    apply False.elim
    exact one_side_left fr d full mv T sp' j2 z4 w0 st low ne (m:=t.toNat+11*V.length)
      (by omega) (ac.mono (by omega))
  · subst t
    have u := (first_last97 (by decide : 0<15) sp.pow).1
    have e := (first_last97 (show 0<k by have := sp'.size;omega) sp'.pow).1
    rw [eq,u] at e
    refine ⟨rfl,e.symm,?_⟩
    have sz := sp'.size
    by_cases kl : k = 15
    · exact kl
    have h16 := Nat.mul_le_mul_right V.length (show 16 ≤ k by omega)
    exact (sp.right (by have h' := sp'.per (y-U.length) (by omega) (by omega);rwa [eq,Int.sub_add_cancel] at h')).elim
  · have le := fixed_phase sp sp' eq h
    have far : s+14*U.length < t := by
      apply Int.lt_of_not_ge
      intro hl
      apply sp.right
      have h' := sp'.per (y-U.length) (by omega) (by omega)
      rwa [eq,Int.sub_add_cancel] at h'
    exact (second fr cov d full mv T sp x2 y4 left right ir ac sp' j2 z4 eq far).elim

def Unique (R : Ranks O) (w : Int → A) (v : Nat) (U : List A) (s : Int) : Prop :=
  ∀ V t, R.Cur V → V.length = U.length → seg w t (15*V.length) = wpow V 15 →
    ∃ i : Int, t = s + i*v

theorem center {g b : G} (T : Stage R g b P w v D) (pk : Peak R w v V k t) :
    ∃ i j z, Spot R w v V k j (t+i*v) z ∧ 2*(v:Int)<j ∧ z<4*v := by
  obtain ⟨l,h,sp⟩ := pk.spot
  have L := T.late
  have p := cur_pos97 R pk.run.cur
  have fit := pk.run.fits
  have sz := Nat.mul_le_mul_right V.length pk.size
  obtain ⟨i,i1,i2⟩ := nextTurn97 (2 * v + 1 - l) v L.v_pos
  have f := sp.shift L.per i
  refine ⟨i,_,_,f,by omega,?_⟩
  apply Int.lt_of_not_ge
  intro bad
  refine lap_no_border97 (w:=w) (s:=3*v) (k:=v) (i:=v - V.length) R
    (by rw [L.lap_at];exact L.lap) (by omega) (by omega) ?_
  apply seg_congr
  intro j hj
  rw [f.per (3*v+j) (by omega) (by omega)]
  congr 1;omega

private theorem round_eq (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k)
    (pow : seg w t (k*U.length) = wpow U k) : ∃ i : Int, RoundRun97 R w v U k (t+i*v) := by
  have fit := fitsTurn97 late cur k2 pow
  have hp := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ cur))
  have lt := smaller97 late cur k2 pow
  obtain ⟨j,lo,hi⟩ := nextTurn97 (-t) v late.v_pos
  let s := t + j*v
  have bounds : 0 ≤ s ∧ s < v := by unfold s;omega
  have w' : seg w s (k*U.length) = wpow U k := (seg_per late.per t j _).trans pow
  by_cases right : s+↑(k*U.length) < v+(U.length:Int)
  · exact ⟨j,late,cur,w',fit,by omega,right⟩
  have left : (v:Int)-U.length < s := by
    apply Int.lt_of_not_ge;intro early
    apply lap_no_border97 (i:=U.length) R late.lap hp lt
    apply seg_congr
    intro i h
    have g := local_per97 (by omega) w' (↑(v-U.length) + (i:Int)) (by omega) (by omega)
    rw [show ↑(v-U.length)+(i:Int)+U.length=i+(v:Int) by omega,late.per i] at g
    simpa only [Int.zero_add] using g.symm
  have shifted := seg_per late.per s (-1) (k*U.length)
  rw [Int.neg_one_mul,w'] at shifted
  refine ⟨j-1,?_⟩
  rw [Int.sub_mul,Int.one_mul,show t+(j*v-(v:Int)) = s + -(v:Int) by unfold s; omega]
  exact ⟨late,cur,shifted,fit,by omega,by omega⟩

theorem unique [Ungapped O] (fr : Framed O) (cov : NoReturn.Covered O)
    (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2 * (v:Int) < x) (y4 : y < 4*v)
    (left : Misled C d X a b c P) (right : Misled C d Z b a c (S.winv D))
    (ir : (r:Int) = s + 10*U.length) (ac : Rch O (C.pt a.1) P w (C.pt c.1) r) :
    Unique R w v U s := by
  intro V t cv eq h
  let q := fun k => k < 25 ∧ ∃ j, seg w j (k*V.length) = wpow V k
  have step : q 15 := ⟨by decide,t,h⟩
  obtain ⟨k,⟨lt,i,g⟩,high⟩ := bounded_peak97 q (v:=25) (fun k p => Nat.le_of_lt p.1) step
  have hk := high 15 step
  have mm : ∀ t, seg w t ((k+1)*V.length) ≠ wpow V (k+1) := by
    intro t h'
    by_cases n : k+1 = 25
    · rw [n] at h'; exact T.cap _ cv _ h'
    have := high (k+1) ⟨by omega,t,h'⟩
    omega
  have best : Longest R w V.length := by rw [eq];exact sp.longest
  obtain ⟨i',run⟩ := roundRun T.late cv (by omega : 2 ≤ k) g
  obtain ⟨_,_,_,f,l,r'⟩ := center T (show Peak R w v V k i' from ⟨run,hk,lt,mm,best⟩)
  obtain ⟨_,_,rfl⟩ := coincidence fr cov d full mv T sp x2 y4 left right ir ac f l r' eq
  obtain ⟨l₀,r1⟩ := round_eq T.late cv (by decide : 2 ≤ 15) h
  obtain ⟨i,j,z,f,l,r'⟩ := center T (show Peak R w v V 15 (t+l₀*v) from ⟨r1,by decide,by decide,mm,best⟩)
  have e := (coincidence fr cov d full mv T sp x2 y4 left right ir ac f l r' eq).1
  refine ⟨-(l₀+i), ?_⟩
  rw [Int.neg_mul,Int.add_mul];omega
end Paths.Scene.Measure.Lap15
