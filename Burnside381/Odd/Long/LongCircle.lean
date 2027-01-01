import Burnside381.Odd.Step.Pieces

/-! Long runs, B1: a power of a current lap covers at most one turn of the later circle, and each run of
26 laps lies in a maximal one. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {w : Int → A} {v k m j i l : Nat} {s t : Int}
    {U V W P D Y J : List A} {a b x y : G}

theorem seg_between (w : Int → A) (a b : Int) (m n : Nat) (lo : a ≤ b) (hi : b + n ≤ a + m) :
    ∃ P Q, P.length = (b-a).toNat ∧ seg w a m = P ++ (seg w b n ++ Q) := by
  let i := (b-a).toNat
  have g : a + i = b := by unfold i;omega
  have d : i + (n + (m-i-n)) = m := by omega
  have f := seg_add w a i (n + (m-i-n))
  rw [d,g,seg_add] at f
  exact ⟨_,_,length_seg _ _ _,f⟩

theorem lap_no_border (R : Ranks O) (h : O.Lap (seg w s k))
    (p : 0 < i) (le : i < k) (c : seg w s i = seg w (s + (k-i:Nat)) i) : False := by
  have left : seg w s k = seg w s i ++ seg w (s+i) (k-i) := by
    rw [←seg_add,Nat.add_sub_of_le (by omega)]
  have right : seg w s k = seg w s (k-i) ++ seg w s i := by
    rw [c,←seg_add,Nat.sub_add_cancel (by omega)]
  exact R.unbordered _ h _ _ _ (seg_ne_nil _ _ p) (seg_ne_nil _ _ (by omega)) left right

theorem nextTurn (s : Int) (v : Nat) (h : 0 < v) :
    ∃ j : Int, s ≤ j*v ∧ j*v < s+v := by
  have a := Int.emod_add_mul_ediv (-s) v
  have b := Int.emod_nonneg (-s) (show (v:Int) ≠ 0 by omega)
  have c := Int.emod_lt_of_pos (-s) (show 0 < (v:Int) by omega)
  refine ⟨-((-s)/v),?_⟩
  rw [Int.neg_mul,Int.mul_comm]
  omega

theorem smaller (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k)
    (pow : seg w s (k*U.length) = wpow U k) : U.length < v := by
  apply Nat.lt_of_not_ge;intro bad
  obtain ⟨V,l,g,e,h⟩ := late.mark
  obtain ⟨j,lo,hi⟩ := nextTurn s v late.v_pos
  have d : V.length < v := by
    have := O.two_le V.length
    have : V ≠ [] := O.lap_ne _ (R.cur_lap _ g)
    have := List.length_pos_iff.mpr this
    omega
  have big := Nat.mul_le_mul_right U.length k2
  obtain ⟨P,T,_,step⟩ := seg_between w s (j*v+l) (k*U.length) (O.d*V.length)
    (by omega) (by omega)
  rw [pow,h,←List.append_assoc] at step
  exact R.shorter V U g cur (by omega) _ _ _ step

theorem local_per (p : 0 < k) (power : seg w s (k*U.length) = wpow U k) :
    Words.PerOn w U.length s (s+↑(k*U.length)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have f := power
  rw [Nat.succ_mul,Nat.add_comm,seg_add,wpow_succ] at f
  rw [Nat.succ_mul,seg_add,wpow_succ'] at power
  have eq : seg w s (n*U.length) = seg w (s+U.length) (n*U.length) :=
    (List.append_inj power (by rw [length_seg,length_wpow])).1.trans
      (List.append_inj f (length_seg _ _ _)).2.symm
  intro i lo hi
  rw [Nat.succ_mul] at hi
  have a := seg_get eq (x:=i-s) (by omega) (by omega)
  rwa [show s+(i-s)=i by omega,show s+U.length+(i-s)=i+U.length by omega] at a

theorem first_last (p : 0 < k) (power : seg w s (k*U.length) = wpow U k) :
    seg w s U.length = U ∧ seg w (s+↑(k*U.length)-U.length) U.length = U := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have f := power
  rw [Nat.succ_mul,Nat.add_comm,seg_add,wpow_succ] at f
  rw [Nat.succ_mul,seg_add,wpow_succ'] at power
  rw [Nat.succ_mul,show s+↑(n*U.length+U.length)-U.length=s+↑(n*U.length) by omega]
  exact ⟨(List.append_inj f (length_seg _ _ _)).1,
    (List.append_inj power (by rw [length_seg,length_wpow])).2⟩

/-- An unbordered current power cannot cover more than one turn
on the later circle, even if the prescribed cut bisects that power. -/
theorem fitsTurn (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k)
    (pow : seg w s (k*U.length) = wpow U k) : k*U.length ≤ v := by
  have hp := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ cur))
  have lt := smaller late cur k2 pow
  apply Nat.le_of_not_gt;intro big
  by_cases far : v + U.length ≤ k*U.length
  · have per := late.per.of_perOn (by omega) (local_per (by omega) pow) (by omega)
    apply lap_no_border (i:=v-U.length) R late.lap (by omega) (by omega)
    have e := seg_per per 0 1 (v-U.length)
    rw [Int.one_mul] at e
    rw [show v-(v-U.length)=U.length by omega,e]
  obtain ⟨head,tail⟩ := first_last (by omega) pow
  let j := k*U.length-v
  let t := s+↑(k*U.length)-U.length
  have g : U = seg w t (U.length-j) ++ seg w s j := by
    have e := seg_per late.per s 1 j
    rw [Int.one_mul] at e
    rw [←e,show s+v = t+↑(U.length-j) by unfold t j;omega,
      ←seg_add,Nat.sub_add_cancel (by unfold j;omega)]
    exact tail.symm
  have f : U = seg w s j ++ seg w (s+j) (U.length-j) := by
    rw [←seg_add,Nat.add_sub_of_le (by unfold j;omega)]
    exact head.symm
  exact R.unbordered _ (R.cur_lap _ cur) _ _ _ (seg_ne_nil _ _ (by unfold j;omega))
    (seg_ne_nil _ _ (by unfold j;omega)) f g

structure RoundRun (R : Ranks O) (w : Int → A) (v : Nat) (U : List A)
    (k : Nat) (s : Int) : Prop where
  late : Late R w v
  cur : R.Cur U
  pow : seg w s (k*U.length) = wpow U k
  fits : k*U.length ≤ v
  start : -↑U.length < s
  stop : s + ↑(k*U.length) < v + (U.length:Int)

namespace RoundRun
variable (r : RoundRun R w v U k s)
include r

theorem copies (i : Nat) :
    seg w (s+i*v) (k*U.length) = wpow U k := (seg_per r.late.per s i _).trans r.pow

end RoundRun
theorem cur_pos (R : Ranks O) (c : R.Cur U) : 0 < U.length :=
  List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ c))

theorem bounded_peak {k : Nat} (P : Nat → Prop) (bound : ∀ k, P k → k ≤ v)
    (start : P k) : ∃ j, P j ∧ ∀ m, P m → m ≤ j := by
  by_cases all : ∀ m, P m → m ≤ k
  · exact ⟨k,start,all⟩
  have : ∃ m, P m ∧ k < m := by
    apply Classical.byContradiction
    exact fun n => all fun m p => Nat.le_of_not_lt (fun lt => n ⟨m,p,lt⟩)
  obtain ⟨m,p,ge⟩ := this
  have := bound m p
  exact bounded_peak P bound p
termination_by v-k

theorem roundRunAt (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k) {t : Int}
    (pow : seg w t (k*U.length) = wpow U k) : ∃ (s : Int) (q : Int), RoundRun R w v U k s ∧ s = t + q * v := by
  have fit := fitsTurn late cur k2 pow
  have hp := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ cur))
  have lt := smaller late cur k2 pow
  obtain ⟨j, lo, hi⟩ := nextTurn (-t) v late.v_pos
  obtain ⟨s, hs⟩ : ∃ s, s = t + j*v := ⟨_, rfl⟩
  have bounds : 0 ≤ s ∧ s < v := by omega
  have w' : seg w s (k*U.length) = wpow U k := by rw [hs]; exact (seg_per late.per t j _).trans pow
  by_cases right : s+((k*U.length : Nat) : Int) < v+(U.length:Int)
  · exact ⟨s, j, ⟨late, cur, w', fit, by omega, right⟩, hs⟩
  have left : (v:Int)-U.length < s := by
    apply Int.lt_of_not_ge; intro early
    apply lap_no_border (i:=U.length) R late.lap hp lt
    apply seg_congr
    intro i h
    have g := local_per (by omega) w' (((v-U.length : Nat) : Int) + (i:Int)) (by omega) (by omega)
    rw [show ((v-U.length : Nat) : Int)+(i:Int)+U.length=i+(v:Int) by omega, late.per i] at g
    simpa only [Int.zero_add] using g.symm
  have shifted := seg_per late.per s (-1) (k*U.length)
  rw [Int.neg_one_mul, w'] at shifted
  exact ⟨s + -(v:Int), j - 1, ⟨late, cur, shifted, fit, by omega, by omega⟩, by rw [Int.sub_mul]; omega⟩

/-- A run of at least 26 laps that cannot be made longer by a lap on either side. -/
structure LongRun (R : Ranks O) (w : Int → A) (v : Nat) (U : List A) (k : Nat) (s : Int) : Prop where
  run : RoundRun R w v U k s
  size : 26 ≤ k
  left : seg w (s - U.length) U.length ≠ U
  right : seg w (s + ((k * U.length : Nat) : Int)) U.length ≠ U

/-- Each occurrence of 26 laps lies in a maximal run, up to a shift by whole copies. -/
theorem exists_long (late : Late R w v) (cur : R.Cur U) {k₀ : Nat} (k26 : 26 ≤ k₀) {t : Int}
    (pow : seg w t (k₀*U.length) = wpow U k₀) :
    ∃ (k x : Nat) (s q : Int), LongRun R w v U k s ∧ x + k₀ ≤ k ∧ s = t - ((x * U.length : Nat) : Int) + q * v := by
  let Q : Nat → Prop := fun n => ∃ x, x + k₀ ≤ n ∧ seg w (t - ((x * U.length : Nat) : Int)) (n * U.length) = wpow U n
  have U0 := cur_pos R cur
  have bound : ∀ n, Q n → n ≤ v := by
    rintro n ⟨x, le, h⟩
    have := fitsTurn late cur (by omega : 2 ≤ n) h
    have : n ≤ n * U.length := Nat.le_mul_of_pos_right n U0
    omega
  obtain ⟨k, ⟨x, le, h⟩, best⟩ := bounded_peak (v := v) (k := k₀) Q bound ⟨0, by omega, by
    rw [Nat.zero_mul]; simpa using pow⟩
  obtain ⟨s, q, r, hs⟩ := roundRunAt late cur (by omega) h
  have shift : ∀ (y : Int) (l : Nat), seg w (y + q * v) l = seg w y l := fun y l => seg_per late.per y q l
  refine ⟨k, x, s, q, ⟨r, by omega, ?_, ?_⟩, le, hs⟩
  · intro bad
    have := best (k + 1) ⟨x + 1, by omega, by
      rw [show (k + 1) * U.length = U.length + k * U.length by rw [Nat.succ_mul]; omega, seg_add, Nat.add_comm k 1, wpow_add]
      have e1 : t - (((x + 1) * U.length : Nat) : Int) = (s - U.length) - q * v := by rw [Nat.succ_mul, hs]; omega
      have e2 : t - (((x + 1) * U.length : Nat) : Int) + (U.length : Int) = t - ((x * U.length : Nat) : Int) := by rw [Nat.succ_mul]; omega
      rw [e2, h]
      congr 1
      have := shift (t - (((x + 1) * U.length : Nat) : Int)) U.length
      rw [← this, e1, show s - (U.length : Int) - q * v + q * v = s - U.length by omega, bad]
      simp [wpow]⟩
    omega
  · intro bad
    have := best (k + 1) ⟨x, by omega, by
      rw [show (k + 1) * U.length = k * U.length + U.length by rw [Nat.succ_mul], seg_add, wpow_add, h]
      congr 1
      have := shift (t - ((x * U.length : Nat) : Int) + ((k * U.length : Nat) : Int)) U.length
      rw [← this, show t - ((x * U.length : Nat) : Int) + ((k * U.length : Nat) : Int) + q * v = s + ((k * U.length : Nat) : Int) by omega, bad]
      simp [wpow]⟩
    omega

end Paths.Scene.Measure
