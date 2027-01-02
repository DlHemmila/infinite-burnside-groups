import InfiniteBurnside.Odd.Frame.Coin
import InfiniteBurnside.Odd.Step.LightLoss

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # Helpers on words, runs and tiles -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {w : Int → A} {v k m j i l : Nat} {s t : Int}
    {U V W P D Y J : List A} {a b x y : G}

theorem seg_between97 (w : Int → A) (a b : Int) (m n : Nat) (lo : a ≤ b) (hi : b + n ≤ a + m) :
    ∃ P Q, P.length = (b-a).toNat ∧ seg w a m = P ++ (seg w b n ++ Q) := by
  let i := (b-a).toNat
  have g : a + i = b := by unfold i;omega
  have d : i + (n + (m-i-n)) = m := by omega
  have f := seg_add w a i (n + (m-i-n))
  rw [d,g,seg_add] at f
  exact ⟨_,_,length_seg _ _ _,f⟩

theorem lap_no_border97 (R : Ranks O) (h : O.Lap (seg w s k))
    (p : 0 < i) (le : i < k) (c : seg w s i = seg w (s + (k-i:Nat)) i) : False := by
  have left : seg w s k = seg w s i ++ seg w (s+i) (k-i) := by
    rw [←seg_add,Nat.add_sub_of_le (by omega)]
  have right : seg w s k = seg w s (k-i) ++ seg w s i := by
    rw [c,←seg_add,Nat.sub_add_cancel (by omega)]
  exact R.unbordered _ h _ _ _ (seg_ne_nil _ _ p) (seg_ne_nil _ _ (by omega)) left right

theorem nextTurn97 (s : Int) (v : Nat) (h : 0 < v) :
    ∃ j : Int, s ≤ j*v ∧ j*v < s+v := by
  have a := Int.emod_add_mul_ediv (-s) v
  have b := Int.emod_nonneg (-s) (show (v:Int) ≠ 0 by omega)
  have c := Int.emod_lt_of_pos (-s) (show 0 < (v:Int) by omega)
  refine ⟨-((-s)/v),?_⟩
  rw [Int.neg_mul,Int.mul_comm]
  omega

theorem smaller97 (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k)
    (pow : seg w s (k*U.length) = wpow U k) : U.length < v := by
  apply Nat.lt_of_not_ge;intro bad
  obtain ⟨V,l,g,e,h⟩ := late.mark
  obtain ⟨j,lo,hi⟩ := nextTurn97 s v late.v_pos
  have d : V.length < v := by
    have := O.two_le V.length
    have : V ≠ [] := O.lap_ne _ (R.cur_lap _ g)
    have := List.length_pos_iff.mpr this
    omega
  have big := Nat.mul_le_mul_right U.length k2
  obtain ⟨P,T,_,step⟩ := seg_between97 w s (j*v+l) (k*U.length) (O.d*V.length)
    (by omega) (by omega)
  rw [pow,h,←List.append_assoc] at step
  exact R.shorter V U g cur (by omega) _ _ _ step

theorem local_per97 (p : 0 < k) (power : seg w s (k*U.length) = wpow U k) :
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

theorem first_last97 (p : 0 < k) (power : seg w s (k*U.length) = wpow U k) :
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
theorem fitsTurn97 (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k)
    (pow : seg w s (k*U.length) = wpow U k) : k*U.length ≤ v := by
  have hp := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ cur))
  have lt := smaller97 late cur k2 pow
  apply Nat.le_of_not_gt;intro big
  by_cases far : v + U.length ≤ k*U.length
  · have per := late.per.of_perOn (by omega) (local_per97 (by omega) pow) (by omega)
    apply lap_no_border97 (i:=v-U.length) R late.lap (by omega) (by omega)
    have e := seg_per per 0 1 (v-U.length)
    rw [Int.one_mul] at e
    rw [show v-(v-U.length)=U.length by omega,e]
  obtain ⟨head,tail⟩ := first_last97 (by omega) pow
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

structure RoundRun97 (R : Ranks O) (w : Int → A) (v : Nat) (U : List A)
    (k : Nat) (s : Int) : Prop where
  late : Late R w v
  cur : R.Cur U
  pow : seg w s (k*U.length) = wpow U k
  fits : k*U.length ≤ v
  start : -↑U.length < s
  stop : s + ↑(k*U.length) < v + (U.length:Int)

/-- The cut can take less than a period from just one of the two
outer copies. A deeper cut would give a border of the later lap. -/
theorem roundRun (late : Late R w v) (cur : R.Cur U) (k2 : 2 ≤ k)
    (pow : seg w t (k*U.length) = wpow U k) : ∃ s, RoundRun97 R w v U k s := by
  have fit := fitsTurn97 late cur k2 pow
  have hp := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ cur))
  have lt := smaller97 late cur k2 pow
  obtain ⟨j,lo,hi⟩ := nextTurn97 (-t) v late.v_pos
  let s := t + j*v
  have bounds : 0 ≤ s ∧ s < v := by unfold s;omega
  have w' : seg w s (k*U.length) = wpow U k := (seg_per late.per t j _).trans pow
  by_cases right : s+↑(k*U.length) < v+(U.length:Int)
  · exact ⟨s,late,cur,w',fit,by omega,right⟩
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
  exact ⟨s + -(v:Int),late,cur,shifted,fit,by omega,by omega⟩

structure Mounted97 (C : Scene R α) (a b : G) where
  B : Tile O a b
  X : Observer C
  way : C.Way X.1 B.L

theorem mount97 (full : C.Full) (size : O.d ≤ k) (cur : R.Cur U)
    (word : O.pref (a⁻¹*b) = P ++ (wpow U k ++ D)) :
    ∃ f : Mounted97 C a b, f.B.L.V=U ∧ f.B.k=k ∧ f.B.P=P ∧ f.B.T=D := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le size
  have hp := O.pref_pref (a⁻¹*b)
  rw [word,hj,wpow_add,List.append_assoc,←List.append_assoc P] at hp
  obtain ⟨X,L,q,ox,way,ph,n,src⟩ := full _ _ _ cur hp (a*S.ev P)
  exact ⟨⟨⟨L,q,k,P,D,ph,by rw [n,word],src⟩,⟨X,ox⟩,way⟩,n,rfl,rfl,rfl⟩

theorem before_take97 {W' : List A} (p : W <+: V) (q : W' <+: V)
    (o : W.length ≤ W'.length) : W <+: W' := by
  rcases List.prefix_or_prefix_of_prefix p q with h | h
  · exact h
  · rw [h.eq_of_length (by have := h.length_le;omega)];simp

theorem after_take97 {W' : List A} (p : W <:+ V) (q : W' <:+ V)
    (o : W.length ≤ W'.length) : W <:+ W' := by
  rcases List.suffix_or_suffix_of_suffix p q with h | h
  · exact h
  · rw [h.eq_of_length (by have := h.length_le;omega)];simp

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {x y a b c t v z : G} {L N : Line O}
    {k m n p j i : Nat} {r q : Int} {U V J T P F H D : List A}

/-- Fixed suffix tests stabilize on every preferred ray. -/
theorem stable_tail97 (L : Line O) (a : G) (T : List A) :
    ∃ i, ∀ j, i ≤ j → (T <:+ L.far j a ↔ T <:+ L.far i a) := by
  obtain ⟨e,R,h⟩ := L.exists_ray a
  obtain ⟨i,g⟩ := h.reads
  let l := i + T.length + (-e).toNat + 1
  obtain ⟨lo,a₁⟩ := g l (by unfold l;omega)
  have large : T.length < (sg L.lab (L.pos l) e ++ R).length := by
    have := length_sg L.lab lo
    have := L.pos_le l
    rw [List.length_append]
    unfold l at *
    omega
  have cut (J : List A) :
      T <:+ J ++ (sg L.lab (L.pos l) e ++ R) ↔ T <:+ sg L.lab (L.pos l) e ++ R := by
    refine ⟨fun t => ?_,fun t => t.trans (List.suffix_append _ _)⟩
    rcases List.suffix_or_suffix_of_suffix t (List.suffix_append _ _) with v | v
    · exact v
    · have := v.length_le;omega
  refine ⟨l,fun j hj => ?_⟩
  obtain ⟨_,a₂⟩ := g j (by unfold l at *;omega)
  have order : L.pos j ≤ L.pos l := by
    have := Int.mul_le_mul_of_nonneg_right (show (l:Int) ≤ j by omega)
      (show (0:Int) ≤ L.p by omega)
    unfold Line.pos
    omega
  rw [a₁,a₂,sg_split _ order lo,←List.append_assoc L.W,
    List.append_assoc _ _ R,cut,List.append_assoc,cut]

namespace Tile
variable (f : Tile O a b) {s : Nat → G}

theorem home97 (h : O.d ≤ f.k) : f.opens f.L.rev.back f.k := by
  obtain ⟨_,w⟩ := (f.str.mono h).word
  obtain ⟨n,g⟩ := Line.to_end f.phase w f.src f.k
  refine ⟨n,fun j hj => ?_⟩
  obtain ⟨m,h₁,_,_,e⟩ := g j hj
  exact f.less h₁ ⟨f.L.Z,by rw [List.append_assoc,e]⟩

theorem homeR97 (h : O.d ≤ f.k) : f.closes f.L.back f.k := by
  have p := f.flip.home97 h
  change f.flip.opens f.L.rev.rev.back f.k at p
  rw [Line.rev_rev] at p
  exact (f.opens_flip _).mp p

variable {f} {g : Tile O a b}
end Tile

end Paths.Scene.Measure
