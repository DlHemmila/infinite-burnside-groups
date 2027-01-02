import InfiniteBurnside.Odd.Short.TraceD

/-! The two ends of the extra line see complementary parts of the
same block. The suffix at the back end is eventual, so it can be
used together with any other remote representative. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin SixWindow
attribute [local instance] LapD.leastModel
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b c : G} {w : Int → A} {s e r o t : Int} {v : Nat}
    {U J P D : List A} {z u : C.Dest X}
local notation "T" => tree hX

theorem tail_eventual (often : ∀ i : Nat, ∃ j, i ≤ j ∧ D <:+ ℓ.far j b) :
    TailAt ℓ b D := by
  obtain ⟨p,F,ray⟩ := ℓ.exists_ray b
  obtain ⟨i₀,h⟩ := ray.reads
  obtain ⟨i,large,tail⟩ := often (i₀ + D.length + (-p).toNat)
  obtain ⟨l,e⟩ := h i (by omega)
  rw [e,List.append_assoc] at tail
  have sz : D.length ≤ (sg ℓ.lab (ℓ.pos i) p ++ F).length := by
    rw [List.length_append]
    have := ℓ.pos_le i
    have := length_sg ℓ.lab l
    omega
  have sub : D <:+ sg ℓ.lab (ℓ.pos i) p ++ F := by
    rcases List.suffix_or_suffix_of_suffix tail (show sg ℓ.lab (ℓ.pos i) p ++ F <:+
      ℓ.W ++ (sg ℓ.lab (ℓ.pos i) p ++ F) from ⟨_,rfl⟩) with h | h
    · exact h
    · rw [h.eq_of_length (by have := h.length_le;omega)]
      simp
  refine ⟨i,fun k ik => sub.trans ?_⟩
  obtain ⟨_,v⟩ := h k (by omega)
  rw [v,sg_split ℓ.lab (ℓ.pos_mono ik) l]
  exact ⟨ℓ.W ++ sg ℓ.lab (ℓ.pos k) (ℓ.pos i),by simp only [List.append_assoc]⟩

theorem Common.tailAt {k p : Int} (co : Common ℓ a b k)
    (len : Ends ℓ b (p+D.length)) (word : O.pref (a⁻¹*b) = P ++ D) (le : k ≤ p) :
    TailAt ℓ b D := by
  obtain ⟨i,read⟩ := co
  obtain ⟨j,size⟩ := len
  refine ⟨i+j,fun m ge => ?_⟩
  obtain ⟨Q,Y,f,l,B,h⟩ := read m (by omega)
  have n := size m (by omega)
  rw [f,List.length_append] at n
  obtain ⟨H,e,_⟩ := suffix_cut (h.trans word) (by omega)
  exact ⟨Q++H,by rw [f,e,List.append_assoc]⟩

namespace ShortD
variable {n : C.Dir X}

/-- The b-path cannot follow the back of L past the first lap of M₂.
Every sufficiently distant representative of that back therefore
contains the last lap of M₂ with the entire suffix to b. -/
theorem back_tail (d : O.d = 6) (both : Both7 O.pref O.d U)
    (fix : z.val = fun _ => b)
    (mark : TailAt (C.ln X) b (wpow U O.d ++ D))
    (len : Ends (C.ln X) b (o+((wpow U O.d ++ D).length:Int)))
    (born : (T).b n ≤ o+U.length)
    (front : (T).agree z n.e t) (far : o+U.length < t) :
    TailAt n.val b (U ++ D) := by
  apply tail_eventual
  intro j
  apply Classical.byContradiction
  intro none
  have ag : (T).agree z n.rev.e (o+U.length+1) := by
    change (C.ln X).Agree z.val n.rev.e.val _
    rw [n.e_rev, fix]
    obtain ⟨i₀,showAt⟩ := mark
    obtain ⟨i₁,size⟩ := len
    refine ⟨j, fun k ge => ⟨i₀+i₁, fun i big => ?_⟩⟩
    obtain ⟨H,w₁⟩ := showAt i (by omega)
    have sz := size i (by omega)
    rw [← w₁,List.length_append] at sz
    have word : (C.ln X).far i b = H ++ wpow U O.d ++ D := by
      rw [←w₁,List.append_assoc]
    have fl : Flank U H D ((C.ln X).far i (n.val.back k)) (n.val.far k b) := by
      apply both
      rw [show ((C.ln X).back i)⁻¹ * n.val.back k * ((n.val.back k)⁻¹ * b) =
        ((C.ln X).back i)⁻¹ * b by group]
      exact word
    rcases fl with ⟨x,B,Q,e,eq⟩ | ⟨B,y,Q,_,eq⟩
    · have cut : (C.ln X).far i b = H ++ U ++ [x] ++ (B ++ wpow U 4 ++ D) := by
        rw [word,d,wpow_succ U 5,wpow_succ U 4,e]
        simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [cut,eq,show H ++ U ++ x :: Q = H ++ U ++ [x] ++ Q by simp]
      apply take_same
      rw [List.length_append,List.length_append,List.length_singleton]
      unfold Line.idx
      omega
    · exact False.elim (none ⟨k,ge,Q++[y],by rw [eq];simp⟩)
  have hit := (T).trans _ _ _ _ ((T).symm _ _ _ ((T).mono _ _ _ _ front
    (by omega : o+(U.length:Int)+1 ≤ t))) ag
  have := ((T).birth n _).mp hit
  omega

theorem Trace.limit (f : Slot R w v s e U J)
    (h : Trace hX a b c z u w o s r t (o+s+v+U.length) (e+v-U.length) n) :
    t < o+e+2*v := by
  apply Int.lt_of_not_ge
  intro full
  apply (end_lap f.late f.cur f.power f.stop f.start f.fit).2
  apply Straight.shift (c:=(v:Int)) _ (fun i => by simpa only [Int.one_mul] using f.late.per.add_mul i 1)
  obtain ⟨L,q,cur,onL⟩ := h.carry
  exact ⟨L,q,cur,fun i ge lt => onL i (by omega) (by omega)⟩

theorem Trace.back (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (fix : z.val = fun _ => b)
    (base : O.pref (a⁻¹*b) = P ++ sg w s r ++ D)
    (len : Ends (C.ln X) b (o+r+D.length)) (room : e+v ≤ r)
    (h : Trace hX a b c z u w o s r t (o+s+v+U.length) (e+v-U.length) n)
    (far : o+s+v+U.length < t) :
    TailAt n.val b (U ++ (sg w (e+v) r ++ D)) := by
  have eq := f.stop
  have wd : sg w (s+v) (e+v) = wpow U O.d := by
    rw [show e+v = s+v+↑(O.d * U.length) by omega,sg_eq_seg]
    simpa only [Int.one_mul,f.power] using seg_per f.late.per s 1 (O.d*U.length)
  let Q := sg w (e+v) r ++ D
  have mlen : Ends (C.ln X) b (o+s+v+((wpow U O.d ++ Q).length:Int)) := by
    unfold Q
    rw [List.length_append,List.length_append,length_wpow]
    have := length_sg w room
    rwa [show o+s+v+↑(O.d*U.length+((sg w (e+v) r).length+D.length)) = o+r+D.length by omega]
  refine back_tail (n:=n) (hX:=hX) d (fr _ (R.cur_lap _ f.cur)) fix ?_ mlen h.added.born h.added.front far
  obtain ⟨k,le,co⟩ := h.suffixOn
  apply co.tailAt mlen (P:=P++sg w s (s+v)) _ (by omega)
  rw [base,sg_split w (by omega : s ≤ s+v) (by omega : s+v ≤ r),
    sg_split w (by omega : s+v ≤ e+v) room, wd]
  simp only [Q,List.append_assoc]

end ShortD
end Paths.Scene.Measure
