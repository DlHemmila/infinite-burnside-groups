import InfiniteBurnside.Odd.Short.PairD
import InfiniteBurnside.Odd.Step.ReduceReal

/-! A short way for (5.3), 2. Cut a → T⁺ at T⁻, using representatives
chosen in that order. This avoids estimating the distance from b to c on T.
Both fixed collars are explicitly excluded. -/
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
namespace ShortD
variable {B X₀ Q F H : List A} {q E : Int}
local notation "M" => wpow U O.d

theorem on_reverse (h : OnLine R B) : OnLine R (S.winv B) := by
  obtain ⟨L,p,cur,eq⟩ := h
  refine ⟨L.rev,-p-B.length,by rw [Line.rev_V];exact R.cur_inv _ cur,?_⟩
  change seg (rv S.bar L.lab) _ _ = _
  rw [S.length_winv,seg_rv,show -(-p-B.length)-B.length=p by omega,eq]

theorem long_ray (L : Line O) (a : G) (lo m : Nat) :
    ∃ j, lo ≤ j ∧ m ≤ (O.pref (a⁻¹*L.rev.back j)).length := by
  obtain ⟨e,F,h⟩ := L.rev.exists_ray a
  obtain ⟨i,reads⟩ := h.reads
  let j := lo+i+m+(-e).toNat
  obtain ⟨le,w⟩ := reads j (by unfold j;omega)
  refine ⟨j,by unfold j;omega,?_⟩
  rw [reflect O, S.length_winv]
  change m ≤ (L.rev.far j a).length
  rw [w,List.length_append,List.length_append]
  have := length_sg L.rev.lab le
  have := L.rev.pos_le j
  unfold j at *
  omega

/-- An intermediate word occurring between the two fixed collars
of a remote line occurs on its periodic sequence. -/
theorem interior (cur : R.Cur ℓ.V) {i j : Nat} (big : O.d ≤ i+j)
    (eq : ℓ.far i (ℓ.rev.back j) = Q ++ B ++ F)
    (hi : ℓ.Z.length ≤ F.length) (lo : ℓ.W.length + B.length + F.length ≤ i) :
    OnLine R B := by
  obtain ⟨pos,h⟩ := ℓ.far_end big
  have t := congrArg List.length (eq.symm.trans h)
  simp only [List.length_append] at t
  have := length_sg ℓ.lab pos
  have := ℓ.pos_le i
  have := ℓ.pos_le j
  exact fragment cur (by omega) (eq.symm.trans h) (by omega) pos

/-- If the negative end misses the first lap of M₂, the positive
end cannot reach the end of M₃. The proof is independent of prices. -/
theorem axis_miss (f : Slot R w v s e U J) (fr : Framed O) (cur : R.Cur ℓ.V)
    (back : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ¬ P ++ M ++ J ++ U <+: O.pref (a⁻¹*ℓ.back i))
    (front : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → head3 (M) J P <+: O.pref (a⁻¹*ℓ.rev.back j)) :
    False := by
  obtain ⟨i₀,ban⟩ := back
  obtain ⟨j₀,saw⟩ := front
  obtain ⟨j,ge,sz⟩ := long_ray ℓ a j₀ ((head3 (M) J P).length+ℓ.Z.length)
  obtain ⟨D,w⟩ := saw j ge
  rw [← w,List.length_append] at sz
  have hi : ℓ.Z.length ≤ D.length := by omega
  let i := i₀ + O.d + ℓ.W.length + (U++J++M).length + D.length
  have fl : Flank U (P++M++J) (J++M++D) (O.pref (a⁻¹*ℓ.back i))
      (ℓ.far i (ℓ.rev.back j)) := by
    apply fr _ (R.cur_lap _ f.cur)
    rw [show a⁻¹ * ℓ.back i * ((ℓ.back i)⁻¹ * ℓ.rev.back j) = a⁻¹ * ℓ.rev.back j by group,←w]
    simp only [head3,List.append_assoc]
  rcases fl with ⟨x,Y,W,_,eq⟩|⟨Y,x,W,_,eq⟩
  · exact ban i (by unfold i;omega) ⟨x::W,eq.symm⟩
  · have onWord : OnLine R (U++J++M) := by
      apply interior (Q:=W++[x]) (i:=i) (j:=j) cur (by unfold i;omega) _ hi (by unfold i;omega)
      simp only [eq,List.append_assoc,List.cons_append,List.nil_append]
    apply f.flip.right_barrier
    simpa only [S.winv_append,S.winv_wpow,List.append_assoc] using on_reverse onWord

/-- Cutting at M₂ gives a suffix on every indicated back end. -/
theorem Six.remote (fr : Framed O) (cu : R.Cur U) (h : Six O U J P D a b)
    (back : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ¬ P ++ M ++ J ++ U <+: O.pref (a⁻¹*ℓ.back i)) :
    TailAt ℓ b (M ++ J ++ tail3 (M) J D) := by
  obtain ⟨i₀,ban⟩ := back
  refine ⟨i₀,fun i ge => ?_⟩
  have fl : Flank U (P++M++J) (J++(M++J++tail3 (M) J D))
      (O.pref (a⁻¹*ℓ.back i)) (ℓ.far i b) := by
    apply fr _ (R.cur_lap _ cu)
    rw [show a⁻¹ * ℓ.back i * ((ℓ.back i)⁻¹ * b) = a⁻¹ * b by group]
    unfold Six at h
    simp only [h,tail3,List.append_assoc]
  rcases fl with ⟨x,Y,W,_,eq⟩|⟨Y,x,W,_,eq⟩
  · exact False.elim (ban i ge ⟨x::W,eq.symm⟩)
  · exact ⟨W++[x]++U++J,by simp only [eq,List.append_assoc,List.cons_append,List.nil_append]⟩

theorem Six.pivot (f : Slot R w v s e U J) (fr : Framed O) (cur : R.Cur ℓ.V)
    {x : G} (h : Six O U J P D a b)
    (back : LikeEnd O ℓ.rev a b x) (front : LikeEnd O ℓ a b c)
    (off : ¬ P ++ M ++ J ++ U <+: O.pref (a⁻¹*x)) :
    TailAt ℓ b (M ++ J ++ tail3 (M) J D) ∧ ¬ head3 (M) J P <+: O.pref (a⁻¹*c) := by
  obtain ⟨i₀,hx⟩ := back
  obtain ⟨j₀,hc⟩ := front
  rw [Line.rev_rev] at hx
  have first : P++M++J++U <+: O.pref (a⁻¹*b) := by
    unfold Six at h
    exact ⟨wpow U O.e++J++M++J++tail3 (M) J D,by
      simp only [h,show M = U ++ wpow U O.e from rfl,tail3,List.append_assoc]⟩
  have full : head3 (M) J P <+: O.pref (a⁻¹*b) := by
    unfold Six at h
    exact ⟨J++tail3 (M) J D,by simp only [h,head3,tail3,List.append_assoc]⟩
  have avoid : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ¬ P ++ M ++ J ++ U <+: O.pref (a⁻¹*ℓ.back i) :=
    ⟨i₀,fun i ge h => off (((hx i ge).1 _ first).mpr h)⟩
  exact ⟨h.remote fr f.cur avoid,fun hit => axis_miss f fr cur avoid
    ⟨j₀,fun j ge => ((hc j ge).1 _ full).mp hit⟩⟩

end ShortD
end Paths.Scene.Measure
