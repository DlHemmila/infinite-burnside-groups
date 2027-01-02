import InfiniteBurnside.Odd.Short.SizeD

/-! The address of the six laps must be measured on a → c. Splice at
M₂ to move the origin, then the coordinate change is a translation. -/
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

variable {k : Int} {n : C.Dir X}

theorem switch_ends (lap : O.Lap U)
    (co : Common ℓ a b k) (early : k ≤ E+P.length)
    (len : Ends ℓ b (E+(O.pref (a⁻¹*b)).length))
    (ab : O.pref (a⁻¹*b) = P ++ M ++ B) (ac : O.pref (a⁻¹*c) = P ++ M ++ F) :
    Ends ℓ c (E+(O.pref (a⁻¹*c)).length) := by
  have cut := co.tailAt (D:=M++B) (P:=P) (p:=E+P.length)
    (by rw [ab,List.length_append,List.length_append] at len
        rw [List.length_append]
        rw [show E + ↑P.length + ↑((M).length+B.length) = E + ↑(P.length+(M).length+B.length) by omega]
        exact len)
    (by rw [ab,List.append_assoc]) early
  obtain ⟨i,tail⟩ := cut
  obtain ⟨j,sz⟩ := len
  refine ⟨i+j,fun t ge => ?_⟩
  obtain ⟨W,endB⟩ := tail t (by omega)
  rw [←List.append_assoc] at endB
  have y := ℓ.far_pref t b
  rw [←endB] at y
  have p := O.pref_pref (a⁻¹*c)
  rw [ac] at p
  have mix := Old.Pref.splice lap y p (Nat.le_refl _)
  have link : S.ev (W ++ M) = (ℓ.back t)⁻¹ * a * S.ev (P ++ M) := by
    apply mul_right_cancel (b:=S.ev B)
    rw [←S.ev_append,endB,Line.far,O.ev_pref,mul_assoc _ (S.ev _),←S.ev_append,←ab,O.ev_pref]
    group
  have mixC : ℓ.far t c = W ++ M ++ F := by
    have addr : S.ev (W ++ M ++ F) = (ℓ.back t)⁻¹ * c := by
      rw [S.ev_append,link,mul_assoc _ (S.ev _),←S.ev_append,←ac,O.ev_pref]
      group
    exact (congrArg O.pref addr.symm).trans mix
  have l := sz t (by omega)
  rw [←endB,ab] at l
  rw [mixC,ac]
  simp only [List.length_append] at l ⊢
  omega

theorem measured (fix : u.val = fun _ => c) (n : C.Dir X)
    (hit : (tree hX).agree u n.e ((tree hX).cut n 15))
    (co : Common (C.ln X) a c k) (before : k ≤ (tree hX).a n)
    (len : Ends (C.ln X) c (E+(O.pref (a⁻¹*c)).length)) :
    ∃ P D, O.pref (a⁻¹*c) = P ++ wpow n.1.V 15 ++ D ∧
      n.1.vtx ((n.run hX).q + 15*n.1.p) * S.ev D = c ∧
      E+P.length = (tree hX).a n := by
  obtain ⟨i,ca⟩ := co
  obtain ⟨j,cb⟩ := DecidingD.counted (hX:=hX) fix n (i:=0) (m:=15) hit
  obtain ⟨l,lc⟩ := len
  obtain ⟨P,D,f,ps,post⟩ := ca (i+j+l) (by omega)
  obtain ⟨Q,Y,g,qs,vtx⟩ := cb (i+j+l) (by omega)
  have size := lc (i+j+l) (by omega)
  rw [List.append_assoc] at g
  change (Q.length:Int) = _ + ((tree hX).a n + (0:Int)*(n.1.p:Int) - _) at qs
  obtain ⟨B,_,eq⟩ := prefix_cut (f.symm.trans g) (by omega)
  obtain ⟨W,w'⟩ := post
  rw [eq,←List.append_assoc,←List.append_assoc] at w'
  refine ⟨_,_,w'.symm,vtx,?_⟩
  rw [g,←w'] at size
  simp only [List.length_append] at size ⊢
  omega

/-- The low display on a → c starts strictly after the start of M₂.
The estimate is in letters, with no rounding to a favorable phase. -/
theorem Trace.placed [Ungapped O] (f : Slot R w v s e U J) (room : s+5*v+U.length ≤ r)
    (fix : u.val = fun _ => c) (base : O.pref (a⁻¹*b) = P ++ sg w s r ++ D)
    (len : Ends (C.ln X) b (o+r+D.length))
    (seen : O.pref (a⁻¹*c) = P ++ M ++ J ++ M ++ J ++ U ++ F)
    (tr : Trace hX a b c z u w o s r (o+(s+2*v)+U.length)
        (o+s+v+U.length) (e+v-U.length) n) :
    ∃ Q B, O.pref (a⁻¹*c) = Q ++ wpow n.1.V 15 ++ B ∧
      n.1.vtx ((n.run hX).q + 15*n.1.p) * S.ev B = c ∧
      (P++M++J).length < Q.length ∧ U.length < n.val.V.length := by
  obtain ⟨k,hk,co⟩ := tr.suffixOn
  have := f.fit
  have := f.start
  have l := f.len
  have base3 := third f (by omega) base
  obtain ⟨sz,bd⟩ := tr.dimensions f room
  let offset := o+s-P.length
  have lenB : Ends (C.ln X) b (offset+(O.pref (a⁻¹*b)).length) := by
    rw [base,List.length_append,List.length_append]
    have := length_sg w (show s ≤ r by omega)
    rwa [show offset+↑(P.length+(sg w s r).length+D.length) = o+r+D.length by unfold offset;omega]
  have lenC := switch_ends (P:=P++M++J) (c:=c) (F:=J++U++F) (B:=J++M++(sg w (e+2*v) r ++ D))
    (R.cur_lap _ f.cur) co (by unfold offset;rw [List.length_append,List.length_append];omega)
    lenB (by simp only [base3,List.append_assoc]) (by simp only [seen,List.append_assoc])
  obtain ⟨k',c',lt⟩ := tr.start
  obtain ⟨Q,B,word,addr,atQ⟩ := measured (hX:=hX) fix n tr.added.low c'
    (Int.le_trans (Int.le_of_lt lt) ((tree hX).start n)) lenC
  refine ⟨Q,B,word,addr,?_,by rwa [n.val.length_V]⟩
  unfold offset at atQ
  rw [List.length_append,List.length_append,length_wpow]
  omega

end ShortD
end Paths.Scene.Measure
