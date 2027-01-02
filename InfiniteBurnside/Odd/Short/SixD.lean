import InfiniteBurnside.Odd.Short.TranslateD

/-! The six marked copies, including the complement of each mark.
A concrete normal form avoids re-indexing the back ends after reversal. -/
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

def Six (O : Old S) (U J P D : List A) (a b : G) : Prop :=
  O.pref (a⁻¹*b) = P ++ wpow U O.d ++ J ++ wpow U O.d ++ J ++ wpow U O.d ++ J ++
    wpow U O.d ++ J ++ wpow U O.d ++ J ++ wpow U O.d ++ D

def head3 (W J P : List A) := P++W++J++W++J++W
def tail3 (W J D : List A) := W++J++W++J++W++D

theorem Six.reverse (h : Six O U J P D a b) :
    Six O (S.winv U) (S.winv J) (S.winv D) (S.winv P) b a := by
  unfold Six at *
  rw [reflect O a b,h]
  simp only [S.winv_append,S.winv_wpow,List.append_assoc]

theorem sg_six (f : Slot R w v s e U J) :
    sg w s (e+5*v) = M ++ J ++ M ++ J ++ M ++ J ++ M ++ J ++ M ++ J ++ M := by
  have final : sg w s e = M := by rw [f.stop,sg_eq_seg,f.power]
  have five := f.turns 5
  rw [show ((5:Nat):Int) = 5 by rfl] at five
  have := f.stop
  rw [sg_split w (show s ≤ s+5*v by omega) (show s+5*v ≤ e+5*v by omega),
    five,sg_per f.late.per s e 5,final]
  simp only [wpow,List.append_assoc,List.append_nil]

theorem Six.full (f : Slot R w v s e U J) (h : Six O U J P D a b) :
    O.pref (a⁻¹*b) = P ++ sg w s (e+5*v) ++ D := by
  unfold Six at h
  simp only [h,sg_six f,List.append_assoc]

theorem Six.suffix3 [Ungapped O] (f : Slot R w v s e U J) (h : Six O U J P D a b) :
    sg w (e+2*v) (e+5*v) ++ D = J ++ tail3 (M) J D := by
  have k := third f (by omega : e+2*v ≤ e+5*v) (h.full f)
  apply List.append_cancel_left (as:=head3 (M) J P)
  unfold Six at h
  exact k.symm.trans (by simp only [h,head3,tail3,List.append_assoc])

theorem Six.suffix2 [Ungapped O] (f : Slot R w v s e U J) (h : Six O U J P D a b) :
    sg w (e+v) (e+5*v) ++ D = J ++ (M ++ J ++ tail3 (M) J D) := by
  have se := f.stop
  have m : sg w (s+2*v) (e+2*v) = M := by
    rw [sg_per f.late.per s e 2, f.stop,sg_eq_seg,f.power]
  have l := f.len
  have j : sg w (e+v) (s+2*v) = J := by
    rw [show s+2*v=e+(J.length:Int)+1*v by omega,
        show e+v=e+1*v by omega,sg_per f.late.per e (e+J.length) 1,sg_eq_seg,f.gap]
  rw [sg_split w (by omega : e+v ≤ s+2*v) (by omega : s+2*v ≤ e+5*v),
    sg_split w (by omega : s+2*v ≤ e+2*v) (by omega : e+2*v ≤ e+5*v),j,m,
    List.append_assoc,List.append_assoc,h.suffix3 f]
  simp only [List.append_assoc]

theorem Six.cut (fr : Framed O) (cu : R.Cur U) (h : Six O U J P D a b)
    (off : ¬ tail3 (M) J D <:+ O.pref (c⁻¹*b)) :
    ∃ F, O.pref (a⁻¹*c) = P ++ M ++ J ++ M ++ J ++ U ++ F ∧
      ¬ U ++ (J ++ tail3 (M) J D) <:+ O.pref (c⁻¹*b) := by
  have miss : ¬ U ++ (J ++ tail3 (M) J D) <:+ O.pref (c⁻¹*b) :=
    fun yes => off (List.IsSuffix.trans (show tail3 (M) J D <:+ U++(J++tail3 (M) J D)
        from ⟨U++J,by rw [List.append_assoc]⟩) yes)
  have fl : Flank U (P++M++J++M++J) (J++tail3 (M) J D) (O.pref (a⁻¹*c)) (O.pref (c⁻¹*b)) := by
    apply fr _ (R.cur_lap _ cu)
    rw [show a⁻¹*c*(c⁻¹*b) = a⁻¹*b by group]
    unfold Six at h
    simp only [h,tail3,List.append_assoc]
  rcases fl with ⟨x,V,L,_,eq⟩|⟨V,x,L,_,eq⟩
  · exact ⟨x::L,eq,miss⟩
  · exact False.elim (miss ⟨L++[x],by rw [eq];simp⟩)

theorem tail_head {g : G} :
    S.winv P <:+ O.pref (g⁻¹*a) ↔ P <+: O.pref (a⁻¹*g) := by
  constructor
  · rintro ⟨F,r⟩
    exact ⟨S.winv F,by rw [reflect O g a,←r,S.winv_append,S.winv_winv]⟩
  · rintro ⟨F,r⟩
    exact ⟨S.winv F,by rw [reflect O a g,←r,S.winv_append]⟩

/-- (O) forbids two consecutive paths from including the same lap at
the same vertex. This also works for any representatives of a back end. -/
theorem no_return (apart : NoReturn.Separated O) (lap : O.Lap U)
    (ab : O.pref (a⁻¹*b) = P ++ U ++ D) (left : P++U <+: O.pref (a⁻¹*c))
    (right : U++D <:+ O.pref (c⁻¹*b)) : False := by
  obtain ⟨H,h⟩ := left
  obtain ⟨K,k⟩ := right
  apply apart (a:=c) (b:=b) (o:=a) (X:=K) (Q:=D) lap (by rw [List.append_assoc,k]) h.symm
  apply mul_right_cancel (b:=S.ev (U++D))
  rw [mul_assoc,mul_assoc,←S.ev_append,←S.ev_append,k,←List.append_assoc,←ab,O.ev_pref,O.ev_pref]
  group

theorem Six.disjoint (apart : NoReturn.Separated O) (cu : R.Cur U) (h : Six O U J P D a b)
    (left : head3 (M) J P <+: O.pref (a⁻¹*c))
    (right : M ++ J ++ tail3 (M) J D <:+ O.pref (c⁻¹*b)) : False := by
  have wg : M = U ++ wpow U O.e := rfl
  apply no_return (P:=P++M++J++M++J) (D:=wpow U O.e ++ J ++ tail3 (M) J D) (c:=c)
    (a:=a) (b:=b) apart (R.cur_lap _ cu)
  · unfold Six at h
    simp only [h,tail3,wg,List.append_assoc]
  · exact List.IsPrefix.trans ⟨wpow U O.e,by simp only [head3,wg,List.append_assoc]⟩ left
  · simpa only [wg,List.append_assoc] using right

end ShortD
end Paths.Scene.Measure
