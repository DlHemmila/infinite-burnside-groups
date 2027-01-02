import InfiniteBurnside.Odd.Short.PivotD

/-! Resolve the two missing-left cases of Fork.short. Reversal gives
the two missing-right cases. -/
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

variable {Y Z : Observer C} {A₀ B₀ C₀ : Point C} [Ungapped O]
local notation "p₀" => C.pt A₀.val
local notation "p₁" => C.pt B₀.val
local notation "p₂" => C.pt C₀.val

open Tight (dst)
variable [Narrow O] {K : Policy C} {h : Int} {U₀ : Point C}
local notation "p₃" => C.pt U₀.val

theorem absent (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (right : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Z B₀ A₀ C₀ (S.winv D))
    (h : Six O U J P D (p₀) (p₁))
    (off : ¬ P ++ M ++ J ++ U <+: O.pref ((p₀)⁻¹*(p₂))) : False := by
  have r := miss f.flip d fr apart three short.flip right h.reverse
  rw [←tail_head] at r
  have out : ¬ tail3 (M) J D <:+ O.pref ((p₂)⁻¹*(p₁)) := by
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,S.winv_winv,List.append_assoc] using r
  obtain ⟨F,eq,_⟩ := h.cut fr f.cur out
  exact off ⟨wpow U O.e ++ J ++ U ++ F,by
    simp only [eq,show M = U ++ wpow U O.e from rfl,List.append_assoc]⟩

theorem turned (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (right : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Z B₀ A₀ C₀ (S.winv D))
    (base : Six O U J P D (p₀) (p₁))
    (off : ¬ P ++ M ++ J ++ U <+: O.pref ((p₀)⁻¹*(p₃)))
    (big : 46 ≤ h) (turn : (views111 K).Turned h 18 A₀ B₀ Y U₀ C₀)
    (spent : (views111 K).Spent h B₀ A₀ Z C₀) : False := by
  have ne : Y.1 ≠ Z.1 := by
    intro eq
    have yz : Y = Z := Subtype.ext eq
    subst Z
    have := spent.off
    have := turn.finish.off
    omega
  obtain ⟨L,k,H,way,st,bk,fw⟩ := pick_pivot d big turn
  obtain ⟨tail,missed⟩ := base.pivot f fr (way.cur Y.2) bk fw off
  have reverseMiss : ¬ tail3 (wpow (S.winv U) O.d) (S.winv J) (S.winv P) <:+ O.pref ((p₂)⁻¹*(p₀)) := by
    rw [←tail_head] at missed
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,List.append_assoc] using missed
  obtain ⟨m,rm,rc⟩ := edge f.flip d fr apart three short.flip right base.reverse reverseMiss
  have t1 : TailAt m.val (p₀) (S.winv (head3 (M) J P)) := by
    have rb := rm.thin (H:=tail3 (wpow (S.winv U) O.d) (S.winv J) (S.winv P))
      ⟨wpow (S.winv U) O.d ++ S.winv J,rfl⟩
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,List.append_assoc] using rb
  have t2 : TailAt L (p₁) (S.winv (head3 (wpow (S.winv U) O.d) (S.winv J) (S.winv D))) := by
    have lb := tail.thin (H:=tail3 (M) J D) ⟨M++J,rfl⟩
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,S.winv_winv,List.append_assoc] using lb
  have mid : head3 (M) J P <+: O.pref ((p₀)⁻¹*(p₁)) := by
    unfold Six at base
    exact ⟨J++tail3 (M) J D,by simp only [base,head3,tail3,List.append_assoc]⟩
  obtain ⟨_,cl⟩ := pivot_shows (A₀:=A₀) (B₀:=B₀) (C₀:=C₀) (Y:=Y)
    d fr three turn.narrow way st missed mid t1
  obtain ⟨_,cr⟩ := cross d fr three (rc L t2)
  let n : C.Dir Z.1 := ⟨L,Y.1,Y.2,ne,way⟩
  have same : L = m.val := directed_contact (L:=n) («M»:=m) cl cr
  rw [same] at tail
  obtain ⟨i,back⟩ := tail
  obtain ⟨j,ahead⟩ := t1
  exact base.disjoint apart f.cur ((tail_head (g:=m.val.back (i+j))).mp (ahead _ (by omega)))
    (back _ (by omega))

end ShortD
end Paths.Scene.Measure
