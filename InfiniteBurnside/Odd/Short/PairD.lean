import InfiniteBurnside.Odd.Short.SixD

/-! (5.2) in a scene. The two marks used at opposite ends have the
same letters and address after reversal. -/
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

def Edge (O : Old S) (U J P D : List A) (L : Line O) (a b c : G) : Prop :=
  TailAt L b (wpow U O.d ++ J ++ tail3 (wpow U O.d) J D) ∧
  ∀ N : Line O, TailAt N a (S.winv (head3 (wpow U O.d) J P)) → Crossing L N a c

theorem miss (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (face : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Y A₀ B₀ C₀ P)
    (h : Six O U J P D (p₀) (p₁)) :
    ¬ head3 (M) J P <+: O.pref ((p₀)⁻¹*(p₂)) := by
  apply no_third f d fr apart three short face (h.full f)
  have := f.stop
  rw [d] at this
  omega

theorem edge (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (face : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Y A₀ B₀ C₀ P)
    (h : Six O U J P D (p₀) (p₁))
    (off : ¬ tail3 (M) J D <:+ O.pref ((p₂)⁻¹*(p₁))) :
    ∃ n : C.Dir Y.1, Edge O U J P D n.val (p₀) (p₁) (p₂) := by
  have room : s+5*v+U.length ≤ e+5*v := by have := f.stop; rw [d] at this;omega
  obtain ⟨F,seen,last⟩ := h.cut fr f.cur off
  rw [←h.suffix3 f] at last
  obtain ⟨o,n,len,tr,back⟩ := first_third f d fr apart three short face (h.full f) room seen last
  rw [h.suffix2 f] at back
  refine ⟨n,back.thin ⟨U++J,by simp only [List.append_assoc]⟩,?_⟩
  intro N tail
  obtain ⟨Q,W,word,addr,afterM,lt⟩ := tr.placed f room rfl (h.full f) len seen
  apply shell (H:=P++M++J) (J:=J) (D:=J++M++J++M++D)
    (b:=p₁) d fr n.cur f.cur lt _ _ _ _ (Nat.le_of_lt afterM) (n.run Y.2).q_phase word addr
  · unfold Six at h
    simp only [h,List.append_assoc]
  · simpa only [head3,List.append_assoc] using miss f d fr apart three short face h
  · simpa only [tail3,List.append_assoc] using off
  · obtain ⟨i₀,head⟩ := tail
    refine ⟨i₀,fun i ge => ?_⟩
    have h₀ := (tail_head (P:=head3 (M) J P) (a:=p₀) (g:=N.back i)).mp (head i ge)
    simpa only [head3,List.append_assoc] using h₀

theorem cross {L N : Line O} (d : O.d = 6) (fr : Framed O) (three : Lost3 O)
    (cont : Crossing L N a c) :
    ∃ q, Line.Shows N.back L q O.d c := by
  obtain ⟨q,m,Q,F,sz,ph,showing,vtx,cap⟩ := cont
  have law := fr _ L.lapV
  rw [d] at law
  exact ⟨_,crossMark d law (three _ L.lapV ⟨_,_,L.crossV⟩) sz ph showing vtx cap⟩

theorem pair (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (left : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Y A₀ B₀ C₀ P)
    (right : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Z B₀ A₀ C₀ (S.winv D))
    (h : Six O U J P D (p₀) (p₁)) : False := by
  have l := miss f d fr apart three short left h
  have r := miss f.flip d fr apart three short.flip right h.reverse
  have off : ¬ tail3 (M) J D <:+ O.pref ((p₂)⁻¹*(p₁)) := by
    rw [← tail_head] at r
    simpa only [head3,tail3, S.winv_append,S.winv_wpow,S.winv_winv,List.append_assoc] using r
  have off' : ¬ tail3 (wpow (S.winv U) O.d) (S.winv J) (S.winv P) <:+ O.pref ((p₂)⁻¹*(p₀)) := by
    rw [←tail_head] at l
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,List.append_assoc] using l
  obtain ⟨n,ln,lc⟩ := edge f d fr apart three short left h off
  obtain ⟨m,rm,rc⟩ := edge f.flip d fr apart three short.flip right h.reverse off'
  have t1 : TailAt m.val (p₀) (S.winv (head3 (M) J P)) := by
    have rb := rm.thin (H:=tail3 (wpow (S.winv U) O.d) (S.winv J) (S.winv P))
      ⟨wpow (S.winv U) O.d ++ S.winv J,rfl⟩
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,List.append_assoc] using rb
  have t2 : TailAt n.val (p₁) (S.winv (head3 (wpow (S.winv U) O.d) (S.winv J) (S.winv D))) := by
    have lb := ln.thin (H:=tail3 (M) J D) ⟨M++J,rfl⟩
    simpa only [head3,tail3,S.winv_append,S.winv_wpow,S.winv_winv,List.append_assoc] using lb
  obtain ⟨_,cl⟩ := cross d fr three (lc m.val t1)
  obtain ⟨_,cr⟩ := cross d fr three (rc n.val t2)
  have same := directed_contact (L:=n) («M»:=m) cl cr
  rw [same] at ln
  obtain ⟨i,back⟩ := ln
  obtain ⟨j,ahead⟩ := t1
  exact h.disjoint apart f.cur ((tail_head (g:=m.val.back (i+j))).mp (ahead _ (by omega)))
    (back _ (by omega))

end ShortD
end Paths.Scene.Measure
