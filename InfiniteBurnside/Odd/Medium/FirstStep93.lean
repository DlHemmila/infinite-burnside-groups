import InfiniteBurnside.Odd.Medium.RowStop93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Gates.L15
open Clock
local notation "G" => law97.law
variable {N Z : Type} {T : Tree N Z} {z u : Z} {B E v s p : Int} {h : N → N} {J P H R : N}
  {k i j : Nat} {f : Nat → State N}

namespace Row
variable [Good3 T law97] (D : Row T z s p v B E h H P)
include D

theorem barred (C : Chain T G z k f) (gt : s+15*p < low T (f k).line)
    (lt : low T (f k).line < s+15*p+v) : False := by
  obtain ⟨j,hj,ej⟩ := C.initial D.lag D.gp.2.1 k (Nat.le_refl _) (by change low T P ≤ _;rw [D.lp];exact Int.le_of_lt gt)
  have jk : j<k := C.lt_of hj (by rw [ej];change low T P < _;rw [D.lp];exact gt)
  apply D.stop_next C ej jk
  by_cases e : j+1=k
  · rw [e];exact lt
  exact Int.lt_trans (C.mono (i:=j+1) (j:=k) (by omega) (Nat.le_refl _)) lt

theorem empty {φ : Int → Int} (a : T.agree z u (s+v+10*p)) (ne : value T G φ z ≠ value T G φ u)
    (m : N) (on : counted T z m) (gt : s+15*p < low T m) (le : low T m ≤ s+v+10*p) : False := by
  obtain ⟨k,f,C,r⟩ := in_chain D.lag (down a le) on ne
  exact D.barred C (by rw [r];exact gt) (by rw [r];have := D.pos;omega)

theorem last (P' : N) (gp' : h P = P')
    (clean : ∀ m, counted T z m → s-v+15*p < low T m → low T m < s+15*p → False)
    (C : Chain T G z k f) (ek : (f k).line = P) :
    (20 ≤ law97.law.g (f k).past p ∧ ¬ T.agree (T.e (T.rev P')) (T.e P) (T.cut P 15)) ∨
    T.agree (T.e (T.rev P')) (T.e P) (T.cut P 20) := by
  obtain ⟨i,ik,ei,_⟩ := D.index C ek (Nat.le_refl _)
  have g := D.following C ek (Nat.le_refl _) ei ik (l:=i+1) (by omega) (by omega)
  have e : i+1=k := by
    apply Classical.byContradiction;intro ne
    exact clean _ g.1.2.1 g.2 (by rw [← D.lp,← ek];exact C.mono (by omega) (Nat.le_refl _))
  have last : (f (i+1)).line = P := by rw [e,ek]
  rcases D.ordinary with ⟨gH,eH⟩|⟨V,_⟩
  · have st := C.step i ik
    have hi := D.lag.low (f i).line (f (i+1)).line (Ne.symm st.leave.ne)
      (swap (C.on (by omega)) (down st.on (Int.le_of_lt (C.mono (i:=i) (j:=i+1) (by omega) (by omega)))))
    have sep := D.twin _ _ (by rw [ei];exact gH : Good T G z B E v (f i).line) g.1 hi _
      (Good3.ge T law97 _ _) (st.sep (Good3.range T law97))
    rw [ei,eH,last,gp',D.hp] at sep
    have next := D.adjacent C ek (Nat.le_refl _) ei ik
    have front : T.agree (T.e P') (T.e P) (T.cut P 15) := by
      have t : counted T z P' := by rw [←gp']; unfold counted low;rw [D.shift.lo D.gp];exact (D.shift.move _ D.gp).2.2.2
      have r : low T P' = low T P + v := by rw [←gp']; exact D.shift.lo D.gp
      exact swap (down t (show low T P ≤ low T P' by have := D.fit; have := D.pos; omega)) D.gp.2.1
    have ff : ¬ T.agree (T.e P') (T.e P) (T.cut P 20) := by
      have ag := (D.shift.move _ D.gp).2.2.2
      rw [gp'] at ag
      intro a
      exact D.stop (T.trans _ _ _ _ (down ag (by change _ ≤ low T P+v;rw [D.lp];have := D.fit;have := D.pos;omega))
        (down a (by unfold Tree.cut;rw [D.pa,D.pp];have := D.pos;omega)))
    rcases sep with ⟨yes,no⟩|⟨no,yes⟩
    · have li : law97.law.g (f i).past p=15 := by
        rcases which (f i).past p with l|l|l
        · exact l
        · rw [l] at yes;exact (ff yes).elim
        · rw [l] at yes;exact (ff (down yes (T.cut_mono P (by decide)))).elim
      rw [li] at no
      have neq := diff _ _ next
      refine .inl ⟨?_,no⟩
      have h₁ := amended_allowed (cnt (f i).past p)
      have h₂ := amended_allowed (cnt (f k).past p)
      simp only [law97,Three.law,three] at li ⊢
      rcases h₁ with r|r|r <;> rcases h₂ with r'|r'|r' <;> simp [r,r'] at li neq ⊢
    · right;refine down yes (T.cut_mono _ ?_)
      rcases which (f i).past p with l|l|l
      · rw [l] at no;exact (no front).elim
      · omega
      · omega
  · have h0 := D.hidden_root V _ C.root.on (by rw [←D.lp,←ek]; exact Int.le_of_lt (C.mono (by omega) (Nat.le_refl _))) C.root.root
    have i0 : i=0 := by
      by_cases e : i=0
      · exact e
      · have := C.mono (i:=0) (j:=i) (by omega) (by omega)
        rw [ei,h0] at this;omega
    subst i
    have b := D.high_back V C ei ik g.1
    rw [last,gp'] at b
    exact .inr b

end Row
end Gates.L15
