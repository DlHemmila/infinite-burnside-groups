import InfiniteBurnside.Odd.Medium.Fork93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Gates.L15
open Clock
local notation "G" => law97.law
variable {N Z : Type} {T : Tree N Z} {z u : Z} {B E v s p : Int} {h : N → N} {J P H R : N}
  {k i j : Nat} {f : Nat → State N}

variable [Good3 T law97] {φ : Int → Int}

namespace Row
variable (D : Row T z s p v B E h H P)
include D
theorem continued (C : Chain T G z k f) (ek : (f k).line=P) (last : ¬ Hit T z (h P))
    (a : T.agree z u (s+15*p)) (out : ¬ T.agree u (T.e P) (T.cut P 20))
    (ne : value T G φ z ≠ value T G φ u) (high : 20 ≤ law97.law.g (f k).past p) :
    ∃ n, counted T u n ∧ ¬ counted T z n ∧ s+9*p < T.σ n ∧
      T.agree (T.e (T.rev n)) (T.e P) (T.cut P 20) := by
  have le : L T G (f k).line = s+15*p := by rw [ek];exact D.lp
  have c' := C.congr a (by rw [le];omega)
  have gou : T.cut P 20 ≤ gate T G (f k) := by unfold gate;rw [ek,D.pp];exact T.cut_mono _ high
  have p0 := D.pos
  have buz : ¬ behind T G z (f k) := by
    unfold behind;rw [ek]
    exact fun h => D.stop (down h (Int.le_trans (by unfold Tree.cut;rw [D.pa,D.pp];omega) gou))
  have buu : ¬ behind T G u (f k) := by
    unfold behind;rw [ek]
    exact fun h => out (down h gou)
  obtain ⟨m,st⟩ := fork_last D.lag C c' ne (D.halt C ek last) (iff_of_false buz buu)
  have back := st.back.2 buu
  rw [ek] at back
  have mt : L T G (f k).line < L T G m := by
    obtain ⟨l,c₁,ok,el⟩ := c'.extend st
    have := c₁.mono (i:=k) (j:=k+1) (by omega) (by omega);rwa [ok k (by omega),el] at this
  refine ⟨m,st.on,?_,?_,down back gou⟩
  · intro onz
    apply D.halt C ek last m
    have ml : T.b m ≤ low T m := Int.le_trans (Int.le_of_lt (T.early m)) (d_le_L _)
    have born := T.trans _ _ _ _ (down onz ml) (swap (down st.on ml) st.leave.born)
    have noz : ¬ T.agree z (T.e (f k).line) (low T m) := by
      intro bad
      exact st.leave.seven (c'.on (Nat.le_refl _))
        (down (T.trans _ _ _ _ st.on (swap onz bad)) (d_le_L _))
    refine ⟨⟨st.leave.ne,born,_,Int.le_refl _,onz,?_⟩,?_,fun h => (buz h).elim,fun _ => st.back.2 buu⟩
    · exact noz
    · rw [ek];exact fun h => D.stop (down h (by change _ ≤ T.a P + 25*T.p P;rw [D.pa,D.pp];omega))
  · apply Int.lt_of_not_ge;intro bad
    have on := c'.on (i:=k) (Nat.le_refl _)
    rw [ek] at on
    exact T.only P m (low T P) 9 (by rw [←ek];exact Ne.symm st.leave.ne)
      (swap on (down st.on (Int.le_of_lt (by rw [←ek]; exact mt)))) (by decide)
      (by rw [D.pa,D.pp];exact bad) (by rw [low_eq,D.six];omega)

end Row
end Gates.L15
