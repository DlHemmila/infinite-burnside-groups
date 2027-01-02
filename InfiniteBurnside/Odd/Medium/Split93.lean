import InfiniteBurnside.Odd.Medium.LastStep93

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
theorem left (C : Chain T G z k f) (ek : (f k).line=P) (last : ¬ Hit T z (h P))
    (a : T.agree z u (s+v+10*p)) (ne : value T G φ z ≠ value T G φ u) :
    ∃ m, EarlySplit T z u (s+v) p m ∧
       ((20 ≤ law97.law.g (f k).past p ∧ T.agree (T.e (T.rev m)) (T.e P) (T.cut P 20)) ∨
        (law97.law.g (f k).past p = 15 ∧ ¬ T.agree (T.e (T.rev m)) (T.e P) (T.cut P 15))) := by
  have pos := D.pos;have fit := D.fit
  have lowA := down a (show s+15*p ≤ s+v+10*p by omega)
  have off : ¬ T.agree z (T.e (f k).line) (s+v+10*p) := by
    rw [ek];exact fun g => D.stop (down g (by omega))
  have offU := fun x => D.stop (T.trans _ _ _ _ (down a (show s+16*p ≤ s+v+10*p by omega)) x)
  obtain ⟨m,st⟩ := D.end_step C ek last lowA offU ne
  have on := swap (down a (show low T P ≤ s+v+10*p by rw [D.lp];omega)) D.gp.2.1
  have lt : s+v+10*p < low T m := by
    apply Int.lt_of_not_ge;intro le
    exact D.halt C ek last _ (st.congr (fun g => off (T.trans _ _ _ _ a g))
      (T.symm _ _ _ a) (by rw [ek];exact on) le)
  have eq := D.shift.move P D.gp
  have ap : T.a (h P) = s+v := by rw [eq.2.1,D.pa]
  have pp : T.p (h P) = p := eq.2.2.1.trans D.pp
  have base : counted T z (h P) := by unfold counted low;rw [D.shift.lo D.gp];exact eq.2.2.2
  have neq : m ≠ h P := by
    intro e
    obtain ⟨f',C',_,el⟩ := C.extend (st.move a off (by rw [e];exact base) lt)
    exact last ⟨_,_,C',el.trans e⟩
  have birth : T.b m < s+v+p := by
    apply Int.lt_of_not_ge;intro l
    apply offU;rw [←ek];exact down st.leave.born (by omega)
  have through := T.trans _ _ _ _ a (down st.on (Int.le_of_lt lt))
  refine ⟨m,early_split D.six D.sh a pp ap base neq birth through st.on,?_⟩
  rcases which (f k).past p with lo|hi
  · right;refine ⟨lo,?_⟩
    have back := st.back.1 (by unfold behind gate;rw [ek,D.pp,lo];exact on)
    rw [ek] at back;exact back
  · have l : 20 ≤ law97.law.g (f k).past p := by omega
    have h : T.cut P 20 ≤ gate T G (f k) := by unfold gate;rw [ek,D.pp];exact T.cut_mono P l
    have no : ¬ behind T G u (f k) := by
      unfold behind;rw [ek]
      exact fun g => offU (down g (Int.le_trans (by unfold Tree.cut;rw [D.pa,D.pp];omega) h))
    have back := st.back.2 no
    rw [ek] at back;exact .inl ⟨l,down back h⟩

end Row
end Gates.L15
