import InfiniteBurnside.Odd.Medium.FirstStep93

/-! Keep the last state of a common chain. A final extra step on its
own does not affect the price when it ends below the next gate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Gates.L15
open Clock
local notation "G" => law97.law
variable {N Z : Type} {T : Tree N Z} {z u : Z} {B E v s p : Int} {h : N → N} {J P H R : N}
  {k i j : Nat} {f : Nat → State N}

variable [Good3 T law97] {φ : Int → Int}

abbrev Hit (T : Tree N Z) (z : Z) (P : N) := ∃ k f, Chain T G z k f ∧ (f k).line=P
def Halt (T : Tree N Z) (z : Z) (s : State N) := ∀ n, ¬ Step T G z s n

theorem truncate (C : Chain T G z k f) (h : j≤k) : Chain T G z j f :=
  ⟨C.root,C.first,fun i l => C.step i (by omega),fun i l => C.next i (by omega)⟩

theorem to_root {b : Bool} (C : Chain T G z k f) (e : End T G z (f k) b) :
    End T G z (init (f 0).line) b := by
  induction k with
  | zero => rwa [← C.first]
  | succ k ih =>
    have st := C.step k (by omega)
    apply ih (truncate C (Nat.le_succ k))
    exact .go _ _ st _ (by rw [← C.next k (Nat.lt_succ_self k)];exact e)

theorem same_bit {b : Bool} (W : Lag T G) (C : Chain T G z k f) (D : Chain T G u j f)
    (e : End T G z (f k) b) (e' : End T G u (f j) b) :
    value T G φ z = value T G φ u := by
  apply value_same W (C.root.dep.trans D.root.dep.symm)
  intro n
  have h := to_root C e;have h' := to_root D e'
  constructor
  · rintro ⟨a,d⟩
    obtain rfl := a.unique W C.root
    have b1 := h.unique W C.root.on d
    exact ⟨D.root,b1 ▸ h'⟩
  · rintro ⟨a,d⟩
    obtain rfl := a.unique W D.root
    have b1 := h'.unique W D.root.on d
    exact ⟨C.root,b1 ▸ h⟩

theorem fork_last (W : Lag T G) (C : Chain T G z k f) (D : Chain T G u k f)
    (ne : value T G φ z ≠ value T G φ u) (stop : Halt T z (f k))
    (same : behind T G z (f k) ↔ behind T G u (f k)) : ∃ m, Step T G u (f k) m := by
  apply Classical.byContradiction;intro no
  exact ne (same_bit W C D (.stop _ stop) (by rw [side_eq same];exact .stop _ (fun m h => no ⟨m,h⟩)))

theorem fork_prev (W : Lag T G) (C : Chain T G z (k+1) f) (D : Chain T G u k f)
    (ne : value T G φ z ≠ value T G φ u) (stop : Halt T z (f (k+1)))
    (same : behind T G z (f k) ↔ behind T G u (f k)) (off : ¬ behind T G z (f (k+1))) :
    ∃ m, Step T G u (f k) m := by
  apply Classical.byContradiction;intro no
  have fin : side T G z (f (k+1))=false := by simp [side,off]
  apply ne
  refine same_bit W C D (.stop _ stop) ?_
  rw [fin,Bool.false_xor,C.next k (Nat.lt_succ_self k)]
  change End _ _ _ _ (Bool.xor (f k).flip (side T G z (f k)))
  rw [Bool.xor_comm,side_eq same]
  exact .stop _ (fun m h => no ⟨m,h⟩)

namespace Row
variable (D : Row T z s p v B E h H P)
include D
theorem halt (C : Chain T G z k f) (ek : (f k).line=P) (last : ¬ Hit T z (h P)) :
    Halt T z (f k) := by
  intro n st
  obtain ⟨g,C',before,after⟩ := C.extend st
  have l : low T (h P) = s+15*p+v := by exact (D.shift.lo D.gp).trans (by change low T P+v=_;rw [D.lp])
  have on : counted T z (h P) := by
    unfold counted low;rw [D.shift.lo D.gp];exact (D.shift.move _ D.gp).2.2.2
  by_cases e : low T (g (k+1)).line < s+15*p+v
  · exact D.stop_next C' (j:=k) (by rw [before k (by omega),ek]) (by omega) e
  obtain ⟨i,hi,eq⟩ := C'.initial D.lag on (k+1) (Nat.le_refl _) (show low T _ ≤ low T _ by omega)
  exact last ⟨i,g,truncate C' hi,eq⟩

theorem end_step (C : Chain T G z k f) (ek : (f k).line=P) (last : ¬ Hit T z (h P))
    (a : T.agree z u (s+15*p)) (out : ¬ T.agree u (T.e P) (s+16*p))
    (ne : value T G φ z ≠ value T G φ u) : ∃ m, Step T G u (f k) m := by
  have le : L T G (f k).line = s+15*p := by rw [ek];exact D.lp
  have c' := C.congr a (by rw [le];omega)
  apply fork_last D.lag C c' ne (D.halt C ek last)
  unfold behind gate
  rw [ek,D.pp]
  have cut : ∀ i, T.cut P i=s+i*p := fun i => by unfold Tree.cut;rw [D.pa,D.pp]
  have on : T.agree z (T.e P) (s+15*p) := by rw [←D.lp];exact D.gp.2.1
  have := D.pos
  rcases which (f k).past p with r|r|r <;> rw [r,cut]
  · exact ⟨fun _ => swap a on,fun _ => on⟩
  all_goals exact ⟨fun h => (D.stop (down h (by omega))).elim,fun h => (out (down h (by omega))).elim⟩

end Row
end Gates.L15
