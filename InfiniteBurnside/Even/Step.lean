import InfiniteBurnside.Even.Passage

/-! Real quotient maps induce the transition on ranks. -/
namespace EB.Space
open EOdd EvenBurnside.Limit
variable (A : Space) {n : ℕ} (R : Rules A.S n) (hn : 239 < n)

noncomputable def fill : Space where
  G := QQ R hn
  groupLaw := inferInstance
  S := newS R hn
  gen i := (A.gen i : QQ R hn)

theorem ev_fill (w : Word) : (A.fill R hn).ev w = (A.ev w : QQ R hn) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change (signs (A.fill R hn).gen).gen t * (A.fill R hn).ev w =
      ((↑((signs A.gen).gen t * A.ev w)) : QQ R hn)
    rw [ih]
    rcases t with ⟨i,b⟩
    cases b <;> rfl

theorem trail_fill (w : Word) :
    (A.fill R hn).trail w = (newS R hn).path 1 (A.ev w) := by
  rw [trail,ev_fill]
  rfl

theorem passage (ax : Axes A.S n) (R' : Rules (newS R hn) n) (ax' : Axes (newS R hn) n) :
    Step (A.rank R ax) ((A.fill R hn).rank R' ax') where
  quotient := by
    intro u v h
    change A.ev u = A.ev v at h
    change (A.fill R hn).ev u = (A.fill R hn).ev v
    rw [ev_fill,ev_fill,h]
  shrink := by
    intro w h
    change ((A.fill R hn).trail w).length ≤ (A.trail w).length
    rw [trail_fill]
    exact quiet_shrink R hn (a := 1) (b := A.ev w) h
  alive := by
    intro w h old
    change 0 < ((A.fill R hn).trail w).length
    rw [trail_fill,List.length_pos_iff]
    intro e
    have ne : 1 ≠ A.ev w := by
      intro bad
      change 0 < (A.trail w).length at old
      rw [trail,← bad,A.S.path_self] at old
      contradiction
    exact quiet_separate R hn h.short ne ((newS R hn).path_ne _ _ e)
  lower := by
    intro w h r p
    change ContainsLaps (newS R hn) ((A.fill R hn).trail w) 15 r at p
    rw [trail_fill] at p
    exact quiet_lower R hn (a := 1) (b := A.ev w) h p

end EB.Space
