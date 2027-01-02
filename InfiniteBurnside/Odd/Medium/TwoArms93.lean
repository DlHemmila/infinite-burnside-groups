import InfiniteBurnside.Odd.Medium.Between97
import InfiniteBurnside.Odd.Assembly.Parts93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

/-!
# The medium runs at 93

`between`: the picture with a line `Y` of at most 28 departures between the two observers (6.4). Three parts of at most 28 departures would have to fill a full turn of 93.
`medium_work`: **the piece `MediumWork` of `Step/Pieces`**, for six laps and the gates 15, 20, 25.
-/

namespace Paths.Scene.Measure
open Words (Per)
open Tight (dst)
open NoReturn (Separated)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}

section
variable [model121 : ReadingModel] {X Y Z : Observer C}
  {a b c t u z : Point C} {w : Int → A} {v : Nat} {P D U : List A} {k : Nat} {x s y h : Int}

/-- A point behind both `a` and `b` leaves both ways at one place of the line. -/
theorem shared_far [Narrow O] (d : O.d = 6) {m : Line O}
    (far : (m = C.ln Y.1 ∧ max (raw Y a) (raw Y b) + 10 ≤ raw Y t) ∨ (m = (C.ln Y.1).rev ∧ raw Y t + 10 ≤ min (raw Y a) (raw Y b))) :
    Shared m (C.pt a.1) (C.pt b.1) (C.pt t.1) := by
  rcases far with ⟨rfl, far⟩ | ⟨rfl, far⟩
  · have g : (C.ln Y.1).Phase ((max (raw Y a) (raw Y b) + 3) * (C.ln Y.1).p) := ⟨_, rfl⟩
    have r (e : Point C) (he : raw Y e + 3 ≤ max (raw Y a) (raw Y b) + 3) :
        ∃ H, Str O (C.pt e.1) (C.pt t.1) (C.ln Y.1) ((max (raw Y a) (raw Y b) + 3) * (C.ln Y.1).p) O.d H := by
      have bl := block3 (X := Y) (a := e) (b := t) (k := O.d) (Nat.le_refl _) he (by omega)
      exact Str.of_shows ⟨g, 0, fun _ _ => bl⟩
    obtain ⟨H, l⟩ := r a (by omega)
    obtain ⟨H', l'⟩ := r b (by omega)
    exact ⟨_, _, _, l, l'⟩
  · have g : (C.ln Y.1).Phase ((raw Y t + 3) * (C.ln Y.1).p) := ⟨_, rfl⟩
    have r (e : Point C) (he : raw Y t + 10 ≤ raw Y e) :
        ∃ H, Str O (C.pt e.1) (C.pt t.1) (C.ln Y.1).rev (-((raw Y t + 3) * (C.ln Y.1).p + O.d * (C.ln Y.1).p)) O.d H := by
      have bl := block3 (X := Y) (a := t) (b := e) (k := O.d) (Nat.le_refl _) (i := raw Y t + 3) (Int.le_refl _) (by omega)
      exact Str.of_shows ⟨(C.ln Y.1).rev_phase (g.add O.d), 0, fun _ _ => bl.flip g⟩
    obtain ⟨H, l⟩ := r a (by omega)
    obtain ⟨H', l'⟩ := r b (by omega)
    exact ⟨_, _, _, l, l'⟩

/-- **(6.4)** -/
theorem between [Ungapped O] [Narrow O] (fr : Framed O) (sep : Separated O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (edge : Edge93 C d) (K : Policy C)
    (eK : K.lap = (policy97 C d).lap) (top : K.top = 25) (hh : 46 ≤ h) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (run : ∃ U t, RoundRun97 R w v U 15 t)
    (l : LeftLine 25 a b P X) (r : LeftLine 25 b a (S.winv D) Z) (qx : (views111 K).Spent h a b X c) (q : (views111 K).Pulse h a b Y c t)
    (small : dst (raw Y a) (raw Y b) ≤ 28) (qz : (views111 K).Spent h b a Z t) : False := by
  have fit : Reading.Fit (O.d + 3) (K.top + 4) h := by rw [d, top]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have pair : ∀ c', (views111 K).Spent h a b X c' → (views111 K).Spent h b a Z c' → False := fun c' s1 s2 =>
    medium fr sep d full mv edge T run (misled_of K d eK hh l s1) (misled_of K d eK hh r s2)
  by_cases narrow : dst (raw Y a) (raw Y b) ≤ 18
  · obtain ⟨c', s1, s2⟩ := Reading.Views.between_one (s := 18) fit (by rw [d, top]; omega) q narrow qx qz
    exact pair c' s1 s2
  by_cases chX : (views111 K).p X t = (views111 K).p X c
  · exact pair t (qx.eq chX.symm) qz
  by_cases chZ : (views111 K).p Z c = (views111 K).p Z t
  · exact pair c qx (qz.eq chZ.symm)
  have l1 : dst (sight Y X) (raw Y c) < K.top + 4 := q.turn.latch fit qx chX
  have l2 : dst (sight Y Z) (raw Y t) < K.top + 4 := q.turn.flip.latch fit qz chZ
  have spin : dst (raw Y c) (raw Y t) = 2 * h + 1 := q.turn.spin
  have far1 : h < dst (K.lap Y.1 b.1) (K.lap Y.1 c.1) := q.turn.longStart
  have far2 : h < dst (K.lap Y.1 a.1) (K.lap Y.1 t.1) := q.turn.longFinish
  have ord : (K.lap Y.1 c.1 < K.lap Y.1 a.1 ∧ K.lap Y.1 a.1 < K.lap Y.1 b.1 ∧ K.lap Y.1 b.1 < K.lap Y.1 t.1) ∨
      (K.lap Y.1 t.1 < K.lap Y.1 b.1 ∧ K.lap Y.1 b.1 < K.lap Y.1 a.1 ∧ K.lap Y.1 a.1 < K.lap Y.1 c.1) := q.turn.order
  have ca := point_cost10 K Y a
  have cb := point_cost10 K Y b
  have cc := point_cost10 K Y c
  have ct := point_cost10 K Y t
  obtain ⟨m, o, H, wm, st⟩ := wide_laps (X := Y) (a := a) (b := b) (k := 15) (by omega) (by omega)
  obtain ⟨o', H', st', _⟩ := st.back
  obtain ⟨d1, d2⟩ := ordered (X := Y) (show O.d ≤ 15 by omega) st
  obtain ⟨U, k, x, s, y, sp, x2, y4⟩ := third_spot T run
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have sz := sp.size
  have fits := sp.fits
  have k16 := Nat.mul_le_mul_right U.length sp.size
  have spr := (sp.reverse).shift (reversed_late T.late).per 6
  obtain ⟨sn, hsn⟩ : ∃ sn : Nat, (sn : Int) = s := ⟨s.toNat, by omega⟩
  obtain ⟨sn', hsn'⟩ : ∃ sn' : Nat, (sn' : Int) = -(s + ((k * U.length : Nat) : Int)) + 6 * v := ⟨(-(s + ((k * U.length : Nat) : Int)) + 6 * v).toNat, by omega⟩
  have left' : Misled C d X a b c (S.winv (S.winv P)) := by rw [S.winv_winv]; exact misled_of K d eK hh l qx
  have out := right_out fr d full mv T sp x2 y4 (misled_of K d eK hh r qz) hsn
  have out' := right_out fr d full mv T.flip spr (by omega) (by omega) left' hsn'
  unfold dst at small far1 far2
  have sh : Shared m (C.pt a.1) (C.pt b.1) (C.pt t.1) := shared_far (Y := Y) d (by
    rcases wm with e | e
    · have := d1 e; exact .inl ⟨e, by omega⟩
    · have := d2 e; exact .inr ⟨e, by omega⟩)
  have sh' : Shared m.rev (C.pt b.1) (C.pt a.1) (C.pt c.1) := shared_far (Y := Y) d (by
    rcases wm with e | e
    · have := d1 e; exact .inr ⟨by rw [e], by omega⟩
    · have := d2 e; exact .inl ⟨by rw [e, Line.rev_rev], by omega⟩)
  have sa := sight_a (X := X) (Y := Y) fr sep d T sp x2 y4 hsn l (qx.ne q.turn) wm sh out
  have sb := sight_a (X := Z) (Y := Y) fr sep d T.flip spr (by omega) (by omega) hsn' r (qz.ne q.turn.flip) wm.rev sh' out'
  unfold dst at sa sb
  rw [top] at l1 l2
  unfold dst at l1 l2 spin
  omega
end

end Paths.Scene.Measure
