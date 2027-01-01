import Burnside381.Odd.Medium.Cut97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # Lines with their ends on both sides of a part of the strip -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Tight (dst)
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b c u z : Point C} {w : Int → A} {v k m : Nat} {x s y : Int} {P D U : List A}

variable {V : List A} {p q : Nat}

private theorem take_seg {p n : Nat} (h : p ≤ n) : seg w 0 n = seg w 0 p ++ seg w (p : Int) (n - p) := by
  conv => lhs; rw [show n = p + (n - p) by omega]
  rw [seg_add, Int.zero_add]

/-- A line with one end before the first run and the other end behind the second one reads everything between them. -/
theorem Stage.reads (fr : Framed O) (d : O.d = 6) {g x : G} (T : Stage R g x P w v D) {n : Line O} (m : Six6 O w v V p) (k : Six6 O w v U q)
    (pq : p + 5 * V.length ≤ q)
    (left : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O g P w (n.back l) (p + V.length))
    (right : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O x (S.winv D) (rv S.bar w) (n.rev.back l) (6 * v - (q + 5 * U.length))) :
    ∃ δ : Int, ∀ i : Int, ((p + 5 * V.length : Nat) : Int) ≤ i → i < ((q + U.length : Nat) : Int) → w i = n.lab (i + δ) := by
  have fp := m.fit
  have fq := k.fit
  obtain ⟨l₀, left⟩ := left
  obtain ⟨l₁, right⟩ := right
  obtain ⟨e, T₀, ray⟩ := n.exists_ray x
  obtain ⟨l₂, reads⟩ := ray.reads
  let l := l₀ + l₁ + l₂ + (e.natAbs + 6 * v + D.length + 6)
  let l' := l₀ + l₁ + l₂ + (e.natAbs + T₀.length + 6 * v + 6)
  let y := n.back l
  let y' := n.rev.back l'
  obtain ⟨E, view⟩ := T.toRight (y := y) (p := p + 5 * V.length) (by omega) ((T.either fr d m y).resolve_left (left l (by omega)))
  have copy : ∃ T', n.far l y' = E ++ (seg w ((p + 5 * V.length : Nat) : Int) (q + U.length - (p + 5 * V.length)) ++ T') := by
    rcases mark_rule fr d k (y := y') pq view with h | ⟨E', h⟩
    · exact h
    · exact (right l' (by omega) (T.fromRight (by omega) h)).elim
  obtain ⟨T', copy⟩ := copy
  obtain ⟨le1, r1⟩ := reads l (by omega)
  obtain ⟨le2, r2⟩ := n.far_end (i := l) (l := l') (by omega)
  have len1 := congrArg List.length (view.symm.trans r1)
  have e1 := length_sg n.lab le1
  have e2 := length_sg n.lab le2
  have pl := n.pos_le l
  have pl' := n.pos_le l'
  simp only [List.length_append, length_seg] at len1
  have eq : E ++ sg w ((p + 5 * V.length : Nat) : Int) (((p + 5 * V.length : Nat) : Int) + ((q + U.length - (p + 5 * V.length) : Nat) : Int)) ++ T' =
      n.W ++ sg n.lab (n.pos l) (-n.pos l') ++ n.Z := by
    rw [sg_eq_seg, List.append_assoc]; exact copy.symm.trans r2
  refine ⟨n.pos l + (E.length - n.W.length) - ((p + 5 * V.length : Nat) : Int), fun i h1 h2 => ?_⟩
  have mm := mid (u₁ := i) (u₂ := i + (n.pos l + (E.length - n.W.length) - ((p + 5 * V.length : Nat) : Int))) (k := 1) eq h1
    (by omega) (by omega) (by omega) (by omega)
  have := seg_get mm (x := 0) (Int.le_refl _) (by omega)
  rwa [Int.add_zero, Int.add_zero] at this

/-- A current line does not read a whole copy. -/
theorem not_copy (L : Late R w v) {n : Line O} (cn : R.Cur n.V) {δ : Int} (j : Nat)
    (on : ∀ i : Int, ((j * v : Nat) : Int) ≤ i → i < ((j * v + v : Nat) : Int) → w i = n.lab (i + δ)) : False := by
  apply L.not_on cn (j : Int) (j * v + δ)
  apply seg_congr
  intro i hi
  have e := Int.natCast_mul j v
  rw [on (j * v + i) (by omega) (by omega)]; congr 1; omega

/-- The remote points of a line that separates `c` from `t`. -/
def Remote2 (O : Old S) (n : Line O) (g x y y' : G) : Prop :=
  Shared n.rev g x y ∧ Shared n g x y'

theorem Remote2.left {n : Line O} {g x y y' : G} (T : Stage R g x P w v D) (r : Remote2 O n g x y y') (h : p ≤ 6 * v)
    (no : ¬ Rch O g P w y p) : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O g P w (n.back l) p := by
  obtain ⟨l₀, e⟩ := r.1.eventual
  refine ⟨l₀, fun l hl bad => no ?_⟩
  have s := e l hl (P ++ seg w 0 p) (by
    refine ⟨seg w (p : Int) (6 * v - p) ++ D, ?_⟩
    rw [T.base, take_seg h]; simp only [List.append_assoc])
  obtain ⟨E, t⟩ := bad
  rw [Line.rev_rev] at s
  obtain ⟨E', t'⟩ := s.mpr ⟨E, by rw [t, List.append_assoc]⟩
  exact ⟨E', by rw [← t', List.append_assoc]⟩

theorem Remote2.flip {n : Line O} {g x y y' : G} (r : Remote2 O n g x y y') : Remote2 O n.rev x g y' y :=
  ⟨by rw [Line.rev_rev]; exact r.2.swap, r.1.swap⟩

theorem Remote2.right {n : Line O} {g x y y' : G} (T : Stage R g x P w v D) (r : Remote2 O n g x y y') (h : p ≤ 6 * v)
    (no : ¬ Rch O x (S.winv D) (rv S.bar w) y' p) : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O x (S.winv D) (rv S.bar w) (n.rev.back l) p :=
  Remote2.left T.flip r.flip h no

/-- A current line cannot cover the last six laps of a maximal run together with the letter behind it. -/
theorem Spot.clash_right (sp : Spot R w v U k x s y) (d : O.d = 6) {L : Line O} {δ : Int} (cl : R.Cur L.V) {i : Nat} (hi : i + 6 ≤ k)
    (on : ∀ j, s + ((i * U.length : Nat) : Int) ≤ j → j ≤ y → w j = L.lab (j + δ)) : False := by
  have c := sp.yl; have e := sp.yu
  have u0 := sp.pos
  have m := Nat.mul_le_mul_right U.length hi
  rw [Nat.add_mul] at m
  have len := same_len d sp.cur cl (sp.part (i := i) (j := 6) hi) (fun j h1 h2 => on j h1 (by omega))
  apply sp.right
  rw [on (y - U.length) (by omega) (by omega), on y (by omega) (Int.le_refl _)]
  have := L.per (y - U.length + δ)
  rw [← this, len]; congr 1; omega

end Paths.Scene.Measure
