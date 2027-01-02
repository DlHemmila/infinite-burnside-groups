import InfiniteBurnside.Odd.Frame.Burnside.Basis.Quotient
import InfiniteBurnside.Odd.Frame.Burnside.Paths.Framework

set_option autoImplicit false

/- Start before any relation is imposed, including the letter powers. -/
namespace Paths.Free
open Odd (Word Letter opp)

theorem twice (a : Letter) : opp (opp a) = a := by simp [opp]
theorem opposite (a : Letter) : opp a ≠ a := by
  rcases a with ⟨i, b⟩
  cases b <;> decide +revert

def ok (a : Letter) : Word → Prop
  | [] => True
  | b :: _ => opp a ≠ b

def Red : Word → Prop
  | [] => True
  | a :: w => ok a w ∧ Red w

variable {a b : Letter} {u v w : Word}

theorem Red.one (a : Letter) : Red [a] := ⟨trivial, trivial⟩

theorem Red.tail (h : Red (a :: w)) : Red w := h.2

theorem Red.left (h : Red (u ++ v)) : Red u := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih h.tail⟩
    cases xs with
    | nil => trivial
    | cons y ys => exact h.1

theorem Red.right (h : Red (u ++ v)) : Red v := by
  induction u with
  | nil => exact h
  | cons x xs ih => exact ih h.tail

theorem Red.join (h : Red (u ++ v)) (k : Red (v ++ w)) (ne : v ≠ []) : Red (u ++ v ++ w) := by
  induction u with
  | nil => exact k
  | cons x xs ih =>
    refine ⟨?_, ih h.tail⟩
    cases xs with
    | nil => cases v with
      | nil => exact False.elim (ne rfl)
      | cons y ys => exact h.1
    | cons y ys => exact h.1

theorem Red.powers (h : Red (u ++ u)) (ne : u ≠ []) (k : Nat) : Red (wpow u k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => rw [wpow_succ, wpow_zero, List.append_nil]; exact h.left
    | succ j =>
      have t := h.join (v := u) (w := wpow u j) ih ne
      rw [List.append_assoc] at t
      exact t

def push (a : Letter) : Word → Word
  | [] => [a]
  | b :: v => if opp a = b then v else a :: b :: v

def run : Word → Word → Word
  | [], t => t
  | a :: v, t => push a (run v t)

theorem run_add (u v w : Word) : run (u ++ v) w = run u (run v w) := by
  induction u <;> simp_all [run]

theorem push_ok (h : ok a w) : push a w = a :: w := by
  cases w with
  | nil => rfl
  | cons b v => rw [push, if_neg h]

theorem push_red (a : Letter) (h : Red w) : Red (push a w) := by
  cases w with
  | nil => exact Red.one _
  | cons b v =>
    rw [push]
    split
    · exact h.tail
    · next e => exact ⟨e, h⟩

theorem undo (a : Letter) (h : Red w) : push (opp a) (push a w) = w := by
  cases w with
  | nil => change push (opp a) [a] = []; rw [push, if_pos (twice a)]
  | cons b v =>
    rw [push]
    split
    · next e => subst b; exact push_ok h.1
    · rw [push, if_pos (twice a)]

theorem run_red (u : Word) (h : Red w) : Red (run u w) := by
  induction u with
  | nil => exact h
  | cons a u ih => exact push_red a ih

theorem run_fixed (h : Red w) : run w [] = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [run, ih h.tail, push_ok h.1]

theorem run_norm (u : Word) (_vred : Red v) (wred : Red w) :
    run (run u v) w = run u (run v w) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [run, ← ih]
    cases e : run xs v with
    | nil => rfl
    | cons y ys =>
      rw [push]
      split
      · next h =>
        subst y
        have t := undo (opp x) (run_red ys wred)
        rw [twice] at t
        exact t.symm
      · rfl

def rev (w : Word) := (w.map opp).reverse
theorem rev_cons (a : Letter) (v : Word) : rev (a :: v) = rev v ++ [opp a] := by simp [rev]
theorem rev_add (a b : Word) : rev (a ++ b) = rev b ++ rev a := by simp [rev]
theorem rev_rev (w : Word) : rev (rev w) = w := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    rw [rev_cons, rev_add, ih, rev_cons, twice]
    rfl

theorem run_cancel (u : Word) (h : Red w) : run (rev u) (run u w) = w := by
  induction u with
  | nil => rfl
  | cons a v ih =>
    rw [rev_cons, run_add, run, run, run, undo a (run_red v h), ih]

abbrev FG := {w : Word // Red w}

instance : Grp FG where
  one := ⟨[], trivial⟩
  mul := fun x y => ⟨run x.val y.val, run_red _ y.property⟩
  inv := fun x => ⟨run (rev x.val) [], run_red _ trivial⟩
  mul_assoc' := fun x y z => Subtype.ext (run_norm x.val y.property z.property)
  one_mul' := fun _ => rfl
  inv_mul' := by
    intro x
    apply Subtype.ext
    change run (run (rev x.val) []) x.val = []
    rw [run_norm _ (show Red [] from trivial) x.property, run]
    have t := run_cancel x.val (show Red [] from trivial)
    rw [run_fixed x.property] at t
    exact t

def S : Gens FG Letter where
  gen := fun a => ⟨[a], Red.one _⟩
  bar := opp
  bar_bar := twice
  gen_bar := fun _ => rfl

theorem eval (w : Word) : (S.ev w).val = run w [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change push a (S.ev w).val = push a (run w [])
    rw [ih]

theorem pref_ev (x : FG) : S.ev x.val = x := Subtype.ext ((eval _).trans (run_fixed x.property))

theorem fixed (h : Red w) : (S.ev w).val = w := (eval _).trans (run_fixed h)

theorem reduced (e : (S.ev w).val = w) : Red w := e ▸ (S.ev w).property

theorem lower (w : Word) : (S.ev w).val.length ≤ w.length ∧
    ((S.ev w).val.length = w.length → Red w) := by
  rw [eval]
  induction w with
  | nil => exact ⟨Nat.le_refl _, fun _ => trivial⟩
  | cons x xs ih =>
    have g : (push x (run xs [])).length ≤ (run xs []).length + 1 := by
      cases run xs [] with
      | nil => exact Nat.le_refl _
      | cons b v => simp only [push]; split <;> simp <;> omega
    rw [run, List.length_cons]
    refine ⟨by omega, ?_⟩
    intro h
    have r := ih.2 (by omega)
    rw [run_fixed r] at h
    refine ⟨?_, r⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      intro e
      rw [push, if_pos e, List.length_cons] at h
      omega

theorem red_rev (h : Red w) : Red (rev w) := by
  have L := (lower (rev w)).1
  have v := (lower (rev w)).2
  have R := (lower (rev (S.ev (rev w)).val)).1
  have g : S.ev (rev (S.ev (rev w)).val) = S.ev w := by
    change S.ev (S.winv _) = _
    rw [S.ev_winv, pref_ev]
    change (S.ev (S.winv w))⁻¹ = _
    rw [S.ev_winv, inv_inv]
  have len (b : Word) : (rev b).length = b.length := by simp [rev]
  rw [g, fixed h, len] at R
  rw [len] at L
  exact v (by rw [len]; omega)

theorem split_last (ne : u ≠ []) : ∃ a P, u = P ++ [a] := by
  cases e : u.reverse with
  | nil => simp at e; contradiction
  | cons a w =>
    exact ⟨a, w.reverse, by simpa using congrArg List.reverse e⟩

theorem triangle (u v : Word) (hu : Red u) (hv : Red v) :
    ∃ L T X Y, (S.ev (u ++ v)).val = L ++ T ∧ u = L ++ X ∧ v = Y ++ T := by
  by_cases h : Red (u ++ v)
  · exact ⟨u, v, [], [], fixed h, (List.append_nil _).symm, rfl⟩
  cases v with
  | nil => exact False.elim (h (by simpa using hu))
  | cons b v =>
    obtain ⟨a, P, e⟩ : ∃ a P, u = P ++ [a] := by
      have ne : u ≠ [] := by intro f; rw [f, List.nil_append] at h; exact h hv
      exact split_last ne
    subst u
    have c : opp a = b := by
      apply Classical.byContradiction
      intro ne
      have r : Red ([a] ++ b :: v) := ⟨ne, hv⟩
      exact h (hu.join r (by simp))
    subst b
    obtain ⟨L, T, X, Y, d, eq, k⟩ := triangle P v hu.left hv.tail
    have same : S.ev (P ++ [a] ++ opp a :: v) = S.ev (P ++ v) := by
      rw [List.append_assoc, S.ev_append, S.ev_append]
      change S.ev P * (S.gen a * (S.gen (S.bar a) * S.ev v)) = _
      rw [S.gen_bar, mul_inv_left, S.ev_append]
    refine ⟨L, T, X ++ [a], opp a :: Y, by rw [same, d], ?_, ?_⟩
    · rw [eq, List.append_assoc]
    · rw [k]; rfl
termination_by v.length

open Odd (binary)

private theorem positive {w : Word} (h : ∀ a ∈ w, a.2 = true) : Red w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨?_, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩
    cases w with
    | nil => trivial
    | cons b w =>
      intro e
      have f := congrArg Prod.snd e
      have ha := h a (by simp)
      have hb := h b (by simp)
      change (!a.2) = b.2 at f
      simp [ha, hb] at f

theorem red_binary (i : Nat) : Red (binary i) := by
  apply positive
  intro a h
  obtain ⟨j, k, rfl⟩ := List.getElem_of_mem h
  rw [Odd.binary_at i j k]

end Paths.Free

/- The old path calculus in the tree, independently of the grading. -/
namespace Paths.Free
open Odd (Word Letter opp)

variable [T₀ : Turns]

theorem cover_tree (x y : FG) (P U T : Word) (ne : U ≠ [])
    (e : (x * y).val = P ++ wpow U (T₀.f+3) ++ T) :
    (∃ a R B, U = a :: R ∧ x.val = P ++ a :: B) ∨
    (∃ R a B, U = R ++ [a] ∧ y.val = B ++ a :: T) := by
  obtain ⟨L, F, X, Y, h, i, j⟩ := triangle x.val y.val x.property y.property
  rw [S.ev_append, pref_ev, pref_ev, e] at h
  by_cases c : P.length < L.length
  · left
    cases U with
    | nil => contradiction
    | cons a u =>
      have g : P ++ [a] ++ (u ++ wpow (a :: u) (T₀.f+2) ++ T) = L ++ F := by
        simpa only [wpow_succ, List.append_assoc, List.cons_append, List.nil_append] using h
      obtain ⟨M, d, _⟩ := prefix_cut g (by simp; omega)
      exact ⟨a, u, M ++ X, rfl, by rw [i, d]; simp⟩
  right
  obtain ⟨b, v, eq⟩ := split_last ne
  subst U
  have g : L ++ F = P ++ wpow (v ++ [b]) (T₀.f+2) ++ v ++ (b :: T) := by
    rw [← h, wpow_succ' _ (T₀.f+2)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have l := congrArg List.length h
  simp only [List.length_append, length_wpow, List.length_cons, List.length_nil] at l
  have sz : (T₀.f+3) * (v.length + (0 + 1)) = (T₀.f+1) * (v.length + (0 + 1)) + 2 * (v.length + (0 + 1)) := by rw [← Nat.add_mul]
  obtain ⟨M, d, _⟩ := suffix_cut g (by rw [List.length_cons]; omega)
  exact ⟨v, b, Y ++ M, rfl, by rw [j, d, List.append_assoc]⟩

theorem deep_tree (x y : FG) (P U T : Word) (ne : U ≠ [])
    (e : (x * y).val = P ++ wpow U (T₀.f+3) ++ T) :
    (∃ a R B, U = a :: R ∧ x.val = (P ++ U) ++ a :: B) ∨
    (∃ R a B, U = R ++ [a] ∧ y.val = B ++ a :: T) := by
  obtain ⟨L, F, X, Y, h, i, j⟩ := triangle x.val y.val x.property y.property
  rw [S.ev_append, pref_ev, pref_ev, e] at h
  by_cases c : P.length + U.length < L.length
  · left
    cases U with
    | nil => contradiction
    | cons a u =>
      have g : (P ++ (a :: u)) ++ [a] ++ (u ++ wpow (a :: u) (T₀.f+1) ++ T) = L ++ F := by
        simpa only [wpow_succ, List.append_assoc, List.cons_append, List.nil_append] using h
      obtain ⟨M, d, _⟩ := prefix_cut g (by simp; simp at c; omega)
      exact ⟨a, u, M ++ X, rfl, by rw [i, d]; simp⟩
  right
  obtain ⟨b, v, eq⟩ := split_last ne
  subst U
  simp only [List.length_append, List.length_singleton] at c
  have g : L ++ F = P ++ wpow (v ++ [b]) (T₀.f+2) ++ v ++ (b :: T) := by
    rw [← h, wpow_succ' _ (T₀.f+2)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have l := congrArg List.length h
  simp only [List.length_append, length_wpow, List.length_cons, List.length_nil] at l
  have sz : (T₀.f+3) * (v.length + (0 + 1)) = (T₀.f+1) * (v.length + (0 + 1)) + 2 * (v.length + (0 + 1)) := by rw [← Nat.add_mul]
  obtain ⟨M, d, _⟩ := suffix_cut g (by rw [List.length_cons]; omega)
  exact ⟨v, b, Y ++ M, rfl, by rw [j, d, List.append_assoc]⟩

theorem splice_tree {P U T Q T' : Word} (ne : U ≠ [])
    (h : Red (P ++ wpow U (T₀.f+3) ++ T)) (l : Red (Q ++ wpow U (T₀.f+3) ++ T'))
    {k : Nat} (hk : T₀.f+3 ≤ k) : Red (P ++ wpow U k ++ T') := by
  have b := h.left.right
  have s : Red (P ++ U) := by
    have z := h.left
    rw [wpow_succ _ (T₀.f+2), ← List.append_assoc] at z
    exact z.left
  have t : Red (U ++ T') := by
    rw [wpow_succ' _ (T₀.f+2), List.append_assoc, List.append_assoc] at l
    exact l.right.right
  have a : Red (U ++ U) := by
    rw [wpow_succ _ (T₀.f+2), wpow_succ _ (T₀.f+1), ← List.append_assoc] at b
    exact b.left
  have first : Red (P ++ wpow U k) := by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [wpow_succ, ← List.append_assoc]
    exact s.join (a.powers ne (i + 1)) ne
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [wpow_succ', ← List.append_assoc] at first ⊢
  exact first.join t ne

def tree (laps : Word → Prop) (ne : ∀ u, laps u → u ≠ [])
    (inv : ∀ u, laps u → laps (rev u)) : Old S where
  e := T₀.f+2
  e_pos := by omega
  pref := Subtype.val
  ev_pref := pref_ev
  pref_one := rfl
  pref_inv := fun g => run_fixed (red_rev g.property)
  Lap := laps
  lap_ne := ne
  lap_inv := inv
  direction := fun u l => .inl (fun x y p t => deep_tree x y p u t (ne u l))
  cover := fun x y P U T l => cover_tree x y P U T (ne U l)
  splice := fun U _ _ _ _ l h t _ k => fixed (splice_tree (ne U l) (reduced h) (reduced t) k)

end Paths.Free
