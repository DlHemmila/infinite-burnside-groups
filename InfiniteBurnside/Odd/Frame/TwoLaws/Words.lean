import InfiniteBurnside.Odd.Frame.TwoLaws.New

set_option autoImplicit false

/-!
# Words of turns at tight lines

`Word f`: `f` is a product of turns at lines that are tight from `o`.  An object is `Good`
when such a product makes it tight.  Turns at good lines are products of this kind.
-/
namespace Sharp
namespace Rot
variable {α : Type} {P : Proj α} (R : Rot P) {o z X Y : α} {f g : α → α} {k : Int}

inductive Word (o : α) : (α → α) → Prop where
  | one : Word o id
  | step (X : α) (k : Int) {f : α → α} : P.line X → P.Tight o X → Word o f →
      Word o (fun z => R.rot X k (f z))

theorem Word.comp (u : R.Word o f) (v : R.Word o g) : R.Word o (fun z => f (g z)) := by
  induction u with
  | one => exact v
  | step X k l t _ ih => exact .step X k l t ih

theorem Word.inv (u : R.Word o f) :
    ∃ g, R.Word o g ∧ (∀ z, g (f z) = z) ∧ (∀ z, f (g z) = z) := by
  induction u with
  | one => exact ⟨id, .one, fun _ => rfl, fun _ => rfl⟩
  | @step X k f l t _ ih =>
    obtain ⟨g, v, e, h⟩ := ih
    refine ⟨_, Word.comp R v (.step X (-k) l t .one), ?_, ?_⟩
    · intro z
      show g (R.rot X (-k) (R.rot X k (f z))) = z
      rw [R.back' l, e]
    · intro z
      show R.rot X k (f (g (R.rot X (-k) z))) = z
      rw [h, R.back l]

theorem Word.line (u : R.Word o f) (z : α) : P.line (f z) ↔ P.line z := by
  induction u with
  | one => exact Iff.rfl
  | step X k l t _ ih => exact (R.line_iff X k _ l).trans ih

/-- A word carries turns along. -/
theorem Word.conj (u : R.Word o f) (lY : P.line Y) (z : α) :
    f (R.rot Y k z) = R.rot (f Y) k (f z) := by
  induction u with
  | one => rfl
  | @step X j f l t w ih =>
    show R.rot X j (f (R.rot Y k z)) = _
    rw [ih]
    exact (R.conj X j (f Y) k (f z) l ((Word.line R w Y).mpr lY)).symm

def Good (o z : α) : Prop := ∃ f, R.Word o f ∧ P.Tight o (f z)

/-- A turn at a good line is a word. -/
theorem Good.word (h : R.Good o Y) (lY : P.line Y) (k : Int) :
    ∃ f, R.Word o f ∧ ∀ z, f z = R.rot Y k z := by
  obtain ⟨f, u, t⟩ := h
  obtain ⟨g, v, e, _⟩ := Word.inv R u
  refine ⟨_, Word.comp R v (.step (f Y) k ((Word.line R u Y).mpr lY) t u), fun z => ?_⟩
  show g (R.rot (f Y) k (f z)) = _
  rw [← Word.conj R u lY, e]

/-- So good objects may be reached through a turn at a good line. -/
theorem Good.turn (h : R.Good o Y) (lY : P.line Y) (k : Int)
    (next : R.Good o (R.rot Y k z)) : R.Good o z := by
  obtain ⟨f, u, e⟩ := Good.word R h lY k
  obtain ⟨g, v, t⟩ := next
  exact ⟨_, Word.comp R v u, by show P.Tight o (g (f z)); rw [e]; exact t⟩

theorem Good.of_none (h : ∀ X, ¬ P.Viol o z X) (no : ¬ P.line o) : R.Good o z := by
  refine ⟨id, .one, fun X lX ne => ?_⟩
  replace ne : X ≠ z := ne
  show P.d X o z < P.H
  have t := R.no_tie lX (P.line_ne no lX) ne.symm
  apply Classical.byContradiction
  intro big
  exact h X ⟨lX, ne, by omega⟩

end Rot
end Sharp
