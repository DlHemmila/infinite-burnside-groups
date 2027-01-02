import InfiniteBurnside.Odd.Frame.AllLaps

/-!
# No excursion at a single shared lap

`Separated` says that no whole later lap lies in the overlap of `a → b` and `o → a`. `Covered` is stronger. Two preferred ways `a → v = X U Q` and
`o → b = K U C` contain the same directed lap `U` at the same place. Cross from the first one to the second one at this single lap. The word `X U C` leads from
`a` to `b`, but in general it is not preferred. If it begins as the preferred word from `a` to `b` does up to some cut, and ends as this word does from the same
cut on, then it is this word. With an empty preferred word, `a = b`, this is `Separated`.

In the free group it is clear, since `X U C` is reduced. That it is handed on to the next stage is proved in `Odd/Cover/Cover93`.
-/

set_option autoImplicit false

namespace Paths.NoReturn
variable {A G : Type} [Grp G] {S : Gens G A} {O : Old S}

/-- **The rule for a covered path.** `L` is the part of the preferred word of `a → b` before the cut, `M` the part behind it. -/
def Covered (O : Old S) : Prop :=
  ∀ {U X Q K C L M Y Z : List A} {a v o b : G}, O.Lap U →
    O.pref (a⁻¹ * v) = X ++ U ++ Q → O.pref (o⁻¹ * b) = K ++ U ++ C →
    a * S.ev X = o * S.ev K →
    O.pref (a⁻¹ * b) = L ++ M → X ++ U ++ C = L ++ Y → X ++ U ++ C = Z ++ M →
    X ++ U ++ C = L ++ M

/-- The word crossed at the lap leads from the first source to the second target. -/
theorem crossed {U X K C : List A} {a o b : G} (right : O.pref (o⁻¹ * b) = K ++ U ++ C) (eq : a * S.ev X = o * S.ev K) :
    S.ev (X ++ U ++ C) = a⁻¹ * b := by
  have h := O.ev_pref (o⁻¹ * b)
  rw [right, S.ev_append, S.ev_append] at h
  apply mul_left_cancel (a := a)
  rw [S.ev_append, S.ev_append, ← mul_assoc, ← mul_assoc, eq, mul_assoc o, mul_assoc o, h]; group

/-- `Covered` contains the rule of no overlap. -/
theorem Covered.separated (h : Covered O) : Separated O := by
  intro U X Q K C a b o lap left right eq
  have e : O.pref (a⁻¹ * a) = [] ++ [] := by rw [inv_mul, O.pref_one]; rfl
  have nil := h (L := []) (M := []) (Y := X ++ U ++ C) (Z := X ++ U ++ C) lap left right eq e rfl (List.append_nil _).symm
  simp only [List.append_nil, List.append_eq_nil_iff] at nil
  exact O.lap_ne _ lap nil.1.2

/-- In the free group the crossed word is reduced, so it is the preferred word without any condition on a cut. -/
theorem initial_covered (F : Old Free.S) (read : ∀ x, F.pref x = x.val) : Covered F := by
  intro U X Q K C L M Y Z a v o b lap left right eq cut _ _
  have h := crossed right eq
  rw [read] at left right
  have l : Free.Red (X ++ U ++ Q) := left ▸ (a⁻¹ * v).property
  have r : Free.Red (K ++ U ++ C) := right ▸ (o⁻¹ * b).property
  rw [List.append_assoc] at r
  have glued := Free.fixed (l.left.join r.right (F.lap_ne _ lap))
  rw [h] at glued
  rw [← cut, read]
  exact glued.symm

end Paths.NoReturn
