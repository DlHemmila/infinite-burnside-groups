import InfiniteBurnside.Odd.Frame.NoReturn
import InfiniteBurnside.Odd.Frame.Burnside.Free.Reduction
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Step

/-!
Statement (O) of docs/odd.md, including laps which have no
visible mark. The step takes the data of a single filling and does
not assume (O) in the old group.
-/

set_option autoImplicit false

namespace Paths.NoReturn
variable {A G G' α : Type} [Grp G] [Grp G'] {S : Gens G A} {S' : Gens G' A}
    {O : Old S} {N : Old S'} {P : Sharp.Proj α} {T : Sharp.Rot P}

def Separated (O : Old S) : Prop :=
  ∀ {U X Q K C : List A} {a b o : G}, O.Lap U →
    O.pref (a⁻¹ * b) = X ++ U ++ Q → O.pref (o⁻¹ * a) = K ++ U ++ C →
    a * S.ev X ≠ o * S.ev K

/-- Initial group. Joining reduced words along a common nonempty word
leaves a nonempty reduced word. No mark-size hypothesis is used. -/
theorem initial (F : Old Free.S) (read : ∀ x, F.pref x = x.val) : Separated F := by
  intro U X Q K C a b o lap left right eq
  have h := F.ev_pref (o⁻¹ * a)
  rw [right, Free.S.ev_append, Free.S.ev_append] at h
  have close : Free.S.ev (X ++ U ++ C) = 1 := by
    apply mul_left_cancel (a := a)
    rw [Free.S.ev_append, Free.S.ev_append, ← mul_assoc, ← mul_assoc, eq]
    rw [mul_assoc o, mul_assoc o, h]; group
  rw [read] at left right
  have l : Free.Red (X ++ U ++ Q) := left ▸ (a⁻¹ * b).property
  have r : Free.Red (K ++ U ++ C) := right ▸ (o⁻¹ * a).property
  rw [List.append_assoc] at r
  have glued := Free.fixed (l.left.join r.right (F.lap_ne _ lap))
  rw [close] at glued
  change [] = X ++ U ++ C at glued
  have nil := glued.symm
  simp only [List.append_eq_nil_iff] at nil
  exact F.lap_ne _ lap nil.1.2

/-- The old grading supplies an internal current mark for every
remaining lap, whether or not its own mark occurs. -/
theorem of_grades (t : Grades O) (J : Pass t.ranks N T) : Separated N := by
  intro U X Q K C a b o u left right
  obtain ⟨old,late⟩ := J.later U u
  obtain ⟨V,I,W,v,zero,eq⟩ := t.inside U old
    (Nat.pos_of_ne_zero (fun h => late ⟨old,h⟩))
  exact at_address_of_inside J u ⟨V,I,W,⟨v,zero⟩,eq⟩ left right

end Paths.NoReturn
