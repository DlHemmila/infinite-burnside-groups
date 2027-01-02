import InfiniteBurnside.Odd.Frame.Burnside.Paths.Preferred

set_option autoImplicit false

/-!
# The two invariants of the induction

A period witnesses a failure of the exponent law. Its grade counts how
many rounds remain before it becomes current. We only need the invariants
below to state the starting problem on the free tree.
-/
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

/-- Requirement on an old element that has not acquired the exponent law. -/
def Old.Carries (O : Old S) (z : G) : Prop :=
  ∃ (U W Z : List A) (a : G) (m : Nat), O.Lap U ∧
    O.Pref (W ++ wpow U O.d ++ Z) ∧ 0 < m ∧ z * a = a * gpow (S.ev U) m

def Old.Periods (O : Old S) (n : Nat) : Prop := ∀ z : G, gpow z n ≠ 1 → O.Carries z

/-- Grade zero is current. Every positive grade contains a mark of
the preceding grade. The rules are invariant under reversal. -/
structure Grades (O : Old S) where
  clean : ∀ P T Q : List A, O.Pref (P ++ T ++ Q) → T = S.winv T → T = []
  ht : List A → Nat
  rev : ∀ U, O.Lap U → ht (S.winv U) = ht U
  bare : ∀ U, O.Lap U → ∀ X Y Y', X ≠ [] → Y ≠ [] → U = X ++ Y → U = Y' ++ X → False
  phase : ∀ X Y, O.Lap (X ++ Y) → O.Lap (Y ++ X) → X ++ Y = Y ++ X
  shorter : ∀ U V, O.Lap U → O.Lap V → ht U = ht V → U.length < V.length →
    ∀ k X Y, wpow V k ≠ X ++ wpow U O.d ++ Y
  prev : ∀ U, O.Lap U → 0 < ht U →
    ∃ V X Y, O.Lap V ∧ ht U = ht V + 1 ∧ U = X ++ wpow V O.d ++ Y

end Paths
