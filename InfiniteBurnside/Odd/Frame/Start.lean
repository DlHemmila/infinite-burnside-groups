import InfiniteBurnside.Odd.Frame.Burnside.Free.Grading
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Limit

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The initial stage and the safe words

The free tree starts the induction. Separation is the main assertion.
The binary prefixes witness infinitude because their lengths recover
their indices.
-/

namespace Paths.Free

noncomputable def start [T₀ : Turns] (n : Nat) : Level n 0 where
  G := FG
  S := S
  O := first
  clock := rfl
  law := period_tree n
  plan := grading
  wide := fun _ _ l => (show Lap _ from l).1.pos

end Paths.Free

namespace Odd

/-- A freely reduced word with no contiguous kth power of a nonempty word. -/
def Safe (k : Nat) (w : Word) : Prop :=
  Paths.Free.Red w ∧ ∀ U : Word, U ≠ [] → ¬ Contains w (copies U k)

theorem safe_binary (i : Nat) : Safe 3 (binary i) :=
  ⟨Paths.Free.red_binary i, binary_cube_free i⟩

end Odd
