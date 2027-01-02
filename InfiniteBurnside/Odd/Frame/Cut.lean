import InfiniteBurnside.Odd.Frame.SafeCut
set_option autoImplicit false

namespace NoClock
open Clock (Tree)

variable {N Z : Type} {T : Tree N Z} {w : N → Int} {φ : Int → Int} {p : Z → Int}
    {z u : Z} {t : Int}

/-- A cut controlling completed runs. Only the *last* completed run
can be relevant. No recursion on the length of the history is needed. -/
def Before (T : Tree N Z) (L : Int) (z : Z) (t m : Int) : Prop :=
  ∀ n k, T.cut n L ≤ k → k < t → T.agree z (T.e n) k → k ≤ m

end NoClock
