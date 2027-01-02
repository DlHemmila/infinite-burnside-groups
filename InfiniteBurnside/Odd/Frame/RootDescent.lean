import InfiniteBurnside.Odd.Frame.RootPast

set_option autoImplicit false

/-! # Lines born on `X` -/

namespace NoClock

open Clock (Tree)

variable {N Z : Type}

variable {T : Tree N Z} {w : N → Int} {S : Z → Int → Int → Prop}

variable {ω : Nat → Bool} {R : Nat → N} {M : Nat → Int} {g : Nat}

/-- `n` is born on `X`: its two ends leave `X` at different places, or before its birth ends. -/
def Root (T : Tree N Z) (n : N) : Prop := T.b n ≤ T.D (T.e n)

end NoClock
