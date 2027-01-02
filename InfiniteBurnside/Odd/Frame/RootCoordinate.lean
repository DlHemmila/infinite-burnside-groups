import InfiniteBurnside.Odd.Frame.RootDescent

set_option autoImplicit false

/-!
# What a reading of a destination has to satisfy

* `ends`: the two ends of a line have one value.
* `freeze`: a path with `H` laps of a line has the value of the line.
* `root`, `trace`: a value other than the departure comes from one line born on `X`, which the
  path follows for `L` laps. It is the larger of the two departures of this line.
-/

namespace NoClock

open Clock (Tree)

variable {N Z : Type} {T : Tree N Z} {w : N → Int} {S : Z → Int → Int → Prop} {ω : Nat → Bool}

/-- A reading of the destinations with these properties. -/
structure Coordinate (T : Tree N Z) (L H : Int) (φ : Int → Int)
    (val : Z → Int) : Prop where
  ends : ∀ n, val (T.e (T.rev n)) = val (T.e n)
  freeze : ∀ z n, T.agree z (T.e n) (T.cut n H) → val z = val (T.e n)
  root : ∀ n, Root T n → val (T.e n) = max (φ (T.D (T.e n))) (φ (T.D (T.e (T.rev n))))
  trace : ∀ z, val z = φ (T.D z) ∨
    ∃ n, Root T n ∧ T.agree z (T.e n) (T.cut n L) ∧ T.D z = T.D (T.e n) ∧ val z = val (T.e n)

variable {φ : Int → Int}

end NoClock
