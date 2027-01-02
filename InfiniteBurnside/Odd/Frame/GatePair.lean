import InfiniteBurnside.Odd.Frame.Cut
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NoClock
open Clock (Tree)
variable {N Z : Type} {T : Tree N Z} {w : N → Int} {S : Z → Int → Int → Prop}
    {R : Nat → N} {M : Nat → Int} {ω : Nat → Bool} {g k : Nat}
    {c : Nat → N} {n m : N} {z : Z}

/-- The selected direction of the first root is read to the high gate,
or a second direction leaving it between the gates is read to the low
gate. This is a conclusion about the actual link, irrespective of which
identifications were used to give the reading. -/
def TwoGates (T : Tree N Z) (L H : Int) (n : N) (z : Z) : Prop :=
  T.agree z (T.e n) (T.cut n H) ∨
  ∃ m, m ≠ n ∧ T.cut n L ≤ T.b m ∧ T.b m < T.cut n H ∧
    T.agree (T.e (T.rev m)) (T.e n) (T.cut n H) ∧
    T.agree z (T.e m) (T.cut m L)

end NoClock
