import InfiniteBurnside.Odd.Frame.GatePair
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NoClock
open Clock (Tree)
variable {N Z : Type} {T : Tree N Z} {w : N → Int} {S : Z → Int → Int → Prop}
    {R : Nat → N} {M : Nat → Int} {ω : Nat → Bool} {g k : Nat}
    {c : Nat → N} {n m : N} {z : Z}

theorem TwoGates.sees {L H : Int} (dL : T.d ≤ L) (LH : L ≤ H) (p : TwoGates T L H n z) :
    T.agree z (T.e n) (T.cut n L) := by
  rcases p with high|⟨m,_,b,_,back,ray⟩
  · exact T.mono _ _ _ _ high (T.cut_mono n LH)
  have first := T.mono _ _ _ _ ray (Int.le_trans b
    (Int.le_trans (Int.le_of_lt (T.early m)) (T.cut_mono m dL)))
  exact T.trans _ _ _ _ first (T.trans _ _ _ _ ((T.birth _ _).mpr b)
    (T.mono _ _ _ _ back (T.cut_mono n LH)))

end NoClock
