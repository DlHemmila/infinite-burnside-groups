import InfiniteBurnside.Odd.Frame.Burnside.Clock.Tree
import InfiniteBurnside.Odd.Frame.Burnside.Basis.ThueMorse

set_option autoImplicit false

/-!
# Five laps of a later line, as conditions on a tree of paths

`Wait`: after its birth a line is followed by fewer than `w` further laps of another line.
`Good`: a line whose laps are shown, and still shown one lap of the later line further on.
`Shift`: translation by one lap of the later line. `Five`: five such laps on the path to a target.
-/

namespace NoClock

open Clock (Tree)

variable {N Z : Type}

/-- After the birth of `n` fewer than `w m` further laps of another line `m` follow. -/
structure Wait (T : Tree N Z) (w : N → Int) : Prop where
  big : ∀ n, T.d ≤ w n
  wait : ∀ m n i, m ≠ n → T.d ≤ i → T.agree (T.e m) (T.e n) (T.cut m (i + w m)) →
    T.cut m i ≤ T.b n

def lo (T : Tree N Z) (w : N → Int) (n : N) : Int := T.cut n (T.d + w n)
def hi (T : Tree N Z) (w : N → Int) (n : N) : Int := T.cut n (T.d + 2 * w n)

variable {T : Tree N Z} {w : N → Int} {ω : Nat → Bool} {R : Nat → N} {M : Nat → Int} {g : Nat}

/-- The path to `z` shows `d + w` laps of `n` that start after `B`, and it still shows
them one lap `v` later. -/
def Good (T : Tree N Z) (w : N → Int) (z : Z) (B E v : Int) (n : N) : Prop :=
  B < T.σ n ∧ T.agree z (T.e n) (lo T w n) ∧ lo T w n + v ≤ E

/-- Translation by one lap `v` of a later line, on the lines which the path to `z`
shows between `B` and `E`. -/
structure Shift (T : Tree N Z) (w : N → Int) (z : Z) (B E v : Int) (h : N → N) : Prop where
  wt : ∀ n, w (h n) = w n
  move : ∀ n, Good T w z B E v n → T.σ (h n) = T.σ n + v ∧ T.a (h n) = T.a n + v ∧
    T.p (h n) = T.p n ∧ T.agree z (T.e (h n)) (lo T w n + v)
  back : ∀ n, B + v < T.σ n → T.agree z (T.e n) (lo T w n) → lo T w n ≤ E →
    ∃ n₀, h n₀ = n ∧ Good T w z B E v n₀
  twin : ∀ n m, Good T w z B E v n → Good T w z B E v m → T.cut n T.d ≤ T.b m →
    (T.agree (T.e (T.rev m)) (T.e n) (hi T w n) ↔
      T.agree (T.e (T.rev (h m))) (T.e (h n)) (hi T w n + v))

/-- Five laps of a later line on the path to `z`. They start at `o`, and the path from `X⁻`
shows them from `B` on. If they are read from `X⁻`, then `B = o`. If they are read from
the other end of `X`, the first laps can be hidden behind the turn of the two paths. -/
structure Five (T : Tree N Z) (w : N → Int) (z : Z) (o v B : Int) : Prop where
  pos : 0 < v
  dep : T.D z < o + 3 * v
  from_o : o ≤ B
  /-- none of the last three laps lies on one line -/
  lap₂ : ∀ n, T.agree z (T.e n) (o + 3 * v) → ¬ T.σ n ≤ o + 2 * v
  lap₃ : ∀ n, T.agree z (T.e n) (o + 4 * v) → ¬ T.σ n ≤ o + 3 * v
  lap₄ : ∀ n, T.agree z (T.e n) (o + 5 * v) → ¬ T.σ n ≤ o + 4 * v
  /-- lap four is not between a birth and the start of the run -/
  mark : ∀ n, T.agree z (T.e n) (o + 5 * v) → T.b n ≤ o + 3 * v → ¬ o + 4 * v ≤ T.σ n
  /-- a run with `d + w` laps that starts after two laps is visible one lap earlier -/
  seen : ∀ n, o + 2 * v < T.σ n → T.agree z (T.e n) (lo T w n) → lo T w n ≤ o + 5 * v →
    B + v < T.σ n
  /-- the hidden part after the departure has no mark -/
  free : B = o ∨ ∀ n, T.D z < T.cut n T.d → T.agree z (T.e n) (T.cut n (2 * T.d)) →
    B < T.cut n (2 * T.d)
  shift : ∃ h, Shift T w z B (o + 5 * v) v h

end NoClock
