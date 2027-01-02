import Std

set_option autoImplicit false

/-!
# The numbers for the choice of a lift with small angles

The choice of a lift (`Ridge`) needs a distance with five units less than half a turn. One lap has the length 4, and a unit is `top + d + 6`, so for six laps and the
gates 15, 20, 25 a unit is 37, and `5 * 37 = 185 < 186 = 2 * 93`. The cuts below are what the choice uses. The symmetric test holds from `d + 4` laps on
(`Policy.lap_symmetric`), so the plain distance is enough.
-/

namespace Ridge

/-- The distance of `k` laps is `f k`, with the cuts that the choice of a lift needs. `u` is the unit, `H` half a turn. -/
structure Bend (d top : Nat) (n : Int) where
  f : Int → Int
  u : Int
  H : Int
  odd : n % 2 = 1
  pos : 0 < u
  room : 5 * u < H
  zero : f 0 = 0
  mono : ∀ a b, 0 ≤ a → a ≤ b → f a ≤ f b
  sub : ∀ a b, 0 ≤ a → 0 ≤ b → f (a + b) ≤ f a + f b
  /-- more than one mark is shown -/
  two : ∀ k : Int, 0 ≤ k → 2 * u < f k → 2 * d + 7 ≤ k
  one : ∀ k : Int, 0 ≤ k → k ≤ d + 3 → f k < u
  /-- the highest gate is shown -/
  four : ∀ k : Int, 0 ≤ k → 4 * u < f k → top + d + 7 ≤ k
  three : ∀ k : Int, 0 ≤ k → 3 * u < f k → 3 * d + 10 ≤ k
  sym : ∀ k : Int, 0 ≤ k → 3 * u < 2 * f k → d + 4 ≤ k
  half : ∀ k : Int, 0 ≤ k → (H < f k ↔ n < 2 * k)
  tie : ∀ k : Int, 0 ≤ k → f k ≠ H
  full : ∀ k : Int, n ≤ k → 2 * H ≤ f k

variable {d top : Nat} {n : Int}

/-- The plain distance. Five units are less than half a turn. -/
def Bend.straight (gates : 3 * d + 7 ≤ top) (odd : n % 2 = 1) (big : 5 * (d + 6 + top : Int) < 2 * n) : Bend d top n where
  f k := 4 * k
  u := d + 6 + top
  H := 2 * n
  odd := odd
  pos := by omega
  room := big
  zero := rfl
  mono := by omega
  sub := by omega
  two := by omega
  one := by omega
  four := by omega
  three := by omega
  sym := by omega
  half := by omega
  tie := by omega
  full := by omega

end Ridge
