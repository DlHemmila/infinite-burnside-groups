import InfiniteBurnside.Odd.Frame.Corridor

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Clock.Match
open NoClock
variable {N Z N' Z' : Type} {T : Tree N Z} {T' : Tree N' Z'} {sh : Int}
    (F : Match T T' sh)

def opposite : Match T' T (-sh) where
  rel := fun m' m => F.rel m m'
  relZ := fun z' z => F.relZ z z'
  d := F.d.symm
  agree := by
    intro z' z u' u h g c
    rw [Int.add_neg_eq_sub]
    exact (F.agree' h g c).symm
  e := fun h => F.e h
  rev := fun h => F.rev h
  p := fun h => (F.p h).symm
  a := fun h => by have := F.a h; omega
  D := fun h => by have := F.D h; omega
  left := F.right
  right := F.left

end Clock.Match
