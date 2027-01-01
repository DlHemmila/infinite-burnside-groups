import Burnside381.Odd.Frame.Pair157

set_option autoImplicit false
namespace Paths
open Tight
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}

namespace Scene

namespace Measure
/-- The triangle law for `d` laps. The other two sides of a
preferred triangle jointly see the first letter of the second lap
or the last letter of the penultimate lap, with the attached tail. -/
def Flank {A : Type} (V P D L N : List A) : Prop :=
  (∃ x W T, V = x :: W ∧ L = P ++ V ++ x :: T) ∨
  (∃ W y T, V = W ++ [y] ∧ N = T ++ y :: (V ++ D))

def Both7 (pref : G → List A) (d : Nat) (V : List A) : Prop :=
  ∀ g h P D, pref (g*h) = P ++ wpow V d ++ D → Flank V P D (pref g) (pref h)

def Framed (O : Old S) : Prop :=
  ∀ V, O.Lap V → Both7 O.pref O.d V

end Measure

/-- The rule of `d` laps, and the gap between the two ends of a line which
follows from it. -/
class Ungapped (O : Old S) : Prop where
  framed : Measure.Framed O
  exclude : ∀ (m : Line O) (f : Nat → G), ¬ m.Gate f

end Scene
end Paths
