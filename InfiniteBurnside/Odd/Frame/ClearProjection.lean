import InfiniteBurnside.Odd.Frame.Pair157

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

/-- A path `g * h` contains `m` laps of `V` in a row. If `g` contains the first of them and `h` the last one, then no three laps in a row are missed:
for `m = i + 3 + j`, the first half touches lap `i + 1`, or the second half touches lap `i + 3`. -/
def Keep3 (pref : G → List A) (V : List A) : Prop :=
  ∀ (g h : G) (P D : List A) (m : Nat), pref (g * h) = P ++ wpow V m ++ D →
    P ++ V <+: pref g → V ++ D <:+ pref h → ∀ i j : Nat, m = i + 3 + j →
    (∃ x U T, V = x :: U ∧ pref g = P ++ wpow V i ++ x :: T) ∨
    (∃ U y T, V = U ++ [y] ∧ pref h = T ++ y :: (wpow V j ++ D))

/-- The rule for all laps which occur as a mark (`O.d` times in a row) in some preferred word. Each line has such a lap, and for
the other ones nothing is claimed. -/
def Lost3 (O : Old S) : Prop := ∀ V, O.Lap V → (∃ P T, O.Pref (P ++ wpow V O.d ++ T)) → Keep3 O.pref V

end Measure

/-- The rule of `d` laps, the gap between the two ends of a line which
follows from it, and the smaller gap which follows from the rule of three laps. -/
class Ungapped (O : Old S) : Prop where
  framed : Measure.Framed O
  exclude : ∀ (m : Line O) (f : Nat → G), ¬ m.Gate f
  three : ∀ (m : Line O) (f : Nat → G) (e r : Int), Dep m f e → Dep m.rev f r → -r ≤ m.nextPhase e + 3 * m.p
  lost : Measure.Lost3 O

end Scene
end Paths
