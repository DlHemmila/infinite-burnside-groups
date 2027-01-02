import InfiniteBurnside.Odd.Frame.SafeCut
import InfiniteBurnside.Odd.Frame.RootReal
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.GatePair
import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Position

set_option autoImplicit false
namespace Paths.Scene

/-- Birth is all the short-word argument needs from the earlier history. -/
def BirthBound {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X : α} (hX : C.line X)
    (L : Int) (p : C.Dest X → Int) : Prop :=
  ∀ {z u : C.Dest X} {t m : Int}, (tree hX).agree z u t → (tree hX).D z < t →
    p z ≠ p u → (tree hX).D z ≤ m → NoClock.Before (tree hX) L z t m →
    ∃ n, (tree hX).agree z ((tree hX).e n) t ∧ (tree hX).b n ≤ m

/-- A single family of readings. The first requirement comes from Policy.good.
The other four are the exact forms of the motion, root, birth and display laws
used below. This is an explicit parameter, not a postulate. -/
class ReadingModel where
  /-- the lowest and the highest gate, for each number of laps -/
  low : Nat → Nat
  top : Nat → Nat
  gates : ∀ d, 6 ≤ d → 2 * d + 3 ≤ low d ∧ low d + 2 * d ≤ top d + 2
  pick : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] (C : Scene R α), 6 ≤ O.d → Policy C
  at_low : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] (C : Scene R α) (d : 6 ≤ O.d), (pick C d).low = low O.d
  at_top : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] (C : Scene R α) (d : 6 ≤ O.d), (pick C d).top = top O.d
  motion : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] {C : Scene R α}
    {X : α} {g : G} {f : α → α} (d : 6 ≤ O.d), Moves C g f → C.line X →
    ∀ {u : Int}, Line.Trans g (C.ln X) (C.ln (f X)) u → ∀ {z : α}, z ≠ X →
      (pick C d).cash (f X) (f z) =
        (pick C d).cash X z - u * ((200:Nat) * (C.ln X).p)
  gate : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] {C : Scene R α}
    {X : α} (d : 6 ≤ O.d) (hX : C.line X) {z : C.Dest X},
    (pick C d).val hX z ≠ (C.ln X).kap 200 ((tree hX).D z) →
    ∃ n, NoClock.Root (tree hX) n ∧ NoClock.TwoGates (tree hX) (pick C d).low (pick C d).top n z
  birth : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] {C : Scene R α}
    {X : α} (d : 6 ≤ O.d) (hX : C.line X), BirthBound hX (pick C d).low ((pick C d).val hX)
  display : ∀ {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} [Ungapped O] {C : Scene R α} {X : α}
    (d : 6 ≤ O.d), C.Full → (∀ t, ∃ f, Moves C t f) → C.line X →
    ∀ {V : List A}, O.Lap V → ¬ R.Cur V → (∃ P T, O.Pref (P ++ wpow V O.d ++ T)) →
    ∀ {x : Line O}, x = C.ln X ∨ x = (C.ln X).rev →
    ∀ {Y Z : α}, Y ≠ X → Z ≠ X → ∀ {u u' : Nat → G}, C.At Y u → C.At Z u' →
    ∀ g : G, (∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x V g (u j)) →
    (∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x V g (u' j)) →
    (pick C d).grid X Y = (pick C d).grid X Z

/-- **The size of the exponent.** `size` is what the frame needs: a line that is `h + 1` laps away loses `d + 3` laps to the price and `d + 3` laps to the
departure, and it still shows the highest gate (`f + 2 L ≤ h + 1` in `Views.Fit`). `cap` bounds the highest gate. `turn` is used only for the choice of a lift
with small angles (`Bend`): five units are less than half a turn. With six laps and the gates 15, 20, 25 all this is `93 ≤ n`. -/
structure Room [M : ReadingModel] (d : Nat) (n : Int) : Prop where
  size : 2 * (2 * d + 9 + M.top d : Int) + 1 ≤ n
  cap : M.top d ≤ 4 * d + 8
  turn : 5 * (d + 6 + M.top d : Int) < 2 * n

end Paths.Scene
