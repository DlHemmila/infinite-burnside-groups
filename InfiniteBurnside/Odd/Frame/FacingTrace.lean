import InfiniteBurnside.Odd.Frame.DisplayWords

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}
    {ℓ Y : Line O} {a b x : Point C} {X : Observer C} {w : Int → A} {l r o t : Int} {v : Nat}
variable {s e q : Int} {U J P D H F Y : List A} {A₀ B₀ Z : G}
local notation "M" => wpow U O.d
variable [Ungapped O]
local notation "L" => C.ln X.val
local notation "p₀" => C.pt a.val
local notation "p₁" => C.pt b.val
local notation "p₂" => C.pt x.val

/-- The two ways to see the near end of a reference route.
Behind the observer the price must be lower at the test point. -/
def Faces (K : Policy C) (X : Observer C) (a b x : Point C) (P : List A) : Prop :=
  ∃ q H, H.length ≤ P.length ∧
    ((Str O (C.pt a.val) (C.pt b.val) (C.ln X.val) q O.d H ∧
        K.lap X.val b.val ≠ K.lap X.val x.val) ∨
     (Str O (C.pt a.val) (C.pt b.val) (C.ln X.val).rev q O.d H ∧
        raw X b < raw X a ∧ K.lap X.val x.val < K.lap X.val b.val))

omit [Ungapped O] in
theorem addr_ne (K : Policy C) (change : K.lap X.val b.val ≠ K.lap X.val x.val) :
    K.val X.property (address X b) ≠ K.val X.property (address X x) := by
  intro h
  apply change
  rw [address.cost K X b,address.cost K X x,h]

end Paths.Scene.Measure
