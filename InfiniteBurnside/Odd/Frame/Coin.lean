import InfiniteBurnside.Odd.Frame.Behind

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}
    {ℓ Y : Line O} {a b x : Point C} {X : Observer C} {w : Int → A} {l r o t : Int} {v : Nat}

def address (X : Observer C) (b : Point C) : C.Dest X.val :=
  ⟨fun _ => C.pt b.val,b.val,point_ne b X,.inl ⟨b.property,rfl⟩⟩

theorem address.dep (X : Observer C) (b : Point C) :
    (tree X.property).D (address X b) = atPoint X b :=
  Dep.unique ((address X b).dep X.property).choose_spec (point_dep X b)

theorem address.cost (K : Policy C) (X : Observer C) (b : Point C) :
    K.lap X.val b.val =
      (K.val X.property (address X b) + (C.ln X.val).p)/(200*(C.ln X.val).p) := by
  unfold Policy.lap
  rw [K.eval X.property (point_ne b X) (.inl ⟨b.property,rfl⟩)]
  rfl

theorem address.lt (K : Policy C) (lt : K.lap X.val x.val < K.lap X.val b.val) :
    K.val X.property (address X x) < K.val X.property (address X b) := by
  rw [address.cost,address.cost] at lt
  apply Int.lt_of_not_ge
  intro bad
  exact Int.not_le_of_gt lt (Int.ediv_le_ediv (by have := (C.ln X.val).p_pos;omega)
    (Int.add_le_add_right bad _))

theorem order_dep (h : raw X b < raw X a) : atPoint X b < atPoint X a := by
  apply Int.lt_of_not_ge
  intro bad
  apply Int.not_le_of_gt h
  apply Line.up_iff.mpr
  exact Int.le_trans bad (Line.up_iff.mp (Int.le_refl ((C.ln X.val).up _)))

end Paths.Scene.Measure
