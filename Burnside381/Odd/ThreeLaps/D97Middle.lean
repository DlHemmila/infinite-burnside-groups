import Burnside381.Odd.ThreeLaps.D97First
import Burnside381.Odd.ThreeLaps.D97Shift

/-! D3. The two actual endpoints force the middle translate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
namespace Paths.Scene.Measure
open Pin
open Tight (dst)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b u z c c' : Point C} {X Y Z : Observer C}
    {K : Policy C} {h : Int} {L : Line O} {k v m i j : Nat} {P D U : List A} {w : Int → A} {s : Int}
    {f g t : Mounted C (C.pt a.1) (C.pt b.1)}
variable {y : Mounted C (C.pt a.1) (C.pt b.1)}

namespace DRow97
variable [Ungapped O] [Narrow O] (B : DRow97 a b u z P w v D U k s m i j f g t)
    (H : Range97 K h) (Q : (views111 K).Points h a b X Y Z c c')
include B H Q

/-- A mark of Y on the left of the middle would be seen from the
right at k−9 or better. Eleven suffice to force the upper range.
We must handle Y equal to the first translate before translating. -/
theorem no_left (full : C.Full) (E' : Screen97 K h Z b a z c')
    (inside' : ¬ RightLine K.low a b D Z)
    (name : y.X = Y) (yk : 15 ≤ y.B.k) (ng : y.X ≠ g.X) (hi : y.B.st ≤ g.B.st) :
    False := by
  have d := H.six
  have top := H.top
  have sz := B.run.size
  have fk := B.pf.count
  have gk := B.pg.count
  have F := B.left d
  have G' := B.right d
  have right : g.B.flip.front (k-9) (C.pt c'.1) := by
    apply Points.front97 Q.flip H _ (by change k-9 ≤ g.B.k; omega)
    intro N way
    have w : C.Way y.X.1 N := by rw [name]; exact way
    rw [show k-9 = g.B.k-9 by omega]
    exact (g.B.opens_flip _).mpr
      (Mounted.sees_after H.fr H.loss d ng (by omega) (by omega) hi w)
  have test : g.B.flip.front 11 (C.pt c'.1) := g.B.flip.less (by omega) right
  have big := B.flip.big_of_eleven H E' inside' test
  have owner : t.X = Z := B.flip.owns_of_middle H E' inside' test
  have far : ¬ g.B.flip.front (k-5) (C.pt c'.1) :=
    fun e => E'.cap31 H G' (g.B.flip.less (by omega) e)
  have nf : f.X ≠ y.X := by
    intro e
    apply far
    apply Points.front97 Q.flip H _ (by change k-5 ≤ g.B.k; omega)
    intro N way
    have w : C.Way f.X.1 N := by rw [e,name]; exact way
    rw [show k-5 = g.B.k-5 by omega]
    exact (g.B.opens_flip _).mpr (Mounted.sees_after5 H.fr d F.apart (by omega) (by omega)
      F.before.starts97 (by rw [F.per];omega) w)
  have l : f.B.st < y.B.st := by
    apply Nat.lt_of_not_ge
    intro le
    apply far
    apply Points.front97 Q.flip H _ (by change k-5 ≤ g.B.k; omega)
    intro N way
    have w : C.Way y.X.1 N := by rw [name];exact way
    have cl := Mounted.sees_after H.fr H.loss d nf.symm (by omega) (by omega) le w
    exact (g.B.opens_flip _).mpr ((F.before.rear cl).down (by omega))
  have p := (Mounted.ordered d nf (by omega) (by omega) (Nat.le_of_lt l)).2
  have q := (Mounted.ordered d ng (by omega) (by omega) hi).1
  have w : C.Way t.X.1 (C.ln Z.1) := by rw [owner];exact .inl rfl
  have op := B.clear_middle H full yk p q nf ng w
  -- k−9 ≥ 27. One more lap than the 26 needed to lock the price.
  have out := E'.outside H G'
  exact E'.spent.price_far.2 (g.B.flip.lock K (by omega) g.way.rev out
    ((g.B.closes_flip _).mpr op) right (by change k-9 ≤ g.B.k;omega)
    (Nat.le_refl _) (by change g.B.k+K.top ≤ _;omega)).symm

/-- The one 17-lap witness from A4 suffices. Reverse this very witness
to exclude the other order. This keeps the two prices at c and c' intact. -/
theorem middle (full : C.Full) (E : Screen97 K h X a b u c)
    (E' : Screen97 K h Z b a z c') (inside : ¬ LeftLine K.low a b P X)
    (inside' : ¬ RightLine K.low a b D Z) : g.X = Y := by
  have d := H.six
  have top := H.top
  have half := H.half
  have := B.pg.count
  have := B.run.size
  obtain ⟨y,name,yk⟩ := (Points.middle_run (k:=17) Q H.fit (by omega) (by omega)).tile
  apply Classical.byContradiction
  intro ne
  have ng : y.X ≠ g.X := fun e => ne (e.symm.trans name)
  by_cases e : y.B.st ≤ g.B.st
  · exact B.no_left H Q full E' inside' name (by omega) ng e
  · have le := (Mounted.ordered d ng.symm (by omega) (by omega) (by omega)).2
    have rev : ¬ RightLine K.low b a (S.winv P) X := by
      unfold RightLine
      rwa [S.winv_winv]
    exact B.flip.no_left H Q.flip full E rev (y:=y.flip) name
      (by change 15 ≤ y.B.k; omega) ng (Mounted.flip_order (Nat.le_of_lt le))

/-- With Y on the central copy either of its ends sees at least k−5
of the equal-period outer copy. D1 now identifies its observer. -/
theorem outer (E : Screen97 K h X a b u c) (inside : ¬ LeftLine K.low a b P X)
    (mid : g.X = Y) : f.X = X := by
  have F := B.left H.six
  have fk := F.first
  have gk := F.second
  have := F.size
  apply B.owns_first H E inside
  apply Points.front97 Q H _ (by omega)
  intro N way
  have w : C.Way g.X.1 N := by rw [mid];exact way
  rw [show k-5 = f.B.k-5 by omega]
  have le : f.B.en ≤ g.B.en := by
    have := F.before.order97
    unfold Tile.st Tile.en at *
    omega
  exact Mounted.sees_before5 H.fr H.six F.apart (by omega) (by omega) le
    (by rw [F.per];omega) w

theorem two (full : C.Full) (E : Screen97 K h X a b u c)
    (E' : Screen97 K h Z b a z c') (inside : ¬ LeftLine K.low a b P X)
    (inside' : ¬ RightLine K.low a b D Z) : f.X = X ∧ g.X = Y ∧ t.X = Z := by
  have mid := B.middle H Q full E E' inside inside'
  exact ⟨B.outer H Q E inside mid,mid,B.flip.outer H Q.flip E' inside' mid⟩

end DRow97
end Paths.Scene.Measure
