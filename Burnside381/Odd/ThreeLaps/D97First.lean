import Burnside381.Odd.ThreeLaps.D97Row

/-! D1 and D2. The outside observer, and the case of one common point. -/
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
    (H : Range97 K h) (E : Screen97 K h X a b u c) (inside : ¬ LeftLine K.low a b P X)
include B H E inside

/-- A foreign observer seeing twenty laps has a 36-lap representative
strictly before the first translate. Inside excludes cutting the left edge. -/
theorem earlier (ne : f.X ≠ X) (op : f.B.front 20 (C.pt c.1)) :
    36 ≤ k ∧ f.B.closes (C.ln X.1).back (k-5) := by
  have d := H.six
  have top := H.top
  have sz := B.run.size
  have fk := B.pf.count
  have F := B.left d
  obtain ⟨y,name,yk⟩ := (E.heavy H F ne op).tile
  have diff : f.X ≠ y.X := fun e => ne (e.trans name)
  have l : y.B.st < f.B.st := by
    apply Nat.lt_of_not_ge
    intro le
    have ends := Mounted.ordered d diff (by omega) (by omega) le
    have w : C.Way X.1 y.B.L := by rw [←name]; exact y.way
    have sh := Mounted.sees_before H.fr H.loss d diff (by omega) (by omega)
      (Nat.le_of_lt ends.2) y.way
    exact E.screen H F ne w (sh.down (by omega))
  have lo : P.length ≤ y.B.st := by
    have := K.top_ge
    apply Nat.le_of_not_gt
    intro bad
    have w : C.Way X.1 y.B.L := by rw [←name]; exact y.way
    exact inside ⟨_,_,_,w,y.B.str.mono (by omega),Nat.le_of_lt bad⟩
  have hi : y.B.en ≤ P.length + m*v := by
    have := (Mounted.ordered d diff.symm (by omega) (by omega) (Nat.le_of_lt l)).2
    have := B.ends
    have := B.shifts
    omega
  have base := B.base
  rw [←List.append_assoc] at base
  have eq := within_strip (base.symm.trans y.B.word) lo (by rw [length_wpow];exact hi)
  rw [length_wpow,yk] at eq
  obtain ⟨big,per⟩ := B.peak _ (y.way.cur y.X.2) _ eq
  rw [y.B.L.length_V,←B.pf.period] at per
  refine ⟨big,?_⟩
  rw [←fk]
  exact Mounted.sees_after5 H.fr d diff.symm (by omega) (by omega) (Nat.le_of_lt l) per
    (by rw [name];exact .inl rfl)

/-- At k = 36 the two k−5 cuts intersect in exactly 26 laps. -/
theorem owns_first (op : f.B.front (k-5) (C.pt c.1)) : f.X = X := by
  have d := H.six
  have top := H.top
  have sz := B.run.size
  have fk := B.pf.count
  apply Classical.byContradiction
  intro ne
  obtain ⟨big,cl⟩ := B.earlier H E inside ne (f.B.less (by omega) op)
  exact E.spent.price_far.2 (f.B.lock K (by omega) f.way ne cl op
    (by omega) (by omega) (by omega)).symm

/-- Any prefix that reaches the middle has traversed the first run. -/
theorem owns_of_middle {r : Nat} (op : g.B.front r (C.pt c.1)) : f.X = X :=
  B.owns_first H E inside (f.B.less (by rw [B.pf.count];omega) ((B.left H.six).before.fwd op))

theorem big_of_eleven (op : g.B.front 11 (C.pt c.1)) : 36 ≤ k :=
  E.own H (B.left H.six) (B.owns_of_middle H E inside op) op

/-- One positive test forces ownership. At least one lap must remain
when the opposite cut fails at 31 and k ≥ 36. -/
theorem owns_of_cap (big : 36 ≤ k) (cap : ¬ g.B.rear 31 (C.pt c.1)) : f.X = X := by
  have d := H.six
  have de : O.d = O.e+1 := rfl
  have := B.pg.count
  exact B.owns_of_middle H E inside
    ((g.B.split H.fr (i:=1) (j:=31) (by decide) (by decide) (by omega) _).resolve_right cap)

/-- U. One point with both prices forces the upper range and both outer
identities. This does not assume that the original chain had two turns. -/
theorem one (E' : Screen97 K h Z b a z c) (inside' : ¬ RightLine K.low a b D Z) :
    36 ≤ k ∧ f.X = X ∧ t.X = Z := by
  have sz := B.run.size
  have gk := B.pg.count
  have big : 36 ≤ k := by
    rcases g.B.split9 H.fr H.loss H.six (i:=11) (j:=11) (by decide) (by decide) (by omega) (C.pt c.1)
      with l|r
    · exact B.big_of_eleven H E inside l
    · exact B.flip.big_of_eleven H E' inside' (g.B.flip_front.mpr r)
  exact ⟨big, B.owns_of_cap H E inside big (fun op => E'.cap31 H (B.right H.six) (g.B.flip_front.mpr op)),
    B.flip.owns_of_cap H E' inside' big (fun op => E.cap31 H (B.left H.six) (g.B.flip_rear.mp op))⟩

end DRow97
end Paths.Scene.Measure
