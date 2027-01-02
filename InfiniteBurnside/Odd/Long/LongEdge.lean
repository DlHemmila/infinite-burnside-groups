import InfiniteBurnside.Odd.Long.LongC1

/-! C2. Clipping an outside occurrence and forcing the deciding side. -/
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

namespace Rail97

/-- Discard the first lap even when the cut did not clip it.
The k−1 retained laps end no later than the first inner placement starts. -/
theorem clipped (l : Rail97 a b u k) (full : C.Full) (d : O.d = 6) :
    ∃ e : Mounted C (C.pt a.1) (C.pt b.1), e.B.L.V = l.U ∧ e.B.k = k-1 ∧
      l.P.length ≤ e.B.st ∧ e.B.Before l.f.B := by
  exact l.run.clipped full (by have := l.side.size;omega) (by decide : 2 ≤ 6) l.base l.first

theorem under30 (l : Rail97 a b u k) (short : Short R l.w 30) : k < 30 := by
  apply Nat.lt_of_not_ge
  intro bad
  have := l.side.second
  obtain ⟨p,pow⟩ := l.inside l.g (j:=30) (by omega) l.starts.2 l.ends
  exact short _ (l.g.way.cur l.g.X.2) p pow

variable [Ungapped O] [Narrow O]
variable (l : Rail97 a b u k) (H : Range97 K h) (E : Screen97 K h X a b u c)

include H E in
/-- A high left cut and equality of the first tile with the observer
are incompatible with a short periodic word. -/
theorem outside_short (short : Short R l.w 30) (hi : l.g.B.front 11 (C.pt c.1)) :
    l.f.X ≠ X := by
  intro e
  have := E.own H l.side e hi
  have := l.under30 short
  omega

include H E in
/-- Reaching the second tile traverses the first one. No deciding
source can also see the whole first tile towards b. -/
theorem obstruct (ne : l.f.X ≠ X) (hi : l.g.B.front 11 (C.pt c.1)) :
    ¬ l.f.B.closes (C.ln X.1).back l.f.B.k := by
  intro cl
  have := H.top
  have := H.six
  have := l.side.first
  have := l.side.size
  have e := l.f.B.lock K (by omega) l.f.way ne cl (l.side.before.fwd hi)
    (Nat.le_refl _) (Nat.le_refl _) (by omega)
  exact E.spent.price_far.2 e.symm

include H E in
/-- A 34-lap occurrence on the outside line starts strictly before the strip.
The comparison uses the endpoints of its whole laps. -/
theorem external (short : Short R l.w 30) (hi : l.g.B.front 11 (C.pt c.1))
    (t : Mounted C (C.pt a.1) (C.pt b.1)) (tx : t.X = X) (tk : 34 ≤ t.B.k) :
    t.B.st < l.P.length := by
  have ne := l.outside_short H E short hi
  have diff : l.f.X ≠ t.X := fun h => ne (h.trans tx)
  have := l.side.size
  have := l.side.first
  have lt : t.B.st < l.f.B.st := by
    apply Nat.lt_of_not_ge
    intro e
    have pos := Mounted.ordered H.six diff (by omega) (by omega) e
    have w : C.Way X.1 t.B.L := by rw [←tx]; exact t.way
    have see := Mounted.sees_before H.fr H.loss H.six diff (by omega) (by omega) (Nat.le_of_lt pos.2) t.way
    exact E.screen H l.side ne w (see.down (by omega))
  have pos := Mounted.ordered H.six diff.symm (by omega) (by omega) (Nat.le_of_lt lt)
  have pre := l.side.before.order97
  have last := l.ends
  have start : l.g.B.st ≤ l.g.B.en := by unfold Tile.st Tile.en;omega
  apply Nat.lt_of_not_ge
  intro lo
  obtain ⟨p,pow⟩ := l.inside t (j:=30) (by omega) lo (by omega)
  exact short _ (t.way.cur t.X.2) p pow

include H E in
/-- The observable consequence of X being the outside copy. Its deciding
lap is the inverse word, even if the base extends the copy on the left. -/
theorem force (full : C.Full) (short : Short R l.w 30) (hi : l.g.B.front 11 (C.pt c.1)) :
    l.f.X ≠ X ∧ (C.ln X.1).V = S.winv l.U := by
  have ne := l.outside_short H E short hi
  refine ⟨ne,?_⟩
  have block := l.obstruct H E ne hi
  have := H.six
  have de : O.d = O.e+1 := rfl
  have := l.side.size
  have := l.side.first
  have run := E.heavy H l.side ne (l.f.B.less (by omega) (l.side.before.fwd hi))
  obtain ⟨t,tx,tk⟩ := run.tile
  have lt := l.external H E short hi t tx (by omega)
  have dir : t.B.L.rev = C.ln X.1 := by
    have w : C.Way X.1 t.B.L := by rw [←tx];exact t.way
    rcases w with eq|eq
    · exfalso
      apply block
      rw [←eq]
      exact Mounted.sees_all (f:=t) (g:=l.f) (by omega) (by have := l.starts.1;omega)
    · rw [eq,Line.rev_rev]
  obtain ⟨e,name,count,start,before⟩ := l.clipped full H.six
  have op : e.B.opens t.B.L.rev.back O.d := by
    apply (e.B.splitEnd H.fr (i:=O.d) (j:=1) (by omega) (by decide) (by omega) _).resolve_right
    intro cl
    apply block
    rw [←dir]
    exact before.rear cl
  have same : e.X = t.X := by
    apply Classical.byContradiction
    exact fun diff => Mounted.no_open_mark diff (by omega) (by omega) op
  have w : C.Way X.1 e.B.L := by rw [←tx,←same];exact e.way
  rcases w with eq|eq
  · exfalso
    apply block
    rw [←eq]
    exact before.rear (e.B.homeR (by omega))
  · rw [←name,eq,Line.rev_V,S.winv_winv]

end Rail97
end Paths.Scene.Measure
