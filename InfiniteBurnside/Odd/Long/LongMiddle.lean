import InfiniteBurnside.Odd.Long.LongRow

/-! C. Locating Y with the existing middle run. No additional split between remote endpoints. -/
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

variable [Ungapped O] [Narrow O]
variable {l : Rail97 a b u k} {r : Rail97 b a z k}

/-- Only common prefixes of the base path are transferred. -/
theorem Points.front97 (Q : (views111 K).Points h a b X Y Z c c') (H : Range97 K h)
    (B : Tile O (C.pt a.1) (C.pt b.1)) (le : i ≤ B.k)
    (seen : ∀ {N : Line O}, C.Way Y.1 N → B.opens N.back i) :
    B.front i (C.pt c.1) := by
  obtain ⟨n,way,⟨m,e⟩,_⟩ := Points.ends Q H.fit
  obtain ⟨j,o⟩ := seen way
  have ex := (e (m+j) (by omega)).1
  rw [Line.rev_rev] at ex
  exact (ex _ (B.less le B.front_base)).mpr (o _ (by omega))

namespace Joint97

theorem through (J : Joint97 l r) (rear : l.g.B.rear i (C.pt c.1)) :
    r.g.B.front r.g.B.k (C.pt c.1) :=
  (r.g.B.flip_rear).mp (J.gap.bwd rear)

/-- A left miss at k−5, or a miss at eleven, sends the entire
other middle placement to the right. -/
theorem cross (J : Joint97 l r) (H : Range97 K h)
    (cut : (30 ≤ k ∧ ¬ l.g.B.front (k-5) (C.pt c.1)) ∨ ¬ l.g.B.front 11 (C.pt c.1)) :
    r.g.B.front r.g.B.k (C.pt c.1) := by
  have d := H.six
  have de : O.d = O.e+1 := rfl
  have := l.side.second
  have := l.side.size
  rcases cut with ⟨_,m⟩|m
  · exact J.through ((l.g.B.split H.fr (i:=k-5) (j:=1) (by omega) (by omega) (by omega) _).resolve_left m)
  · exact J.through ((l.g.B.split H.fr (i:=11) (j:=1) (by omega) (by omega) (by omega) _).resolve_left m)

/-- In the one-turn case c is the opposite short lift. -/
theorem single (J : Joint97 l r) (H : Range97 K h) (E : Screen97 K h X a b u z) : False := by
  have de : O.d = O.e+1 := rfl
  have := H.six
  have := r.side.size
  have := r.side.first
  have rr := (r.f.B.split H.fr (i:=1) (j:=1) (by decide) (by decide) (by omega) _).resolve_left r.side.miss
  exact E.not_all H l.side (J.flip.through (r.side.before.bwd rr))

section
variable (J : Joint97 l r) (H : Range97 K h) (Q : (views111 K).Points h a b X Y Z c c')
include J H Q

/-- When Y is the left inner placement, both ends show k−5 of
the right inner placement. -/
theorem other5 (eq : l.g.X = Y) : r.g.B.front (k-5) (C.pt c'.1) := by
  have := l.side.size
  have := l.side.second
  have := r.side.second
  apply Points.front97 Q.flip H _ (by omega)
  intro N way
  have other : l.g.X ≠ r.g.flip.X := J.ne
  have len : 6 ≤ r.g.flip.B.k := by change 6 ≤ r.g.B.k;omega
  have per : l.g.B.L.p ≤ r.g.flip.B.L.p := by
    change l.g.B.L.p ≤ r.g.B.L.rev.p
    rw [Line.rev_p,J.equal];omega
  have w : C.Way l.g.X.1 N := by rw [eq]; exact way
  have cl := Mounted.sees_after5 H.fr H.six other (by omega) len J.gap.starts97 per w
  rw [show k-5 = r.g.B.k-5 by omega]
  exact (r.g.B.closes_flip _).mp cl

/-- If Y precedes the left inner placement then this placement intervenes.
The right inner placement is entirely visible, contrary to its screen.
This works for *every* sufficiently long representative on Y. -/
theorem beyond (miss : ¬ r.g.B.front r.g.B.k (C.pt c'.1)) (ne : l.g.X ≠ Y)
    (t : Mounted C (C.pt a.1) (C.pt b.1)) (name : t.X = Y) (tk : 6 ≤ t.B.k) :
    l.g.B.st < t.B.st ∧ l.g.B.en < t.B.en := by
  have := l.side.size
  have := l.side.second
  have diff : l.g.X ≠ t.X := fun e => ne (e.trans name)
  by_cases lt : l.g.B.st ≤ t.B.st
  · exact Mounted.ordered H.six diff (by omega) tk lt
  exfalso
  apply miss
  apply Points.front97 Q.flip H _ (Nat.le_refl _)
  intro N way
  have w : C.Way t.X.1 N := by rw [name]; exact way
  have q := Mounted.sees_after H.fr H.loss H.six diff.symm tk (by omega) (by omega) w
  exact (r.g.B.closes_flip _).mp (J.gap.rear q)

/-- With eleven missed, Y is forced to be the left inner placement. -/
theorem identify (miss : ¬ r.g.B.front r.g.B.k (C.pt c'.1))
    (low : ¬ l.g.B.front 11 (C.pt c.1)) : l.g.X = Y := by
  have := H.six
  have := H.half
  have := H.top
  have := l.side.size
  have := l.side.second
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,name,tk⟩ := (Points.middle_run (k:=15) Q H.fit (by omega) (by omega)).tile
  have pos := J.beyond H Q miss ne t name (by omega)
  apply low
  apply Points.front97 Q H _ (by omega)
  intro N way
  exact (Mounted.sees_before H.fr H.loss H.six
    (show l.g.X ≠ t.X from fun e => ne (e.trans name)) (by omega) (by omega) (Nat.le_of_lt pos.2)
    (by rw [name];exact way : C.Way t.X.1 N)).down (by omega)

theorem distinct_mid (cut : ¬ r.g.B.front (k-5) (C.pt c'.1)) : l.g.X ≠ Y :=
  fun eq => cut (J.other5 H Q eq)

/-- If Y is distinct and the cut is at k−5, every base run of Y
has strictly larger period than the chosen lap. -/
theorem longer (miss : ¬ r.g.B.front r.g.B.k (C.pt c'.1)) (ne : l.g.X ≠ Y)
    (cut : ¬ l.g.B.front (k-5) (C.pt c.1))
    (t : Mounted C (C.pt a.1) (C.pt b.1)) (name : t.X = Y) (tk : 6 ≤ t.B.k) :
    l.g.B.L.p < t.B.L.p := by
  have := l.side.size
  have := l.side.second
  have pos := J.beyond H Q miss ne t name tk
  apply Nat.lt_of_not_ge
  intro le
  apply cut
  rw [show k-5 = l.g.B.k-5 by omega]
  apply Points.front97 Q H _ (by omega)
  intro N way
  exact Mounted.sees_before5 H.fr H.six
    (show l.g.X ≠ t.X from fun e => ne (e.trans name)) (by omega) tk (Nat.le_of_lt pos.2) le
    (by rw [name];exact way)

theorem exact_sight (miss : ¬ r.g.B.front r.g.B.k (C.pt c'.1)) (ne : l.g.X ≠ Y)
    (E : Screen97 K h X a b u c) : sight Y X = raw Y a := by
  have := H.six
  have := H.top
  have := H.half
  have := l.side.size
  have := l.side.second
  obtain ⟨t,name,tk⟩ := (Points.middle_run (k:=15) Q H.fit (by omega) (by omega)).tile
  have pos := J.beyond H Q miss ne t name (by omega)
  have w : C.Way t.X.1 (C.ln Y.1) := by rw [name];exact .inl rfl
  have op := Mounted.sees_before H.fr H.loss H.six
    (show l.g.X ≠ t.X from fun e => ne (e.trans name)) (by omega) (by omega) (Nat.le_of_lt pos.2) w
  exact l.g.B.flip.sightLock l.g.way.rev ne Q.neX ((l.g.B.closes_flip _).mpr op)
    ((l.g.B.opens_flip _).mpr (E.back H l.side (.inl rfl)))
    (by change k-5 ≤ l.g.B.k; omega) (by change l.g.B.k-9 ≤ l.g.B.k; omega)
    (by change l.g.B.k + O.d ≤ _;omega)

end
end Joint97
end Paths.Scene.Measure
