import Burnside381.Odd.Long.LongB2

/-! B3. The two screens on the first pair of missed placements. -/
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

/-- Stage hypotheses needed for both sides of the row. -/
structure Range97 (K : Policy C) (h : Int) : Prop where
  fr : Framed O
  loss : Lost3 O
  six : O.d = 6
  top : K.top = 26
  half : 48 ≤ h

theorem Range97.fit (H : Range97 K h) : Reading.Fit (O.d+3) (K.top+4) h := by
  have := H.six
  have := H.top
  have := H.half
  constructor <;> omega

/-- Everything used from the first two missed copies, independent of
the total number missed. The leftmost run need not start on a cut. -/
structure Flank97 (u : Point C) (k : Nat) (f g : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  size : 26 ≤ k
  first : f.B.k = k
  second : g.B.k = k
  apart : f.X ≠ g.X
  per : f.B.L.p = g.B.L.p
  before : f.B.Before g.B
  cap : f.B.bounded (f.B.k + 1)
  miss : ¬ f.B.front 1 (C.pt u.1)

theorem LongRun.flank (T : LongRun R w v U k s) (d : O.d = 6)
    (base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) = P ++ (seg w 0 (m*v) ++ D))
    (lo : 1 ≤ i) (hi : i+3 ≤ m) (pf : Placed P s v U k i f) (pg : Placed P s v U k (i+1) g)
    (miss : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (i*v+1)) : Flank97 u k f g := by
  have := T.size
  have strip := base
  rw [←List.append_assoc] at strip
  exact ⟨T.size, pf.count, pg.count, Placed.apartM T.run (by omega) pf pg lo hi strip,
    pf.period.trans pg.period.symm, pf.before pg T.run.fits,
    T.bounded strip pf lo (by omega) (by rw [pf.count]; omega), pf.miss T.run (by omega) base (by omega) miss⟩

theorem Tile.Before.order97 {x y : G} {B E : Tile O x y} (e : B.Before E) : B.en ≤ E.st := by
  obtain ⟨J,j,_⟩ := e
  unfold Tile.st Tile.en
  rw [j,List.length_append,List.length_append,length_wpow]
  omega

theorem Tile.Before.starts97 {x y : G} {B E : Tile O x y} (e : B.Before E) : B.st ≤ E.st := by
  have := e.order97
  unfold Tile.st Tile.en at *
  omega

variable [Ungapped O] [Narrow O]

structure Screen97 (K : Policy C) (h : Int) (X : Observer C) (a b u c : Point C) : Prop where
  fence : (O.d : Int) + 3 + 1 ≤ dst (K.lap X.1 u.1) (K.lap X.1 a.1)
  spent : (views111 K).Spent h a b X c

namespace Screen97
variable (H : Range97 K h) (F : Flank97 u k f g) (E : Screen97 K h X a b u c)
include H F E

/-- Eleven against k−5 leaves precisely one mark. Either end of X works. -/
theorem screen (ne : f.X ≠ X) (way : C.Way X.1 L) : ¬ f.B.opens L.back 11 := by
  have d := H.six
  have de : O.d = O.e+1 := rfl
  have first := F.first
  have := F.size
  intro seen
  have r := (f.B.split H.fr (i:=1) (j:=k-5) (by decide) (by omega) (by omega) _).resolve_left F.miss
  have eq := f.B.flip.price_near (z:=u) K f.way.rev way ne ((f.B.closes_flip _).mpr seen)
    (f.B.flip_front.mpr r) (by change k-5 ≤ f.B.k;omega)
    (by change 11 ≤ f.B.k;omega) (by change f.B.k + O.d ≤ _;omega)
  have := E.fence
  omega

theorem retains (ne : f.X ≠ X) (way : C.Way X.1 L) : f.B.closes L.back (k-14) := by
  have := F.first
  have := F.size
  exact (f.B.ends9 H.fr H.loss H.six (i:=11) (by decide) (by omega) (by omega) L).resolve_left
    (E.screen H F ne way)

theorem clear (ne : f.X ≠ X) (way : C.Way X.1 L) : g.B.closes L.back k := by
  rw [←F.second]
  exact F.before.rear (E.retains H F ne way)

theorem outside : g.X ≠ X := by
  intro e
  have := F.size
  have := F.first
  have := F.second
  have := H.six
  have w : C.Way X.1 g.B.L.rev := e ▸ g.way.rev
  exact E.screen H F (fun h => F.apart (h.trans e.symm)) w
    (F.before.front (g.B.home (by omega)) |>.down (by omega))

theorem back (way : C.Way X.1 L) : g.B.closes L.back (k-5) := by
  have := F.size
  have := F.first
  have := F.second
  by_cases ne : f.X ≠ X
  · exact (E.clear H F ne way).down (by omega)
  · have eq := Classical.byContradiction ne
    rw [←F.second]
    exact Mounted.sees_after5 H.fr H.six F.apart (by omega) (by omega) F.before.starts97
      (by rw [F.per]; omega) (by rw [eq];exact way)

/-- Passing twenty on the first run gives six common laps and hence 36 on X. -/
theorem heavy (ne : f.X ≠ X) (cut : f.B.front 20 (C.pt c.1)) : Run 36 a b X := by
  have := H.half
  have := H.six
  have := F.first
  have := F.size
  have eq := f.B.depLock f.way ne (E.retains H F ne (.inl rfl)) cut (by omega) (by omega) (by omega)
  exact Spent.run K E.spent (congrArg (C.ln X.1).up eq) (by omega) (by omega)

/-- If X owns the first run, eleven laps on the second force k ≥ 36. -/
theorem own (eq : f.X = X) (cut : g.B.front 11 (C.pt c.1)) : 36 ≤ k := by
  have := H.half
  have := H.six
  have := F.first
  have := F.second
  have := F.size
  have dep := g.B.depLock g.way (E.outside H F) (E.back H F (.inl rfl)) cut (by omega) (by omega) (by omega)
  obtain ⟨t,name,count⟩ := (Spent.run (k:=36) K E.spent (congrArg (C.ln X.1).up dep) (by omega) (by omega)).tile
  obtain ⟨_,_,_,le⟩ := Mounted.most H.six f t (eq.trans name.symm) (by omega) (by omega) F.cap
  omega

theorem cap26 (ne : f.X ≠ X) : ¬ g.B.front 26 (C.pt c.1) := by
  have := F.size
  have := F.second
  have := H.top
  have := H.six
  intro op
  exact E.spent.price_far.2 (g.B.lock K (by omega) g.way (E.outside H F)
    (E.clear H F ne (.inl rfl)) op (by omega) (by omega) (by omega)).symm

theorem cap31 : ¬ g.B.front 31 (C.pt c.1) := by
  intro op
  have := F.size
  have := F.second
  have := H.top
  have := H.six
  by_cases e : f.X = X
  · have := E.own H F e (g.B.less (by decide) op)
    exact E.spent.price_far.2 (g.B.lock K (by omega) g.way (E.outside H F)
      (E.back H F (.inl rfl)) op (by omega) (by omega) (by omega)).symm
  · exact E.cap26 H F e (g.B.less (by decide) op)

/-- Covers the one-turn test, as well as the weak cut used in C2. -/
theorem not_all : ¬ g.B.front g.B.k (C.pt c.1) := by
  intro op
  have := F.second
  have := F.size
  by_cases e : f.X = X
  · have := E.own H F e (g.B.less (by omega) op)
    exact E.cap31 H F (g.B.less (by omega) op)
  · exact E.cap26 H F e (g.B.less (by omega) op)

/-- C1. The equalities at k = 31 and k = 36 cannot be weakened. -/
theorem cut31 (big : 31 ≤ k) : ¬ g.B.front (k-5) (C.pt c.1) := by
  intro op
  by_cases e : f.X = X
  · have := E.own H F e (g.B.less (by omega) op)
    exact E.cap31 H F (g.B.less (by omega) op)
  · exact E.cap26 H F e (g.B.less (by omega) op)
end Screen97
end Paths.Scene.Measure
