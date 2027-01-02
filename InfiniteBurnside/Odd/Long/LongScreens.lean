import InfiniteBurnside.Odd.Long.LongB3

/-! B1–B3 for an arbitrary row of missed copies. Number the missed copies starting at zero. -/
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

variable {gap : Nat}

/-- One choice of the marks from both sides. Only entries below gap are used.
For three missed copies the two inner marks are literally p 1 and (p 1).flip. -/
structure Missed97 (u z : Point C) (P : List A) (s : Int) (v : Nat) (U : List A)
    (k i gap : Nat) (p : Nat → Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  place : ∀ t, t < gap → Placed P s v U k (i+t) (p t)
  cap : ∀ t, t < gap → (p t).B.bounded ((p t).B.k + 1)
  apart : ∀ t r, t < r → r < gap → (p t).X ≠ (p r).X
  next : ∀ t, t+1 < gap → (p t).B.Before (p (t+1)).B
  left : Flank97 u k (p 0) (p 1)
  right : Flank97 z k (p (gap-1)).flip (p (gap-2)).flip

/-- B1 with arbitrary flank lengths i and j. The 6 fixes the size of a mark,
not the strip length m or the number gap of untouched W copies. -/
theorem LongRun.flanks (T : LongRun R w v U k s) (six : O.d = 6) (full : C.Full)
    (hm : m = i + gap + j) (two : 2 ≤ gap) (li : 1 ≤ i) (lj : 1 ≤ j)
    (base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) = P ++ (seg w 0 (m*v) ++ D))
    (ml : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (i*v+1))
    (mr : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j*v+1)) :
    ∃ p : Nat → Mounted C (C.pt a.1) (C.pt b.1), Missed97 u z P s v U k i gap p := by
  have strip := base
  rw [←List.append_assoc] at strip
  have sz : O.d ≤ k := by have := T.size; omega
  have pick (t : Nat) : ∃ f : Mounted C (C.pt a.1) (C.pt b.1),
      Placed P s v U k (i + if t < gap then t else 0) f := by
    apply T.run.placeM full sz strip <;> split <;> omega
  let p := fun t => (pick t).choose
  have place (t : Nat) (lt : t < gap) : Placed P s v U k (i+t) (p t) := by
    have kt : Placed P s v U k (i + if t < gap then t else 0) (p t) := (pick t).choose_spec
    rw [if_pos lt] at kt
    exact kt
  refine ⟨p,place,?_,?_,?_,?_,?_⟩
  · intro t lt
    have pt := place t lt
    exact T.bounded strip pt (by omega) (by omega) (by rw [pt.count]; omega)
  · intro t r lt hi
    exact T.apart sz strip (place t (by omega)) (place r hi) (by omega) (by omega) (by omega)
  · intro t hi
    exact (place t (by omega)).before (place (t+1) hi) T.run.fits
  · exact T.flank six base li (by omega) (place 0 (by omega)) (place 1 two) ml
  · have revbase : O.pref ((C.pt b.1)⁻¹*C.pt a.1) =
        S.winv D ++ (seg (rv S.bar w) 0 (m*v) ++ S.winv P) := by
      rw [reflect O, base, S.winv_append, S.winv_append, List.append_assoc]
      congr 2
      rw [← rv_copies (S := S) (m := m) T.run.late.per (m*v)]
      congr 2
      omega
    have last := (place (gap-1) (by omega)).flip base (by omega)
    have prev := (place (gap-2) (by omega)).flip base (by omega)
    rw [show m-1-(i+(gap-1)) = j by omega] at last
    rw [show m-1-(i+(gap-2)) = j+1 by omega] at prev
    exact T.flip.flank six revbase lj (by omega) last prev mr

variable [Ungapped O] [Narrow O]

namespace Missed97
variable {p : Nat → Mounted C (C.pt a.1) (C.pt b.1)} (B : Missed97 u z P s v U k i gap p)
include B

/-- The entire tails in B1 give order also for nonconsecutive placements. -/
theorem before {x y : Nat} (lt : x < y) (hi : y < gap) : (p x).B.Before (p y).B := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases e : x = y
    · subst x
      exact B.next y hi
    obtain ⟨J,l,r⟩ := ih (by omega) (by omega)
    obtain ⟨D,f,g⟩ := B.next y hi
    refine ⟨J ++ wpow (p y).B.L.V (p y).B.k ++ D,?_,?_⟩
    · simp only [f,l,List.append_assoc]
    · simp only [r,g,List.append_assoc]

/-- The two misses give complete cuts through every strictly interior copy.
For gap = 3 this applies to the single middle placement, without an ordering
argument between two different middle lines. -/
theorem interior (fr : Framed O) (six : O.d = 6) {r : Nat} (l : 1 ≤ r) (h : r+1 < gap) :
    (p r).B.rear (p r).B.k (C.pt u.1) ∧ (p r).B.front (p r).B.k (C.pt z.1) := by
  have de : O.d = O.e+1 := rfl
  have sz := B.left.size
  have fk := B.left.first
  have tk := B.right.first
  change (p (gap-1)).B.k = k at tk
  have tail := ((p 0).B.split fr (i:=1) (j:=1) (by decide) (by decide) (by omega) _).resolve_left B.left.miss
  have head := ((p (gap-1)).B.flip.split fr (i:=1) (j:=1) (by decide) (by decide)
    (by change 1+1+O.e ≤ (p (gap-1)).B.k+1; omega) _).resolve_left B.right.miss
  exact ⟨(B.before (x:=0) l (by omega)).bwd tail,
    (B.before (y:=gap-1) (by omega) (by omega)).fwd ((p (gap-1)).B.flip_rear.mp head)⟩

/-- Either choice of the fence in a one-turn reduction is impossible. -/
theorem single (H : Range97 K h) (three : 3 ≤ gap)
    (test : Screen97 K h X a b u z ∨ Screen97 K h X b a z u) : False := by
  rcases test with e|e
  · exact e.not_all H B.left (B.interior H.fr H.six (r:=1) (by decide) (by omega)).2
  · have q := (B.interior H.fr H.six (r:=gap-2) (by omega) (by omega)).1
    exact e.not_all H B.right ((p (gap-2)).B.flip_front.mpr q)

end Missed97

end Paths.Scene.Measure
