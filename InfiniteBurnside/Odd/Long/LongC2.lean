import InfiniteBurnside.Odd.Long.LongEdge

/-! C2. The unclipped direction, the two exact sights and the upper bound of twenty-nine. -/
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
namespace Joint97
variable {l : Rail97 a b u k} {r : Rail97 b a z k}
variable (J : Joint97 l r) (H : Range97 K h)

include J H in
/-- The two large cuts cannot coexist. Only the compatibility of deciding
words is used, and no claim about equality of the origins is needed. -/
theorem one_low (full : C.Full) (orient : Oriented C) (E : Test97 K h a b u z c c' X Z)
    (short : Short R l.w 30) :
    ¬ l.g.B.front 11 (C.pt c.1) ∨ ¬ r.g.B.front 11 (C.pt c'.1) := by
  by_cases hi : l.g.B.front 11 (C.pt c.1)
  · right
    intro hi'
    have short' : Short R r.w 30 := by rw [J.rev]; exact short.flip
    have left := (l.force H E.left full short hi).2
    have right := (r.force H E.right full short' hi').2
    apply orient X Z
    rw [left,right,J.inv,S.winv_winv]
  · exact .inl hi

include J H in
/-- Exact left sight. If the first run *is* X then its positive
direction is forced by the right observer's deciding word. -/
theorem exact_left (orient : Oriented C) (E : Screen97 K h X a b u c)
    (eq : l.g.X = Y) (yx : Y ≠ X) (word : (C.ln Z.1).V = S.winv r.U) :
    sight Y X = raw Y a := by
  have := H.six
  have := l.side.first
  have := l.side.second
  have := l.side.size
  have ne : l.f.X ≠ Y := fun e => l.side.apart (e.trans eq.symm)
  have en : l.f.B.en ≤ l.g.B.en := by
    have := l.side.before.order97
    unfold Tile.en Tile.st at *
    omega
  have way : C.Way l.g.X.1 (C.ln Y.1) := by rw [eq]; exact .inl rfl
  have op := Mounted.sees_before5 H.fr H.six l.side.apart (by omega) (by omega) en
    (by rw [l.side.per]; omega) way
  have cl : l.f.B.closes (C.ln X.1).back (k-14) := by
    by_cases x : l.f.X = X
    · have w : C.Way X.1 l.f.B.L := by rw [←x]; exact l.f.way
      rcases w with good | bad
      · rw [←good]
        exact (l.f.B.homeR (by omega)).down (by omega)
      · exfalso
        apply orient Z X
        rw [word,J.inv,S.winv_winv,←l.first.name,bad,Line.rev_V]
    · exact E.retains H l.side x (.inl rfl)
  exact l.f.B.flip.sightLock l.f.way.rev ne yx ((l.f.B.closes_flip _).mpr op)
    ((l.f.B.opens_flip _).mpr cl)
    (by change k-14 ≤ l.f.B.k;omega) (by change l.f.B.k-5 ≤ l.f.B.k;omega)
    (by change l.f.B.k + O.d ≤ _;omega)

include J H in
theorem exact_right (E : Screen97 K h Z b a z c')
    (eq : l.g.X = Y) (yz : Y ≠ Z) (diff : r.f.X ≠ Z) :
    sight Y Z = raw Y b := by
  have := H.six
  have := l.side.size
  have := l.side.second
  have := r.side.second
  have w : C.Way l.g.X.1 (C.ln Y.1) := by rw [eq]; exact .inl rfl
  have op : r.g.B.opens (C.ln Y.1).back (k-5) := by
    have other : l.g.X ≠ r.g.flip.X := J.ne
    have per : l.g.B.L.p ≤ r.g.flip.B.L.p := by
      change l.g.B.L.p ≤ r.g.B.L.rev.p
      rw [Line.rev_p,J.equal];omega
    have cl := Mounted.sees_after5 H.fr H.six other (by omega) (by change 6 ≤ r.g.B.k;omega)
      J.gap.starts97 per w
    rw [show k-5 = r.g.B.k-5 by omega]
    exact (r.g.B.closes_flip _).mp cl
  have ne : r.g.X ≠ Y := fun e => J.ne (eq.trans e.symm)
  have cl := E.clear H r.side diff (.inl rfl)
  exact r.g.B.flip.sightLock r.g.way.rev ne yz ((r.g.B.closes_flip _).mpr op)
    ((r.g.B.opens_flip _).mpr cl)
    (by change k ≤ r.g.B.k;omega) (by change k-5 ≤ r.g.B.k;omega)
    (by change r.g.B.k + O.d ≤ _;omega)

include J H in
theorem small_left (full : C.Full) (orient : Oriented C) (E : Test97 K h a b u z c c' X Z)
    (short : Short R l.w 30) (low : ¬ l.g.B.front 11 (C.pt c.1)) : False := by
  have := l.side.size
  have := H.six
  have := H.top
  have := H.half
  have := l.side.second
  have cap := l.under30 short
  obtain ⟨Y,Q⟩ := J.meet H E (.inr low)
  have eq := J.identify H Q (E.right.not_all H r.side) low
  have high := J.other5 H Q eq
  have short' : Short R r.w 30 := by rw [J.rev];exact short.flip
  obtain ⟨nz,w⟩ := r.force H E.right full short' (r.g.B.less (by omega) high)
  have ex := J.exact_left H orient E.left eq Q.neX w
  have ez := J.exact_right H E.right eq Q.neZ nz
  obtain ⟨t,ty,tk⟩ := (Points.middle_run_two (k:=33) Q H.fit (by omega) (by omega) ex ez).tile
  obtain ⟨_,_,_,bound⟩ := Mounted.most H.six l.g t (eq.trans ty.symm) (by omega) (by omega) l.cap
  omega

include J H in
theorem small (full : C.Full) (orient : Oriented C) (E : Test97 K h a b u z c c' X Z)
    (short : Short R l.w 30) : False := by
  rcases J.one_low H full orient E short with low | low
  · exact J.small_left H full orient E short low
  · exact J.flip.small_left H full orient E.flip (by rw [J.rev]; exact short.flip) low
end Joint97
end Paths.Scene.Measure
