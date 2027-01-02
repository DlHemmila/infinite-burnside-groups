import InfiniteBurnside.Odd.ThreeLaps.D97First
import InfiniteBurnside.Odd.ThreeLaps.D97Shift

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
    (B.flip.window H).cut30 G' E' (by omega)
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
  -- k−9 ≥ 25. Exactly enough to lock the price.
  have out := E'.outside H G'
  exact E'.spent.price_far.2 (g.B.flip.lock K (by omega) g.way.rev out
    ((g.B.closes_flip _).mpr op) right (by change k-9 ≤ g.B.k;omega)
    (Nat.le_refl _) (by change g.B.k+K.top ≤ _;omega)).symm

/-- The one 15-lap witness from A4 suffices. Reverse this very witness
to exclude the other order. This keeps the two prices at c and c' intact. -/
theorem middle (full : C.Full) (E : Screen97 K h X a b u c)
    (E' : Screen97 K h Z b a z c') (inside : ¬ LeftLine K.low a b P X)
    (inside' : ¬ RightLine K.low a b D Z) : g.X = Y := by
  have d := H.six
  have top := H.top
  have half := H.half
  have := B.pg.count
  have := B.run.size
  obtain ⟨y,name,yk⟩ := (Points.middle_run (k:=15) Q H.fit (by omega) (by omega)).tile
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

omit Q in
/-- A turn with the start price cannot have a 20-lap mark
in the common initial copy, in either orientation. -/
theorem no_kept (su : (views111 K).Spent h b a X u)
    (n : y.X = X) (yk : 34 = y.B.k) (le : y.B.st + 20*y.B.L.p ≤ P.length + v) : False := by
  have d := H.six
  have base : Rch O (C.pt a.1) P w (C.pt b.1) (m*v) := ⟨D, B.base⟩
  have sm := Nat.le_mul_of_pos_left v (show 0 < m by have := B.count; omega)
  have st := (y.B.str.mono (show 20 ≤ y.B.k by omega)).move (base.mono sm) B.ku le
  have ab := ordered (X:=X) (by omega) y.B.str
  have au := ordered (X:=X) (by omega) st
  have ca := point_cost10 K X a
  have cb := point_cost10 K X b
  have cu := point_cost10 K X u
  have ord : (K.lap X.1 b.1 < K.lap X.1 a.1 ∧ K.lap X.1 a.1 < K.lap X.1 u.1) ∨
      (K.lap X.1 u.1 < K.lap X.1 a.1 ∧ K.lap X.1 a.1 < K.lap X.1 b.1) := su.off
  have wy : C.Way X.1 y.B.L := by rw [← n]; exact y.way
  rcases wy with e | e
  · have := ab.1 e; have := au.1 e; omega
  · have := ab.2 e; have := au.2 e; omega

/-- At 34 translate the outside mark forward. If it starts after
the first missed mark it intervenes. Otherwise compare on the original
base with the first kept copy or the preceding full placement. -/
theorem outer (E : Screen97 K h X a b u c) (inside : ¬ LeftLine K.low a b P X)
    (su : (views111 K).Spent h b a X u) (mid : g.X = Y) : f.X = X := by
  have d := H.six
  have top := H.top
  have F := B.left d
  have fk := F.first
  have gk := F.second
  have sz := F.size
  have op : f.B.front (k-5) (C.pt c.1) := by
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
  apply Classical.byContradiction
  intro ne
  obtain ⟨big,_,y,n,yk,lo,lt,per⟩ := B.earlier H E inside ne (f.B.less (by omega) op)
  have eq : k = 34 := by
    by_cases e : 35 ≤ k
    · exact False.elim (B.block30 H E inside ne (f.B.less (by omega) op))
    omega
  have front := f.B.less (show 29 ≤ k-5 by omega) op
  have nf : y.X ≠ f.X := fun e => ne (e.symm.trans n)
  have ey := (Mounted.ordered d nf (by omega) (by omega) (Nat.le_of_lt lt)).2
  by_cases l : f.B.st < y.B.st + v
  · obtain ⟨s₁,s₂,e₁,e₂⟩ := B.shifts
    obtain ⟨y',ct,st,en⟩ := y.shiftD H.full B.run.run.late.per B.base (by omega)
      lo (by have := B.ends; omega)
    have diff : f.X ≠ y'.X := by
      intro same
      obtain ⟨_,r,off,le⟩ := Mounted.most d f y' same (by omega) (by omega) F.cap
      rw [show r = 0 by omega,Nat.zero_mul] at off
      unfold Tile.st at *
      omega
    have diff' : y'.X ≠ g.X := by
      intro same
      have := (Mounted.withinD d g y' same.symm (by omega) (by omega) B.cap_mid).1
      omega
    have ord := (Mounted.ordered d diff (by omega) (by omega) (by omega)).2
    apply B.block30 H E inside ne
    apply Points.front97 Q H _ (by omega)
    intro N way
    have w : C.Way g.X.1 N := by rw [mid];exact way
    exact (Mounted.intervenes' H.fr H.loss d diff diff' (by omega) (by omega) (by omega)
      (by omega) (by omega) w).down (by omega)
  have li := B.li
  have count := B.count
  by_cases one : i = 1
  · apply B.no_kept H su n yk.symm
    have off := B.pf.start
    rw [one, Int.natCast_one, Int.one_mul] at off
    have stop := B.run.run.stop
    rw [eq] at stop
    rw [B.pf.period] at per
    unfold Tile.st at *
    omega
  obtain ⟨r, hr⟩ : ∃ r, i = r+1 := ⟨i-1, by omega⟩
  have base := B.base
  rw [←List.append_assoc] at base
  obtain ⟨p,pl⟩ := B.run.run.placeM (i:=r) H.full (by omega) base (by omega) (by omega)
  have pf : Placed P s v U k (r+1) f := by rw [←hr]; exact B.pf
  by_cases same : p.X = X
  · have prev : Window95 K h P w v D U k s m r p f :=
      ⟨H,B.run,B.base,by omega,by omega,pl,pf⟩
    rw [← same] at E
    exact prev.cap34 eq E.spent front
  have pp := pl.count
  have gap : f.B.st = p.B.st + v := pl.gap pf
  have np := Placed.apartM B.run.run (by omega) pl pf (by omega) (by omega) base
  have cl : f.B.closes (C.ln X.1).back f.B.k := by
    apply Mounted.intervenes (f:=y) (t:=p) H.fr H.loss d (fun e => same (e.symm.trans n)) np
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [n]; exact .inl rfl
  exact E.spent.price_far.2 (f.B.lock K (by omega) f.way ne cl front
    (by omega) (by omega) (by omega)).symm

theorem two (full : C.Full) (E : Screen97 K h X a b u c)
    (E' : Screen97 K h Z b a z c') (inside : ¬ LeftLine K.low a b P X)
    (inside' : ¬ RightLine K.low a b D Z)
    (su : (views111 K).Spent h b a X u) (sz : (views111 K).Spent h a b Z z) :
    f.X = X ∧ g.X = Y ∧ t.X = Z := by
  have mid := B.middle H Q full E E' inside inside'
  exact ⟨B.outer H Q E inside su mid,mid,B.flip.outer H Q.flip E' inside' sz mid⟩

end DRow97
end Paths.Scene.Measure
