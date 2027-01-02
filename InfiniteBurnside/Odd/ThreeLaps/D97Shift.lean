import InfiniteBurnside.Odd.ThreeLaps.D97Row

/-! D3. Translating a mark across one W inside the strip. -/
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

/-- Translating the displayed word is enough. The observer on the translated
mark is chosen by fullness. No equivariance of an auxiliary marking is assumed. -/
theorem Mounted.shiftD (y : Mounted C (C.pt a.1) (C.pt b.1)) (full : C.Full)
    (per : Words.Per w v) (base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) = P ++ (seg w 0 (m*v) ++ D))
    (yk : O.d ≤ y.B.k) (lo : P.length ≤ y.B.st) (hi : y.B.en + v ≤ P.length + m*v) :
    ∃ y' : Mounted C (C.pt a.1) (C.pt b.1), y'.B.k = y.B.k ∧
      y'.B.st = y.B.st + v ∧ y'.B.en = y.B.en + v := by
  rw [←List.append_assoc] at base
  have cell := within_strip (base.symm.trans y.B.word) lo
    (by rw [length_wpow]; unfold Tile.en at hi; omega)
  rw [length_wpow] at cell
  unfold Tile.st at lo
  unfold Tile.en at hi
  let q := (y.B.P.length:Int) - P.length
  have shift : seg w (q + v) (y.B.k * y.B.L.V.length) = wpow y.B.L.V y.B.k := by
    have e := seg_per per q 1 (y.B.k * y.B.L.V.length)
    rw [Int.one_mul] at e
    exact e.trans cell
  obtain ⟨l,r,len,cut⟩ := seg_between w 0 (q+v) (m*v) (y.B.k*y.B.L.V.length)
    (by unfold q; omega) (by unfold q; omega)
  have eq : O.pref ((C.pt a.1)⁻¹*C.pt b.1) =
      (P ++ l) ++ (wpow y.B.L.V y.B.k ++ (r ++ D)) := by
    rw [base,cut,shift]
    simp only [List.append_assoc]
  obtain ⟨y',name,ct,start,_⟩ := mount full yk (y.way.cur y.X.2) eq
  refine ⟨y',ct,?_⟩
  unfold Tile.st Tile.en
  rw [start,List.length_append,ct,name]
  unfold q at len
  omega

/-- A mark of a bounded line cannot stick out past either end of it. -/
theorem Mounted.withinD (six : O.d = 6) (f y : Mounted C (C.pt a.1) (C.pt b.1))
    (same : f.X = y.X) (fk : 7 ≤ f.B.k) (yk : 7 ≤ y.B.k) (cap : f.B.bounded (f.B.k+1)) :
    f.B.st ≤ y.B.st ∧ y.B.en ≤ f.B.en := by
  obtain ⟨line,l,st,le⟩ := Mounted.most six f y same fk yk cap
  have len := Nat.mul_le_mul_right f.B.L.V.length le
  rw [Nat.add_mul] at len
  unfold Tile.st Tile.en
  rw [line]
  omega

namespace DRow97
variable (B : DRow97 a b u z P w v D U k s m i j f g t)
include B

/-- A run strictly between the first two translates produces a run strictly
between the next two. Maximality certifies both exclusions at the new position. -/
theorem shift_between (full : C.Full) (six : O.d = 6)
    (yk : 15 ≤ y.B.k) (lo : f.B.en < y.B.en) (hi : y.B.st < g.B.st)
    (ny : f.X ≠ y.X) (ng : y.X ≠ g.X) :
    ∃ y' : Mounted C (C.pt a.1) (C.pt b.1),
      15 ≤ y'.B.k ∧ g.X ≠ y'.X ∧ y'.X ≠ t.X ∧ g.B.en < y'.B.en ∧ y'.B.en < t.B.en := by
  have sz := B.run.size
  have fk := B.pf.count
  have gk := B.pg.count
  have tk := B.pt.count
  have yl : f.B.st < y.B.st := by
    apply Nat.lt_of_not_ge
    intro e
    have := (Mounted.ordered six ny.symm (by omega) (by omega) e).2
    omega
  have yr := (Mounted.ordered six ng (by omega) (by omega) (Nat.le_of_lt hi)).2
  obtain ⟨_,s₂,e₁,e₂⟩ := B.shifts
  obtain ⟨y',ct,st,en⟩ := y.shiftD full B.run.run.late.per B.base (by omega)
    (by have := B.starts; omega) (by have := B.ends; omega)
  refine ⟨y',by omega,?_,?_,by omega,by omega⟩
  · intro e
    have := (Mounted.withinD six g y' e (by omega) (by omega) B.cap_mid).2
    omega
  · intro e
    have tc : t.B.bounded (t.B.k+1) := by
      have base := B.base
      rw [←List.append_assoc] at base
      exact B.run.bounded base B.pt (by omega) (by have := B.count; have := B.lj;omega)
        (by rw [tk];omega)
    have := (Mounted.withinD six t y' e.symm (by omega) (by omega) tc).1
    omega

/-- An intervening 15-lap mark leaves six whole laps after the nine-lap
loss. Both ends of the last line therefore see all of the middle. -/
theorem clear_middle (H : Range97 K h) (full : C.Full) (yk : 15 ≤ y.B.k)
    (lo : f.B.en < y.B.en) (hi : y.B.st < g.B.st) (ny : f.X ≠ y.X) (ng : y.X ≠ g.X)
    (way : C.Way t.X.1 L) : g.B.opens L.back g.B.k := by
  have sz := B.run.size
  have gk := B.pg.count
  have tk := B.pt.count
  obtain ⟨y',ct,gy,yt,l,r⟩ := B.shift_between full H.six yk lo hi ny ng
  exact Mounted.intervenes' H.fr H.loss H.six gy yt (by omega) ct (by omega)
    (Nat.le_of_lt l) (Nat.le_of_lt r) way

end DRow97
end Paths.Scene.Measure
