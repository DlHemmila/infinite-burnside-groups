import InfiniteBurnside.Odd.Long.LongB3

/-! C. Two oriented sides. Only the middle two placements meet across the cut. -/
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

/-- Common geometry for the two cases. The flank is oriented inward.
The offset s records the phase of the full placement, even when s < 0. -/
structure Rail97 (a b u : Point C) (k : Nat) where
  f : Mounted C (C.pt a.1) (C.pt b.1)
  g : Mounted C (C.pt a.1) (C.pt b.1)
  side : Flank97 u k f g
  cap : g.B.bounded (g.B.k + 1)
  P : List A
  D : List A
  w : Int → A
  v : Nat
  s : Int
  U : List A
  base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) = P ++ (seg w 0 (6*v) ++ D)
  run : LongRun R w v U k s
  first : Placed P s v U k 1 f
  second : Placed P s v U k 2 g

namespace Rail97
variable (A₁ : Rail97 a b u k)

theorem starts : A₁.P.length ≤ A₁.f.B.st ∧ A₁.P.length ≤ A₁.g.B.st := by
  have p := A₁.first.start
  have g := A₁.second.start
  have := A₁.run.run.start
  have := A₁.run.run.fits
  have := Nat.mul_le_mul_right A₁.U.length A₁.run.size
  norm_cast at p g
  unfold Tile.st
  omega

theorem ends : A₁.g.B.en ≤ A₁.P.length + 6*A₁.v := by
  have g := A₁.second.start
  have := A₁.run.run.stop
  have := A₁.run.run.fits
  have := Nat.mul_le_mul_right A₁.U.length A₁.run.size
  unfold Tile.en
  rw [A₁.second.name,A₁.second.count]
  norm_cast at g
  omega

theorem make (T : LongRun R w v U k s) (d : O.d = 6)
    (full : C.Full) (M : Fails R C a b u z P w v D) :
    ∃ l : Rail97 a b u k, l.w = w ∧ l.P = P ∧ l.D = D ∧ l.s = s ∧ l.v = v ∧ l.U = U := by
  have base := M.base
  rw [d] at base
  have strip := base
  rw [←List.append_assoc] at strip
  have sz : O.d ≤ k := by have := T.size;omega
  obtain ⟨f,p⟩ := T.run.placeM (i:=1) full sz strip (by decide) (by decide)
  obtain ⟨g,q⟩ := T.run.placeM (i:=2) full sz strip (by decide) (by decide)
  have F := T.flank (u:=u) d base (by decide) (by decide) p q (by simpa using M.left)
  have cap := T.bounded strip q (by decide) (by decide) (n:=g.B.k+1) (by rw [q.count]; omega)
  exact ⟨⟨f,g,F,cap,P,D,w,v,s,U,base,T,p,q⟩, rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Inside the strip, any such mark gives a run in the bi-infinite word. -/
theorem inside (t : Mounted C (C.pt a.1) (C.pt b.1)) (jl : j ≤ t.B.k)
    (lo : A₁.P.length ≤ t.B.st) (hi : t.B.en ≤ A₁.P.length + 6*A₁.v) :
    ∃ p, seg A₁.w p (j * t.B.L.V.length) = wpow t.B.L.V j := by
  obtain ⟨D,e⟩ := (t.B.str.mono jl).word
  have base := A₁.base
  rw [←List.append_assoc] at base
  have h := within_strip (base.symm.trans e) lo (by
    rw [length_wpow]
    have := Nat.mul_le_mul_right t.B.L.V.length jl
    unfold Tile.en at hi
    omega)
  rw [length_wpow] at h
  exact ⟨_,h⟩

end Rail97

theorem Tile.before_of_le {x y : G} {B E : Tile O x y} (le : B.en ≤ E.st) : B.Before E := by
  have h := B.word.symm.trans E.word
  rw [←List.append_assoc B.P] at h
  obtain ⟨J,l,r⟩ := prefix_cut h (by rw [List.length_append,length_wpow];exact le)
  exact ⟨J,l,by rw [List.append_assoc];exact r⟩

/-- Keep the two outer cuts independent. They meet across a genuine gap
(which may be empty), with the second run on each side oppositely oriented. -/
structure Joint97 (l : Rail97 a b u k) (r : Rail97 b a z k) : Prop where
  ne : l.g.X ≠ r.g.X
  gap : l.g.B.Before r.g.B.flip
  gap' : r.g.B.Before l.g.B.flip
  inv : r.U = S.winv l.U
  tail : r.P.length = l.D.length
  head : l.P.length = r.D.length
  rev : r.w = rv S.bar l.w

namespace Joint97
variable {l : Rail97 a b u k} {r : Rail97 b a z k}

theorem flip (J : Joint97 l r) : Joint97 r l :=
  ⟨J.ne.symm,J.gap',J.gap,by rw [J.inv,S.winv_winv],J.head,J.tail,by rw [J.rev,rv_twice]⟩

theorem equal (J : Joint97 l r) : l.g.B.L.p = r.g.B.L.p := by
  rw [l.second.period,r.second.period,J.inv,S.length_winv]

theorem make (T : LongRun R w v U k s) (d : O.d = 6) (full : C.Full)
    (M : Fails R C a b u z P w v D) :
    ∃ (l : Rail97 a b u k) (r : Rail97 b a z k), Joint97 l r ∧ l.w = w ∧ l.U = U := by
  obtain ⟨l,lw,lp,ld,ls,lv,lu⟩ := Rail97.make T d full M
  obtain ⟨r,rw,rp,rd,rs,rv,ru⟩ := Rail97.make T.flip d full M.flip
  have tot := congrArg List.length M.base
  rw [List.length_append,List.length_append,length_seg,d] at tot
  have tot' : (O.pref ((C.pt b.1)⁻¹*C.pt a.1)).length = (O.pref ((C.pt a.1)⁻¹*C.pt b.1)).length := by
    rw [reflect O,S.length_winv]
  have fit := T.run.fits
  have p := l.second.start
  have q := r.second.start
  simp only [lp,ls,lv,rp,rs,rv, S.length_winv] at p q
  have space : l.g.B.en + r.g.B.en ≤ (O.pref ((C.pt a.1)⁻¹*C.pt b.1)).length := by
    unfold Tile.en
    rw [l.second.count,r.second.count,l.second.name,r.second.name,lu,ru,S.length_winv]
    omega
  have left : l.g.B.Before r.g.B.flip := Tile.before_of_le (by
    rw [Tile.flip_st];have := r.g.B.total;omega)
  have right : r.g.B.Before l.g.B.flip := Tile.before_of_le (by
    rw [Tile.flip_st];have := l.g.B.total;omega)
  have ne : l.g.X ≠ r.g.X := by
    intro eq
    have sk := T.size
    have fk := l.side.second
    have gk : r.g.flip.B.k = k := r.side.second
    obtain ⟨_,i,off,cnt⟩ := Mounted.most d l.g r.g.flip eq (by omega) (by omega) l.cap
    have e := left.order97
    change l.g.B.en ≤ r.g.flip.B.P.length at e
    have iz : i = 0 := by omega
    rw [iz,Nat.zero_mul] at off
    have sz := Nat.le_mul_of_pos_right l.g.B.k l.g.B.V_pos
    unfold Tile.en at e
    omega
  exact ⟨l,r,⟨ne,left,right,by rw [ru,lu],by rw [rp,ld,S.length_winv],
    by rw [lp,rd,S.length_winv],by rw [rw,lw]⟩,lw,lu⟩

end Joint97
end Paths.Scene.Measure
