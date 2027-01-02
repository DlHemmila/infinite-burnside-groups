import InfiniteBurnside.Odd.Frame.RidgeCost

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

/-- A fresh heavy orbit with a single passage cannot replace
the corrected angle without decreasing it. -/
structure Fresh (g : Motion P) (X Y : α) : Prop extends Sole g X Y where
  lo : g.L Y X 0 < P.H
  hi : g.R Y X 0 < P.H

theorem Sole.flank (p : Sole g X Y) (c : Extra P) :
    ∃ i j, Block P (g.L Y X 0) i ∧ Block P (g.R Y X 0) j ∧ g.angle X ≤ i+j := by
  obtain ⟨_,i,j,u,v,w,_⟩ := hinge c p.apart
  rw [frame p.heavy p.apart p.l,p.leg]
  exact ⟨_,_,u,v,w⟩

theorem Sole.small (p : Sole g X Y) (c : Extra P) (s : 2*P.u < g.angle X) :
    g.L Y X 0 < P.u ∨ g.R Y X 0 < P.u := by
  have sum := through p.apart 0
  obtain ⟨i,j,l,r,t⟩ := p.flank c
  have := P.pos;have := P.room;have := p.heavy
  have := l.1;have := r.1
  have := l.2.1;have := r.2.1
  have := l.2.2.1;have := r.2.2.1
  omega

theorem Fresh.lower (p : Fresh g X Y) (c : Extra P) :
    g.angle X ≤ 2*P.u ∧ g.angle Y + g.angle X < 2*P.H := by
  have a := through p.apart 0
  have lo := p.lo;have hi := p.hi;have := p.heavy
  have x : g.angle X ≤ 2*P.u := by
    apply Int.le_of_not_gt
    intro s
    have := p.small c s
    omega
  obtain ⟨i,j,l,r,t⟩ := p.flank c
  have := P.pos;have := P.room
  have := l.1;have := r.1;have := l.2.2.1;have := r.2.2.1
  omega

theorem Fresh.turns (p : Fresh g X Y) (w : Fresh g X Z) (ne : Y ≠ Z) :
    (g.R Y X 0 ≤ 2*P.u ∧ g.L Z X 0 ≤ 2*P.u) ∨
    (g.L Y X 0 ≤ 2*P.u ∧ g.R Z X 0 ≤ 2*P.u) := by
  have y := through p.apart 0;have z := through w.apart 0
  have := P.pos;have := P.room
  have := p.lo;have := p.hi;have := w.lo;have := w.hi
  have := p.heavy;have := w.heavy
  have large : P.H < P.D Y (g.f (-1) X) (g.f 1 X) := by rw [p.present];omega
  have large' : 4*P.u < P.D Z (g.f (-1) X) (g.f 1 X) := by rw [w.present];omega
  have l : g.L Y X 0 = P.D Y (g.f (-1) X) X := frame p.heavy p.apart p.l
  have m := frame w.heavy w.apart w.l
  have r : g.R Y X 0 = P.D Y (g.f 1 X) X := by rw [p.leg,Edge,P.sym]
  have u : g.R Z X 0 = P.D Z (g.f 1 X) X := by rw [w.leg,Edge,P.sym]
  have a := P.weak Y Z X
  have b := P.weak Z Y X
  rcases Space.two large large' ne with ⟨k,d⟩|⟨k,d⟩
  · rw [Space.extR k ne (unrelated p.apart _) X] at a b
    rw [Space.extR d ne.symm (unrelated w.apart _) X] at a b
    left;omega
  rw [Space.extR k ne (unrelated p.apart _) X] at a b
  rw [Space.extR d ne.symm (unrelated w.apart _) X] at a b
  right;omega

theorem Fresh.pair (p : Fresh g X Y) (w : Fresh g X Z) (ne : Y ≠ Z) :
    g.angle Y < P.H+2*P.u := by
  have := through p.apart 0
  have := p.lo;have := p.hi;have := p.turns w ne
  omega

theorem Fresh.third (p : Fresh g X Y) (w : Fresh g X Z) {T : α} (k : Fresh g X T)
    (yz : Y ≠ Z) (yt : Y ≠ T) (zt : Z ≠ T) : False := by
  have := through p.apart 0;have := through w.apart 0;have := through k.apart 0
  have := p.heavy;have := w.heavy;have := k.heavy
  have := p.turns w yz;have := w.turns k zt;have := p.turns k yt
  have := P.room;have := P.pos
  omega
end Motion
end Ridge
