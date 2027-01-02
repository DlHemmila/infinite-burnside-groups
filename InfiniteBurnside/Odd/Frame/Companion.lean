import InfiniteBurnside.Odd.Frame.Charge

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

theorem Twin.neighbor (p : Twin g X Y) (k : P.H + P.u < g.angle V) (d : ¬g.Rel Y V) :
    ∃ Z, g.Rel V Z ∧ P.D Z (g.f (-1) Y) Y = g.angle V := by
  have := P.room;have := P.pos;have := p.heavy
  obtain ⟨W,w,h⟩ := direct (show P.H < g.angle V by omega) d (by omega)
  refine ⟨g.f (-1) W,w.trans ⟨_,rfl⟩,?_⟩
  have e := g.dist (-1) W Y (g.f 1 Y)
  rw [g.cancel] at e
  exact e.trans h

/-- All other heavy orbits, if any, have a single representative on
the incoming edge of Y. -/
theorem Twin.companion (p : Twin g X Y) :
    g.Cap (P.H+P.u) 1 ∨
    (g.Cap (P.H+P.u) 2 ∧
     ∃ V, P.H + P.u < g.angle V ∧ ¬g.Rel Y V ∧
       g.angle V ≤ 8*P.u ∧ g.L Y X 0 < P.u ∧ g.R Y X 1 < P.u ∧
       4*P.u < g.Edge X Y ∧ g.angle X < 2*P.u) := by
  by_cases q : ∃ V, P.H+P.u < g.angle V ∧ ¬g.Rel Y V
  · obtain ⟨V,k,d⟩ := q
    obtain ⟨Z,l,b⟩ := p.neighbor k d
    have big := show P.H+P.u < P.D Z (g.f (-1) Y) Y by omega
    obtain ⟨a,_,_,m,n,r⟩ := p.between big
    refine .inr ⟨Cap.two Y Z ?_,V,k,d,by omega,m,n,r⟩
    intro W w
    by_cases e : g.Rel Y W
    · exact .inl e
    obtain ⟨T,t,y⟩ := p.neighbor w e
    have zt := p.unique big (show P.H+P.u < P.D T (g.f (-1) Y) Y by omega)
    exact .inr (zt.symm ▸ t.symm)
  exact .inl (Cap.one Y (fun V k => Classical.byContradiction fun d => q ⟨V,k,d⟩))

/-- A pivot with residual at least one and no edge above four cannot
carry two heavy orbits or even a single orbit of angle above eight. -/
theorem narrow (c : Extra P) (l : g.Limit X (4*P.u)) (a : P.u ≤ g.angle X)
    (v : g.angle X < P.H) :
    g.Cap (P.H+P.u) 1 ∧ (∀ Y, P.H+P.u < g.angle Y → g.angle Y ≤ 8*P.u) := by
  have := P.room;have := P.pos
  rcases g.cases_at (Int.le_of_lt v) with s|⟨Y,p⟩
  · have b : g.Limit X P.H := fun Z => by have := l Z;omega
    constructor
    · rcases s.split c b.book with z|⟨k,_⟩|⟨_,Y,Z,p,q,n⟩
      · exact z.weak (by omega)
      · exact k
      have m := through p.apart 0
      have j := through q.apart 0
      have t := p.turns q (by rintro rfl;exact n (g.rel_refl _))
      have := p.heavy;have := q.heavy
      simp only [frame p.heavy p.apart p.l,frame q.heavy q.apart q.l,p.leg,q.leg,
        g.slant] at m j t
      have := l Y;have := l Z;have := l (g.f 1 Y);have := l (g.f 1 Z)
      omega
    intro V d
    obtain ⟨Y,w,p⟩ := s V d
    have m := through p.apart 0
    rw [frame p.heavy p.apart p.l,p.leg,g.slant] at m
    rw [w.angle_eq]
    have := l Y;have := l (g.f 1 Y)
    omega
  have same (V : α) (k : P.H+P.u < g.angle V) : g.Rel Y V := by
    apply Classical.byContradiction
    intro j
    obtain ⟨Z,_,e⟩ := p.neighbor k j
    have := (p.between (show P.H+P.u < P.D Z (g.f (-1) Y) Y by omega)).2.2.2.2.2.1
    have := l Y;omega
  refine ⟨Cap.one Y same,fun V k => ?_⟩
  rw [←(same V k).angle_eq]
  exact (p.slow c (l Y)).2.2.1 a

theorem empty_three (c : Extra P) (l : g.Limit X (4*P.u)) (a : 3*P.u ≤ g.angle X)
    (v : g.angle X < P.H) : g.Cap (P.H+P.u) 0 := by
  have := P.room;have := P.pos
  rcases g.cases_at (Int.le_of_lt v) with s|⟨Y,p⟩
  · exact s.economy c (by omega) (show g.Limit X P.H from fun Z => by have := l Z;omega).book
      fun Y k => Int.le_of_lt k
  have := (p.slow c (l Y)).1
  omega
end Motion
end Ridge
