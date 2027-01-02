import InfiniteBurnside.Odd.Frame.RemoveLight

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

variable {n : Nat}

/-- Angles that require no new edge account. -/
theorem Sole.or_edge (p : Sole g X Y) (c : Extra P) :
    g.Fresh X Y ∨ ∃ Z, g.Rel Y Z ∧ P.H < g.Edge X Z := by
  have l : g.L Y X 0 = g.Edge X (g.f 1 Y) := (frame p.heavy p.apart p.l).trans (g.slant _ _)
  have r := p.leg
  by_cases h : P.H < g.Edge X (g.f 1 Y)
  · exact .inr ⟨_,⟨1,rfl⟩,h⟩
  by_cases t : P.H < g.Edge X Y
  · exact .inr ⟨_,g.rel_refl _,t⟩
  have ne (V : α) : g.Edge X V ≠ P.H := c.untied _ _ _
  exact .inl ⟨p,by have := ne (g.f 1 Y);omega,by have := ne Y;omega⟩

theorem Sole.saved (p : Sole g X Y) (c : Extra P) (s : 2*P.u < g.angle X) :
    ∃ Z, g.Rel Y Z ∧ g.angle Y < g.Edge X Z + P.u := by
  have l : g.L Y X 0 = g.Edge X (g.f 1 Y) := (frame p.heavy p.apart p.l).trans (g.slant _ _)
  have r := p.leg
  have := through p.apart 0
  rcases p.small c s with a|a
  · exact ⟨_,g.rel_refl Y,by omega⟩
  exact ⟨_,⟨1,rfl⟩,by omega⟩

def Singles (g : Motion P) (X : α) : Prop :=
  ∀ Y, P.H+P.u < g.angle Y → ∃ Z, g.Rel Y Z ∧ g.Sole X Z

theorem cases_at (g : Motion P) (k : g.angle X ≤ P.H) :
    g.Singles X ∨ ∃ Y, g.Twin X Y := by
  by_cases h : ∃ Y, g.Twin X Y
  · exact .inr h
  left
  intro Y y
  have := P.pos
  have ne : ¬g.Rel X Y := fun l => by have := l.angle_eq;omega
  obtain ⟨Z,j,b,a⟩ := mouth (show P.H < g.angle Y by omega) ne
  have z : P.H+P.u < g.angle Z := by rwa [←j.angle_eq]
  have m : ¬g.Rel X Z := fun r => ne (r.trans j.symm)
  refine ⟨Z,j,z,m,b,?_⟩
  apply Classical.byContradiction
  exact fun e => h ⟨Z,z,m,a,e⟩

theorem Singles.charge (s : g.Singles X) (c : Extra P) (b : g.Book X P.H n)
    (xs : List α) (w : ∀ Y, g.Fresh X Y → ∃ Z ∈ xs, g.Rel Y Z) :
    g.Cap (P.H+P.u) (n+xs.length) := by
  obtain ⟨ys,m,r⟩ := b
  refine ⟨ys++xs,by rw [List.length_append];omega,fun Y y => ?_⟩
  obtain ⟨U,t,k⟩ := s Y y
  rcases k.or_edge c with j|⟨Z,d,h⟩
  · obtain ⟨Z,l,e⟩ := w U j
    exact ⟨Z,List.mem_append.mpr (.inr l),t.trans e⟩
  exact ⟨Z,List.mem_append.mpr (.inl (r Z h)),t.trans d⟩

theorem Singles.economy (s : g.Singles X) (c : Extra P) (k : 2*P.u < g.angle X)
    {v : Int} (b : g.Book X v n)
    (cost : ∀ Y, P.H+P.u < g.angle Y → v+P.u ≤ g.angle Y) : g.Cap (P.H+P.u) n := by
  obtain ⟨xs,m,r⟩ := b
  refine ⟨xs,m,fun Y y => ?_⟩
  obtain ⟨U,t,p⟩ := s Y y
  obtain ⟨Z,d,h⟩ := p.saved c k
  have := cost U p.heavy
  exact ⟨Z,r Z (by omega),t.trans d⟩

theorem Singles.split (s : g.Singles X) (c : Extra P) (b : g.Book X P.H n) :
    g.Cap (P.H+P.u) n ∨
    (g.Cap (P.H+P.u) (n+1) ∧ ∃ Y, g.Fresh X Y) ∨
    (g.Cap (P.H+P.u) (n+2) ∧ ∃ Y Z, g.Fresh X Y ∧ g.Fresh X Z ∧ ¬g.Rel Y Z) := by
  by_cases k : ∃ Y, g.Fresh X Y
  · obtain ⟨Y,p⟩ := k
    by_cases m : ∃ Z, g.Fresh X Z ∧ ¬g.Rel Y Z
    · obtain ⟨Z,j,ne⟩ := m
      have yz : Y ≠ Z := fun e => ne (by rw [e];exact g.rel_refl _)
      refine .inr (.inr ⟨s.charge c b [Y,Z] ?_,Y,Z,p,j,ne⟩)
      intro T q
      by_cases r : Y = T
      · subst T;exact ⟨Y,by simp,g.rel_refl _⟩
      by_cases d : Z = T
      · subst T;exact ⟨Z,by simp,g.rel_refl _⟩
      exact (p.third j q yz r d).elim
    refine .inr (.inl ⟨s.charge c b [Y] ?_,Y,p⟩)
    intro Z d
    exact ⟨Y,by simp,(Classical.byContradiction (fun e => m ⟨Z,d,e⟩)).symm⟩
  exact .inl (s.charge c b [] (fun Y p => (k ⟨Y,p⟩).elim))

end Motion
end Ridge
