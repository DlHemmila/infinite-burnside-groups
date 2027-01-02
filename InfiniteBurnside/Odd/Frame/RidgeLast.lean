import InfiniteBurnside.Odd.Frame.LeastAngle

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

variable {n : Nat} {q : Int} {F : Motion P → Prop}

theorem Floor.single (k : Floor F n q) (c : Extra P) (h : 2*P.H-2*P.u ≤ q)
    (fg : F g) (w : g.Book X P.H n) (s : g.Singles X) :
    g.Cap (P.H+P.u) (n+1) ∧ ∃ Y, g.Fresh X Y := by
  rcases s.split c w with r|d|⟨r,Y,Z,p,v,a⟩
  · exact (k.many g fg r).elim
  · exact d
  have yz : Y ≠ Z := fun e => a (by rw [e];exact g.rel_refl _)
  have := p.pair v yz;have := P.room;have := P.pos
  exact (k.pair c h fg r p.heavy v.heavy (by omega) (v.pair p yz.symm) a).elim

theorem Floor.twin (k : Floor F n q) (c : Extra P) (fg : F g) (w : g.Book X P.H n)
    (p : g.Twin X Y) (h : g.angle X < 2*P.u → 2*P.H-2*P.u ≤ q) :
    n = 0 ∧ q ≤ g.angle Y := by
  have := P.room;have := P.pos
  rcases p.companion with r|⟨r,V,t,d,b,u,v,_,e⟩
  · have l : n = 0 := by
      apply Nat.eq_zero_of_not_pos;intro a
      exact k.many g fg (r.weak a)
    exact ⟨l,k.min g fg (r.weak (by omega)) Y p.heavy⟩
  have hi := h e
  have l : n = 0 := by
    apply Nat.eq_zero_of_not_pos;intro a
    have := k.min g fg (r.weak (by omega)) V t
    omega
  subst n
  have := w.bound Y;have := p.sum
  exact (k.pair c hi fg r t p.heavy (by omega) (by omega) (fun i => d i.symm)).elim

theorem Floor.second (k : Floor F 0 q) (c : Extra P) (h : 2*P.H-P.u ≤ q)
    (fg : F g) (l : g.Limit X (5*P.u)) (s : 0 < g.angle X) (a : g.angle X < P.H) :
    ∃ Y, g.Twin X Y ∧ 2*P.H-P.u ≤ g.angle Y := by
  have := P.room;have := P.pos
  have b : g.Book X P.H 0 := (show g.Limit X P.H from fun Z => by have := l Z;omega).book
  rcases g.cases_at (Int.le_of_lt a) with d|⟨Y,p⟩
  · obtain ⟨r,Y,p⟩ := k.single c (by omega) fg b d
    have := k.min g fg r Y p.heavy
    have := through p.apart 0
    have u : g.L Y X 0 ≤ 5*P.u := by rw [frame p.heavy p.apart p.l,g.slant];exact l _
    have v : g.R Y X 0 ≤ 5*P.u := by rw [p.leg];exact l _
    obtain ⟨i,j,w,t,e⟩ := p.flank c
    have := w.2.2.1 (by omega);have := t.2.2.1 (by omega)
    omega
  have := k.twin c fg b p (fun _ => by omega)
  exact ⟨Y,p,by omega⟩

theorem Floor.last (k : Floor F 0 q) (c : Extra P) (tr : Trail P)
    (fg : F g) (l : g.Limit X P.H) (p : g.Twin X Y)
    (large : q ≤ g.angle Y) (cost : 2*P.H ≤ q + g.angle X) : False := by
  have := P.room;have := P.pos;have := p.sum
  have big : 4*P.u < g.Edge X Y := by
    apply Int.lt_of_not_ge;intro d
    have := p.slow c d
    omega
  have a := p.heavy
  obtain ⟨f,z,r⟩ := k.st g fg Y (by omega)
  have := r.cost;have w := l Y
  obtain ⟨left,right⟩ := p.in_cross c big
  by_cases h : 2*P.u < g.angle X
  · have := left.1 h;have := right.1 h
    exact k.many f z (empty_three c (r.limit (p.cutoff c h big)) (by omega) r.low)
  by_cases hi : P.u < g.angle X
  · have := Space.narrow_sum (p.inward c) left right hi (by omega)
    omega
  have t := Space.count p.caps.1 p.caps.2 (p.inward c)
  have d := p.five (by have := t.2.1 (by omega);omega)
  obtain ⟨Z,u,b⟩ := k.second c (by omega) z (r.limit d) (by omega) r.low
  exact p.no_second c tr r w (by omega) u b

/-- Cyclic selection. The candidate set need only be closed under
correction. There is no assumption about a positive linear drift. -/
theorem Stable.select (st : Stable F) (c : Extra P) (tr : Trail P) (i : ∃ g, F g) :
    ∃ f, F f ∧ ∀ X, f.angle X ≤ P.H := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,q,k,g,h,a,_,X,t,x⟩ := obstruction st i bad
  have := P.pos;have := P.room
  have big : P.H < g.angle X := by omega
  obtain ⟨f,z,r⟩ := st g h X big
  have b := r.book (a.book (Int.le_refl _) big)
  have := r.cost
  rcases f.cases_at (Int.le_of_lt r.low) with s|⟨Y,p⟩
  · by_cases e : 2*P.u < f.angle X
    · exact k.many f z (s.economy c e b (fun _ y => Int.le_of_lt y))
    obtain ⟨d,Y,p⟩ := k.single c (by omega) z b s
    have := k.min f z d Y p.heavy
    have := p.lower c
    omega
  obtain ⟨rfl,u⟩ := k.twin c z b p (fun _ => by omega)
  exact k.last c tr z b.bound p u (by omega)

end Motion
end Ridge
