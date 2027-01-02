import InfiniteBurnside.Odd.Frame.Companion

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

variable {n : Nat} {q : Int} {F : Motion P → Prop}

/-- A putative obstruction after minimizing the number of heavy
orbits (n+1), then the least heavy angle q at that count. -/
structure Floor (F : Motion P → Prop) (n : Nat) (q : Int) : Prop where
  st : Stable F
  many : ∀ g, F g → ¬g.Cap (P.H+P.u) n
  min : ∀ g, F g → g.Cap (P.H+P.u) (n+1) →
    ∀ Y, P.H+P.u < g.angle Y → q ≤ g.angle Y

theorem least (p : Nat → Prop) (e : ∃ n, p n) : ∃ n, p n ∧ ∀ i, p i → n ≤ i := by
  obtain ⟨n,h⟩ := e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ i, i < n ∧ p i
    · obtain ⟨i,a,k⟩ := b
      exact ih i a k
    exact ⟨n,h,fun i k => Nat.le_of_not_gt fun a => b ⟨i,a,k⟩⟩

theorem no_angles (s : Stable F) (h : F g) (k : g.Cap (P.H+P.u) 0) :
    ∃ f, F f ∧ ∀ X, f.angle X ≤ P.H := by
  obtain ⟨f,u,r,_⟩ := s.clear h k
  exact ⟨f,u,r.empty⟩

theorem obstruction (s : Stable F) (i : ∃ g, F g)
    (a : ¬∃ f, F f ∧ ∀ X, f.angle X ≤ P.H) :
    ∃ n q, Floor F n q ∧ ∃ g, F g ∧ g.Cap P.H (n+1) ∧ g.Clear ∧
      ∃ X, P.H+P.u < g.angle X ∧ g.angle X = q := by
  have := P.pos;have := P.room
  have k : ∃ n, ∃ g, F g ∧ g.Cap (P.H+P.u) n := by
    obtain ⟨g,h⟩ := i
    obtain ⟨n,u⟩ := cap_finite g (show P.H ≤ P.H+P.u by omega)
    exact ⟨n,g,h,u⟩
  obtain ⟨n,⟨g,h,k⟩,lo⟩ := least _ k
  cases n with
  | zero => exact (a (no_angles s h k)).elim
  | succ n =>
    have m : ∀ f, F f → ¬f.Cap (P.H+P.u) n :=
      fun f l r => by have := lo n ⟨f,l,r⟩;omega
    have v : ∃ Y, P.H+P.u < g.angle Y := by
      apply Classical.byContradiction;intro r
      exact a (no_angles s h (Cap.nil fun Y => Int.le_of_not_gt fun p => r ⟨Y,p⟩))
    obtain ⟨Y,y⟩ := v
    have w : ∃ d, ∃ f, F f ∧ f.Cap (P.H+P.u) (n+1) ∧
        ∃ Z, P.H+P.u < f.angle Z ∧ (f.angle Z).toNat = d :=
      ⟨_,g,h,k,Y,y,rfl⟩
    obtain ⟨d,⟨f,t,r,Z,b,c⟩,min⟩ := least _ w
    have fl : Floor F n (f.angle Z) :=
      ⟨s,m,fun j fj cj U jU => by
        have := min (j.angle U).toNat ⟨j,fj,cj,U,jU,rfl⟩;omega⟩
    obtain ⟨u,z,e,l,p⟩ := s.clear t r
    obtain ⟨X,_,m',_⟩ := p Z Z b b
    exact ⟨n,f.angle Z,fl,u,z,e,l,X,by omega,m'⟩

theorem Book.empty {t : Int} (h : g.Book X t 0) : g.Limit X t := by
  obtain ⟨xs,w,k⟩ := h
  intro Z;apply Int.le_of_not_gt;intro e
  have := List.length_pos_of_mem (k Z e);omega

theorem Floor.reserved (k : Floor F n q) (c : Extra P) (h : 2*P.H-2*P.u ≤ q)
    (fg : F g) (w : g.Cap P.H (n+2)) (pivot : g.angle X < 2*P.H-2*P.u)
    (big : P.H < g.angle X) (reserve : P.H < g.angle Y)
    (y : g.angle Y < P.H+2*P.u) (d : ¬g.Rel X Y) : False := by
  obtain ⟨f,j,r⟩ := k.st g fg X big
  have := P.pos;have := P.room;have := r.cost;have := r.low
  have s : 2*P.u < f.angle X := by omega
  obtain ⟨Z,_,z⟩ := direct reserve d (by omega)
  have b := r.book (w.book (Int.le_refl _) big)
  have lim := r.book ((w.book (Int.le_refl _) big).skip
    (show P.H < g.Edge X Z by omega) (show g.Edge X Z ≤ P.H+2*P.u by omega))
  rcases f.cases_at (Int.le_of_lt r.low) with t|⟨U,p⟩
  · have fa := t.economy c s b fun _ e => Int.le_of_lt e
    exact k.many f j (t.economy c s lim (fun V e => by have := k.min f j fa V e;omega))
  have one : f.Cap (P.H+P.u) 1 := by
    rcases p.companion with a|⟨_,V,_,_,_,_,_,_,a⟩
    · exact a
    omega
  have nn : n = 0 := by
    apply Nat.eq_zero_of_not_pos;intro hi
    exact k.many f j (one.weak hi)
  subst n
  have lg := k.min f j one U p.heavy
  have edge : f.Edge X U ≤ P.H+2*P.u := lim.empty U
  have j4 : 4*P.u < f.Edge X U := by
    apply Int.lt_of_not_ge;intro p4
    have := (p.slow c p4).2.1 s;omega
  obtain ⟨A,B⟩ := p.in_cross c j4
  have := A.1 s;have := B.1 s;have := p.sum
  have := p.heavy
  obtain ⟨l,fl,ch⟩ := k.st f j U (by omega)
  have := ch.cost
  obtain ⟨a,u⟩ := narrow c (ch.limit (p.cutoff c s j4)) (by omega) ch.low
  apply k.many l fl
  exact Cap.nil fun V => Int.le_of_not_gt fun t => by
    have := k.min l fl a V t;have := u V t;omega

theorem Floor.pair (k : Floor F n q) (c : Extra P) (h : 2*P.H-2*P.u ≤ q)
    (fg : F g) (w : g.Cap (P.H+P.u) (n+2))
    (x : P.H+P.u < g.angle X) (y : P.H+P.u < g.angle Y)
    (big : g.angle X < 2*P.H-2*P.u) (small : g.angle Y < P.H+2*P.u)
    (d : ¬g.Rel X Y) : False := by
  have := P.pos
  obtain ⟨f,j,b,_,e⟩ := k.st.clear fg w
  obtain ⟨U,V,u,v,t⟩ := e X Y x y
  exact k.reserved (X:=U) (Y:=V) c h j b (by omega) (by omega) (by omega) (by omega)
    (fun z => d (t z))
end Motion
end Ridge
