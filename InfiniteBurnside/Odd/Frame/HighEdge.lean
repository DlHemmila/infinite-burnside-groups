import InfiniteBurnside.Odd.Frame.PivotRead

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

theorem edge_in (h : P.H < g.Edge X Y) :
    X ≠ Y ∧ X ≠ g.f (-1) Y ∧
      P.D X (g.f 1 X) Y = 0 ∧ P.D X (g.f (-1) X) (g.f (-1) Y) = 0 := by
  have := P.pos;have := P.room
  unfold Edge at h
  obtain ⟨yx,yn,_⟩ := Space.ne (Int.lt_trans (by omega : (0:Int) < P.H) h)
  have e := P.pin Y (g.f 1 X) X (by rw [P.sym];omega)
  have d := P.pin Y X (g.f 1 X) (by omega)
  have c := g.dist (-1) (g.f 1 X) Y X
  rw [g.cancel, e] at c
  refine ⟨yx.symm,?_,(P.sym _ _ _).trans d,(P.sym _ _ _).trans c⟩
  intro eq
  apply yn
  rw [eq,g.add,show (1:Int) + -1 = 0 by omega,g.zero]

theorem edge_invert (h : P.H < g.Edge X Y) :
    P.H < g.rev.Edge (g.f 1 X) Y := by
  unfold Edge at *
  simp only [rev,g.cancel,P.sym _ (g.f 1 X) X]
  exact h

theorem edge_freeze (ax : 4*P.u < g.angle X) (h : P.H < g.Edge X Y) :
    P.D Y (g.f (-1) Y) X = 0 := by
  obtain ⟨a,b,c,d⟩ := edge_in h
  obtain ⟨xn,xp⟩ := next_ne ax
  have k : 4*P.u < P.D X Y (g.f (-1) Y) := by
    rw [←Space.extR c xn a,←Space.extL d xp b,P.sym]
    exact ax
  rw [P.sym]
  exact P.pin _ _ _ k

theorem edge_angle (ax : 4*P.u < g.angle X) (h : P.H < g.Edge X Y) :
    g.angle Y = g.Edge X Y := by
  have := P.pos;have := P.room
  have a := edge_freeze ax h
  have k : 4*P.u < g.rev.angle (g.f 1 X) := by
    rw [g.rev_angle,←Rel.angle_eq (g:=g) (X:=X) ⟨1,rfl⟩]
    exact ax
  have b := edge_freeze k (edge_invert h)
  simp only [rev,Int.neg_neg] at b
  unfold Edge at h
  obtain ⟨yx,yn,_⟩ := Space.ne (Int.lt_trans (by omega : (0:Int) < P.H) h)
  obtain ⟨xy,xb,c,d⟩ := edge_in h
  have prev : Y ≠ g.f (-1) Y := by
    have v : 0 < P.D X Y (g.f (-1) Y) := by
      rw [←Space.extR c (next_ne ax).1 xy,←Space.extL d (next_ne ax).2 xb,P.sym]
      change 0 < g.angle X
      omega
    exact (Space.ne v).2.2
  have next : Y ≠ g.f 1 Y := fun e => prev (by rw [e,g.cancel];exact e.symm)
  unfold angle Edge
  rw [Space.extR a prev yx,Space.extL b next yn]

theorem forward (ax : 4*P.u < g.angle X) (h : P.H < g.Edge X Y) (hi : 0 ≤ i) :
    X ≠ g.f i Y ∧ P.D X (g.f 1 X) (g.f i Y) = 0 := by
  have nx := next_ne ax
  have e := edge_in h
  suffices ∀ k : Nat, X ≠ g.f k Y ∧ P.D X (g.f 1 X) (g.f k Y) = 0 by
    simpa only [Int.toNat_of_nonneg hi] using this i.toNat
  intro k
  induction k with
  | zero => simp only [Int.ofNat_zero,g.zero];exact ⟨e.1,e.2.2.1⟩
  | succ k ih =>
    have t := Space.extL ih.2 nx.1 ih.1 (g.f (-1) X)
    change g.angle X = _ at t
    have big := ax
    rw [t, ←g.dist 1,g.add,g.add,show (1:Int)+ -1=0 by omega,g.zero,
        show 1+(k:Int) = ↑(k+1:Nat) by omega] at big
    have := P.pos
    exact ⟨(Space.ne (Int.lt_trans (by omega : (0:Int) < 4*P.u) big)).2.2,P.pin _ _ _ big⟩

theorem edge_apart (ax : 4*P.u < g.angle X) (h : P.H < g.Edge X Y) : ¬g.Rel X Y := by
  rintro ⟨j,rfl⟩
  by_cases e : j ≤ 0
  · exact (forward ax h (show 0 ≤ -j by omega)).1 (g.cancel _ _).symm
  obtain ⟨_,p,_,r⟩ := edge_in h
  rw [g.add] at p r
  by_cases k : -1+j = 0
  · rw [k,g.zero] at p;exact p rfl
  have d := straight ax (show 0 < -1+j by omega)
  have t := Space.extL d.2 (next_ne ax).1 d.1 (g.f (-1) X)
  rw [r] at t
  unfold angle at ax
  have := P.pos
  omega

theorem edge_unique (ax : 4*P.u < g.angle X) (h : P.H < g.Edge X Y)
    (k : P.H < g.Edge X Z) (rel : g.Rel Y Z) : Y = Z := by
  have impossible (U V : α) (u : P.H < g.Edge X U) (v : P.H < g.Edge X V)
      (i : Int) (hi : 0 < i) (e : g.f i U = V) : False := by
    have c := forward ax u (show 0 ≤ -1+i by omega)
    rw [←g.add,e] at c
    have t := Space.extL c.2 (next_ne ax).1 c.1 (g.f (-1) X)
    rw [(edge_in v).2.2.2] at t
    unfold angle at ax
    have := P.pos
    omega
  obtain ⟨i,q⟩ := rel
  by_cases e : i = 0
  · rwa [e,g.zero] at q
  by_cases j : 0 < i
  · exact (impossible _ _ h k _ j q).elim
  exact (impossible _ _ k h (-i) (by omega) (by rw [←q,g.cancel])).elim
end Motion
end Ridge
