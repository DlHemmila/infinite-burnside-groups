import InfiniteBurnside.Odd.Frame.ThirdAngle

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

/-- Only the effect of pivot rotation, without any signed choice of branch. -/
structure Change (g f : Motion P) (X : α) : Prop where
  high : P.H < g.angle X
  low : f.angle X < P.H
  cost : 2*P.H ≤ g.angle X + f.angle X
  same : f.f (-1) X = g.f (-1) X
  shift : ∀ Z, X ≠ g.f 1 Z → 2*P.H ≤ P.D X (g.f 1 Z) (f.f 1 Z)
  around : ∀ Z, P.D X (f.f 1 X) (f.f 1 Z) = P.D X (g.f 1 X) (g.f 1 Z)
  move : ∃ r : α → α, (∀ Y Z, r Y = r Z → Y = Z) ∧
    (∀ Z, ∃ Y, r Y = Z) ∧ ∀ Y, f.Edge X (r Y) = g.Edge X Y

theorem Change.limit (r : Change g f X) {v : Int} (b : g.Limit X v) : f.Limit X v := by
  obtain ⟨_,_,sur,h⟩ := r.move
  intro Z
  obtain ⟨Y,rfl⟩ := sur Z
  rw [h];exact b Y

theorem Twin.five (p : Twin g X Y)
    (l : 2*P.u < g.L Y X 0 ∨ 2*P.u < g.R Y X 1) : g.Limit Y (5*P.u) := by
  intro Z
  have := P.pos
  apply Int.le_of_not_gt
  intro e
  have w := g.dist (-1) Z Y (g.f 1 Y)
  rw [g.cancel] at w
  unfold Edge at e
  rw [←w] at e
  have a : 4*P.u < P.D (g.f (-1) Z) (g.f (-1) Y) Y := by omega
  have t := p.bound a
  by_cases i : g.f (-1) Z = X
  · rw [i] at a
    have m := p.c;rw [g.slide] at m
    exact m ((P.sym _ _ _).trans (P.pin _ _ _ a))
  have r := P.tri _ (g.f (-1) Y) _ Y i
  rw [P.sym _ X Y] at r
  omega

theorem Limit.rev {v : Int} (b : g.Limit X v) : g.rev.Limit X v := by
  intro Z
  change P.D Z X (g.f (-1) X) ≤ v
  rw [←g.dist 1, g.add,show 1+(-1:Int)=0 by omega,g.zero,P.sym]
  exact b _

theorem Twin.rev (p : Twin g X Y) : g.rev.Twin X (g.f (-1) Y) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [g.rev_angle,←Rel.angle_eq (show g.Rel Y (g.f (-1) Y) from ⟨_,rfl⟩)]
    exact p.heavy
  · rintro ⟨i,h⟩
    change g.f (-i) X = _ at h
    apply p.apart
    exact ⟨1+ -i,by rw [←g.add,h,g.add,show 1+(-1:Int)=0 by omega,g.zero]⟩
  · rw [g.rev.L0]
    change P.D (g.f (-1) Y) (g.f 1 (g.f (-1) Y)) X ≠ 0
    rw [g.add,show 1+(-1:Int)=0 by omega,g.zero]
    have v := p.c
    rwa [g.slide] at v
  rw [g.rev.slide]
  change P.D (g.f 1 (g.f (-1) Y)) (g.f (-1) Y) X ≠ 0
  rw [g.add,show 1+(-1:Int)=0 by omega,g.zero]
  have v := p.a
  rwa [g.L0] at v

theorem Twin.left (p : Twin g X Y) (c : Extra P) (r : Change g f Y)
    (e : g.Edge X Y ≤ P.H) (l : 3*P.u < g.L Y X 0) : f.Shield Y X := by
  refine ⟨by rw [r.same];rwa [g.L0] at l,?_,?_⟩
  · have := P.pos; have := P.room
    have cl := (p.inward c).1 (by omega)
    have d := P.tri Y (g.f 1 Y) X (f.f 1 Y) (unrelated₀ p.apart)
    have s := P.tri Y (g.f 1 Y) (g.f 1 X) X (unrelated p.apart 1)
    rw [P.sym Y X (f.f 1 Y)] at d
    rw [P.sym Y (g.f 1 X) X] at s
    have big := r.shift Y (ends_ne p.heavy).1
    unfold Edge at e
    unfold R at cl
    omega
  rw [r.around]
  exact p.c

theorem Twin.right (p : Twin g X Y) (c : Extra P) (r : Change g f Y)
    (e : g.Edge X Y ≤ P.H) (l : 3*P.u < g.R Y X 1) : f.rev.Shield Y (f.f 1 X) := by
  refine ⟨?_,?_,?_⟩
  · change 3*P.u < P.D Y (f.f 1 Y) (f.f 1 X)
    rw [r.around];exact l
  · change 4*P.u < P.D Y (f.f (-1) Y) (f.f 1 X)
    have := P.pos; have := P.room
    have cl := (p.inward c).2.1 (by omega)
    have d := P.tri Y (g.f 1 X) (g.f (-1) Y) (f.f 1 X) (ends_ne p.heavy).2
    have s := P.tri Y (g.f (-1) Y) X (g.f 1 X) (unrelated₀ p.apart)
    rw [P.sym Y (g.f 1 X) (g.f (-1) Y)] at d
    have big := r.shift X (unrelated p.apart 1)
    unfold Edge at e
    rw [g.L0] at cl
    rw [r.same];omega
  change P.D Y (f.f (-1) Y) (f.f (-1) (f.f 1 X)) ≠ 0
  rw [r.same,f.cancel]
  have v := p.a
  rwa [g.L0] at v

theorem Twin.no_second (p : Twin g X Y) (c : Extra P) (tr : Trail P)
    (r : Change g f Y) (e : g.Edge X Y ≤ P.H) (b : 2*P.H-P.u ≤ g.angle Y)
    (q : Twin f Y Z) (z : 2*P.H-P.u ≤ f.angle Z) : False := by
  have := P.room;have := P.pos;have := p.sum
  have t := (Space.count p.caps.1 p.caps.2 (p.inward c)).2.1 (by omega)
  have cut := r.limit (p.five (by omega))
  rcases t with a|a
  · exact (p.left c r e a).stop c tr q cut z
  exact (p.right c r e a).stop c tr q.rev cut.rev (by rw [f.rev_angle,
    ←Rel.angle_eq (show f.Rel Z (f.f (-1) Z) from ⟨_,rfl⟩)];exact z)

end Motion
end Ridge
