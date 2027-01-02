import InfiniteBurnside.Odd.Frame.RidgeExtra

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

/-- The pivot X is internal at two adjacent copies of the heavy line. -/
structure Twin (g : Motion P) (X Y : α) : Prop where
  heavy : P.H + P.u < g.angle Y
  apart : ¬g.Rel X Y
  a : g.L Y X 0 ≠ 0
  c : g.R Y X 1 ≠ 0

/-- Exactly one intermediate place is possible here, including the case
when the passage jumps directly from one extreme to the other. -/
structure Sole (g : Motion P) (X Y : α) : Prop where
  heavy : P.H + P.u < g.angle Y
  apart : ¬g.Rel X Y
  l : g.L Y X (-1) = 0
  r : g.R Y X 1 = 0

structure Doubled (g : Motion P) (X Y : α)  : Prop extends Twin g X Y where
  l : g.L Y X (-1) = 0
  r : g.R Y X 2 = 0

theorem ends_ne (h : P.H + P.u < g.angle Y) : Y ≠ g.f 1 Y ∧ Y ≠ g.f (-1) Y :=
  high_ne (by have := P.pos;omega)

theorem frame (h : P.H+P.u < g.angle Y) (n : ¬g.Rel X Y)
    (l : g.L Y X (-1) = 0) :
    g.L Y X 0 = P.D Y (g.f (-1) X) X := by
  rw [g.L0, Space.extR l (ends_ne h).2 (unrelated n _)]

theorem exit (h : P.H+P.u < g.angle Y) (n : ¬g.Rel X Y)
    (r : g.R Y X 2 = 0) :
    g.R Y X 1 = P.D Y (g.f 1 X) (g.f 2 X) := by
  unfold R
  rw [Space.extR r (ends_ne h).1 (unrelated n _), P.sym]

theorem paired (c : Extra P) (Y X : α) (i : Int) :
    Block P (g.L Y X i) (g.R Y X (i+1)) := by
  rw [g.after]
  exact c.block _ _ _

theorem Sole.present (p : Sole g X Y) :
    P.D Y (g.f (-1) X) (g.f 1 X) = g.angle Y := by
  rw [←Space.extR p.l (ends_ne p.heavy).2 (unrelated p.apart _),
      ←Space.extL p.r (ends_ne p.heavy).1 (unrelated p.apart _)]
  rfl

theorem Sole.leg (p : Sole g X Y) : g.R Y X 0 = g.Edge X Y := by
  rw [g.R0, Space.extR p.r (ends_ne p.heavy).1 (unrelated p.apart _),P.sym];rfl

theorem Twin.caps (p : Twin g X Y) :
    g.L Y X 0 ≤ 4*P.u ∧ g.R Y X 1 ≤ 4*P.u := by
  have a := p.a
  have b := p.c
  rw [g.L0] at a ⊢
  rw [g.slide] at b ⊢
  exact ⟨Int.le_of_not_gt (fun t => b (P.pin _ _ _ t)), Int.le_of_not_gt (fun t => a (P.pin _ _ _ t))⟩

theorem Twin.sum (p : Twin g X Y) : g.angle Y ≤ g.L Y X 0 + g.Edge X Y + g.R Y X 1 := by
  have a := through p.apart 0
  have b := P.tri Y (g.f 1 Y) (g.f 1 X) X (unrelated p.apart 1)
  rw [P.sym Y (g.f 1 X) X] at b
  rw [g.R0] at a
  unfold Edge R
  omega

theorem Twin.inward (_p : Twin g X Y) (c : Extra P) :
    Block P (g.L Y X 0) (g.R Y X 1) := paired c Y X 0

theorem Twin.pivot (p : Twin g X Y) (w : 4*P.u < g.Edge X Y) :
    g.angle X = P.D X (g.f (-1) Y) Y := by
  have k := P.pin Y X (g.f 1 X) w
  have r := P.pin Y (g.f 1 X) X (by rw [P.sym];exact w)
  rw [←g.dist (-1),g.cancel] at r
  have n : X ≠ g.f (-1) Y := fun e => p.apart ⟨1,by rw [e,g.add,show (1:Int)+ -1=0 by omega,g.zero]⟩
  have h := P.pos
  obtain ⟨a,b,t⟩ := Space.ne (Int.lt_trans (by omega : (0:Int) < 4*P.u) (show 4*P.u < P.D Y X (g.f 1 X) from w))
  have ta : X ≠ g.f (-1) X := by
    intro e
    have t' := congrArg (g.f 1) e
    rw [g.add,show (1:Int)+ -1=0 by omega,g.zero] at t'
    exact t t'.symm
  rw [Space.extR r n ta,Space.extL k a.symm t];rfl

theorem Twin.in_cross (p : Twin g X Y) (c : Extra P) (w : 4*P.u < g.Edge X Y) :
    Block P (g.angle X) (g.L Y X 0) ∧ Block P (g.angle X) (g.R Y X 1) := by
  rw [p.pivot w,g.L0,g.slide]
  constructor
  · rw [P.sym X, P.sym Y];exact c.block _ _ _
  rw [P.sym (g.f (-1) Y)];exact c.block _ _ _

theorem Twin.cutoff (p : Twin g X Y) (c : Extra P) (s : 2*P.u < g.angle X)
    (w : 4*P.u < g.Edge X Y) (Z : α) : g.Edge Y Z ≤ 4*P.u := by
  have m := p.a
  have r := p.c
  rw [g.L0] at m
  rw [g.slide] at r
  apply Int.le_of_not_gt
  intro v
  rw [p.pivot w] at s
  have t : 4*P.u < P.D (g.f (-1) Z) (g.f (-1) Y) Y := by
    have e := g.dist (-1) Z Y (g.f 1 Y)
    rw [g.cancel] at e
    rw [e];exact v
  by_cases q : X = g.f (-1) Z
  · -- if the path uses X itself, pinning at X already contradicts the two offsets
    rw [←q] at t
    exact r ((P.sym _ _ _).trans (P.pin _ _ _ t))
  rcases c.cross _ _ _ _ q s t with a|a
  · have l := P.pin _ _ _ t
    have nn := (Space.ne (Int.lt_trans (by have := P.pos;omega : (0:Int) < 4*P.u) t)).1
    have nx : g.f (-1) Y ≠ X := (Space.ne (Int.lt_trans (by have := P.pos;omega : (0:Int)<2*P.u) s)).1.symm
    exact r ((P.sym _ _ _).trans ((Space.extR a nx nn.symm _).trans l))
  have l := P.pin (g.f (-1) Z) Y (g.f (-1) Y) (by rw [P.sym];exact t)
  have nn := (Space.ne (Int.lt_trans (by have := P.pos;omega : (0:Int) < 4*P.u) t)).2.1
  exact m ((P.sym _ _ _).trans ((Space.extR a (unrelated₀ p.apart) nn.symm _).trans l))

end Motion
end Ridge
