import InfiniteBurnside.Odd.Frame.RidgeSingle

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

/-- An edge ceiling for a chosen pivot. -/
def Limit (g : Motion P) (X : α) (b : Int) := ∀ Z, g.Edge X Z ≤ b

/-- Every line reaching far enough on this edge has the same incidence
conditions at the two ends. -/
theorem Twin.bound (p : Twin g X Y) {Z : α} (e : 4*P.u < P.D Z (g.f (-1) Y) Y) :
    let I := g.f (-1) Y
    P.D Z I X ≤ 4*P.u ∧ P.D Z Y X ≤ 4*P.u ∧
    (2*P.u < g.L Y X 0 → P.D Z Y X < P.u) ∧
    (2*P.u < g.R Y X 1 → P.D Z I X < P.u) ∧
    (2*P.u < P.D Z I X → g.R Y X 1 < P.u) ∧
    (2*P.u < P.D Z Y X → g.L Y X 0 < P.u) := by
  have := P.pos
  have l := (ends_ne p.heavy).2
  obtain ⟨a,b,_⟩ := Space.ne (Int.lt_trans (by omega : (0:Int) < 4*P.u) e)
  have j := P.pin _ _ _ e
  have k := P.pin Z Y (g.f (-1) Y) (by rw [P.sym];exact e)
  have u := p.a;have v := p.c
  rw [g.L0,←Space.extR k b.symm l] at u ⊢
  rw [g.slide,←Space.extR j a.symm l.symm] at v ⊢
  exact ⟨Int.le_of_not_gt (fun t => v (P.pin _ _ _ t)),
    Int.le_of_not_gt (fun t => u (P.pin _ _ _ t)),
    P.weak _ _ _,P.weak _ _ _,P.weak _ _ _,P.weak _ _ _⟩

theorem Twin.between (p : Twin g X Y) {Z : α} (e : P.H+P.u < P.D Z (g.f (-1) Y) Y) :
    P.D Z (g.f (-1) Y) Y ≤ 8*P.u ∧ 2*P.u < P.D Z (g.f (-1) Y) X ∧
    2*P.u < P.D Z Y X ∧ g.L Y X 0 < P.u ∧ g.R Y X 1 < P.u ∧
    4*P.u < g.Edge X Y ∧ g.angle X < 2*P.u := by
  have := P.pos;have := P.room
  have a : 4*P.u < P.D Z (g.f (-1) Y) Y := by omega
  have t := p.bound a
  by_cases i : Z = X
  · rw [i] at a
    have m := p.c;rw [g.slide] at m
    exact (m ((P.sym _ _ _).trans (P.pin _ _ _ a))).elim
  have r := P.tri _ (g.f (-1) Y) _ Y i
  rw [P.sym _ X Y] at r
  have il : 2*P.u < P.D Z (g.f (-1) Y) X := by omega
  have ir : 2*P.u < P.D Z Y X := by omega
  have u := P.weak Z X (g.f (-1) Y) (by rw [P.sym];exact il)
  have v := P.weak Z X Y (by rw [P.sym];exact ir)
  have d := P.tri X (g.f (-1) Y) Z Y (Ne.symm i)
  rw [P.sym X (g.f (-1) Y) Z] at d
  have := p.sum;have := p.heavy
  have w : 4*P.u < g.Edge X Y := by omega
  rw [p.pivot w]
  omega

theorem Twin.unique (p : Twin g X Y) {Z T : α}
    (e : P.H+P.u < P.D Z (g.f (-1) Y) Y)
    (f : P.H+P.u < P.D T (g.f (-1) Y) Y) : Z = T := by
  have := P.pos;have := P.room
  by_cases k : Z = T
  · exact k
  have l := p.between e
  have r := p.between f
  have u := P.weak Z T X
  have d := Space.two (by omega : P.H < P.D Z (g.f (-1) Y) Y)
    (by omega : 4*P.u < P.D T (g.f (-1) Y) Y) k
  obtain ⟨a,b,_⟩ := Space.ne (Int.lt_trans (by omega : (0:Int)<P.H+P.u) e)
  obtain ⟨m,n,_⟩ := Space.ne (Int.lt_trans (by omega : (0:Int)<P.H+P.u) f)
  rcases d with ⟨g1,g2⟩|⟨g1,g2⟩
  · rw [Space.extR g1 k b,Space.extR g2 (Ne.symm k) m] at u
    omega
  rw [Space.extR g1 k a,Space.extR g2 (Ne.symm k) n] at u
  omega
end Motion
end Ridge
