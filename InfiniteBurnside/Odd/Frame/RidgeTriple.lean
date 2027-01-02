import InfiniteBurnside.Odd.Frame.CyclicCut

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

/-- When the pivot has three intermediate positions, the three bounds
hold together. Here X is the middle position. -/
theorem triple (c : Extra P) (b : P.H+P.u < g.angle Y) (n : ¬g.Rel X Y)
    (l : g.L Y X (-1) ≠ 0) (r : g.R Y X 1 ≠ 0) :
    g.angle Y ≤ 8*P.u ∧ g.angle X < 3*P.u ∧ g.angle Y + g.angle X < 10*P.u := by
  have := P.pos;have := P.room
  have a := through n 0
  have k := paired (g:=g) c Y X (-1)
  have m := paired (g:=g) c Y X 0
  simp only [show (-1:Int)+1=0 by omega,Int.zero_add] at k m
  unfold Block at k m
  have ci : 2*P.u < g.L Y X 0 ∧ 2*P.u < g.R Y X 0 ∧
      g.L Y X (-1) < P.u ∧ g.R Y X 1 < P.u ∧ g.angle Y ≤ 8*P.u := by omega
  have left : g.L Y X 0 ≤ g.L Y X (-1) + P.D Y (g.f (-1) X) X := by
    rw [g.L0];exact P.tri _ _ _ _ (unrelated n (-1))
  have right : g.R Y X 0 ≤ g.R Y X 1 + P.D Y X (g.f 1 X) := by
    rw [g.R0,P.sym Y X]
    exact P.tri _ _ _ _ (unrelated n 1)
  obtain ⟨_,i,j,hi,hj,up,_⟩ := hinge c n
  have widths : P.u < P.D Y (g.f (-1) X) X ∧ P.u < P.D Y X (g.f 1 X) ∧
      (2*P.u < P.D Y (g.f (-1) X) X ∨ 2*P.u < P.D Y X (g.f 1 X)) ∧
      (7*P.u < g.angle Y → 2*P.u < P.D Y (g.f (-1) X) X ∧ 2*P.u < P.D Y X (g.f 1 X)) := by
    omega
  have ll := hi.1;have ll' := hi.2.1
  have rr := hj.1;have rr' := hj.2.1
  omega

theorem Twin.center (p : Twin g X Y) (c : Extra P) :
    Doubled g X Y ∨
      g.angle Y ≤ 8*P.u ∧ g.angle X < 3*P.u ∧ g.angle Y + g.angle X < 10*P.u := by
  by_cases l : g.L Y X (-1) = 0
  · by_cases r : g.R Y X 2 = 0
    · exact .inl ⟨p,l,r⟩
    have n : ¬g.Rel (g.f 1 X) Y := fun z => p.apart (Rel.trans ⟨1,rfl⟩ z)
    have k := triple c p.heavy n (by unfold L;rw [g.cancel];exact (g.L0 Y X) ▸ p.a)
      (by unfold R;rw [g.add,show (1:Int)+1 = 2 by omega];exact r)
    rw [← Rel.angle_eq (g:=g) (X:=X) (Y:=g.f 1 X) ⟨1,rfl⟩] at k
    exact .inr k
  exact .inr (triple c p.heavy p.apart l p.c)

/-- The pivot angle, tested at both ends of the length w. -/
theorem Doubled.split (p : Doubled g X Y) (c : Extra P) :
    let a := g.L Y X 0
    let b := g.R Y X 1
    let w := g.Edge X Y
    (3*P.u < w → 3*P.u < a ∨ 3*P.u < b → g.angle X < P.u) ∧
    (∃ i j, Block P a i ∧ Block P w j ∧ g.angle X ≤ i+j) ∧
    (∃ i j, Block P b i ∧ Block P w j ∧ g.angle X ≤ i+j) := by
  obtain ⟨ua,i,j,aa,aj,u,_⟩ := hinge c p.apart
  have n : ¬g.Rel (g.f 1 X) Y := fun z => p.apart (Rel.trans ⟨1,rfl⟩ z)
  obtain ⟨ub,k,m,bk,bm,z,_⟩ := hinge c n
  simp only [g.add,show (-1:Int)+1=0 by omega,g.zero,show (1:Int)+1=2 by omega] at ub bk bm
  rw [←Rel.angle_eq (g:=g) (X:=X) (Y:=g.f 1 X) ⟨1,rfl⟩] at ub z
  rw [frame p.heavy p.apart p.l,exit p.heavy p.apart p.r]
  exact ⟨fun q h => h.elim (fun a => ua a q) (ub q),⟨i,j,aa,aj,u⟩,⟨m,k,bm,bk,by omega⟩⟩
end Motion
end Ridge
