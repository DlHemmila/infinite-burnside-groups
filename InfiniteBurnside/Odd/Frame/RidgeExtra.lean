import InfiniteBurnside.Odd.Frame.HighEdge

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}

/-- Four geometric inputs beyond the two laws. `cross` has four
observers. The one-dimensional distances alone do not express it. -/
structure Extra (P : Space α) : Prop where
  untied : ∀ Y X Z, P.D Y X Z ≠ P.H
  symmetric : ∀ Y X Z, 3*P.u < 2*P.D Y X Z → 2*P.D X Y Z ≤ 3*P.u
  arms : ∀ Y X U V, 3*P.u < P.D Y X U → 3*P.u < P.D Y X V → P.D X U V < P.u
  cross : ∀ X Z U V, X ≠ Z → 2*P.u < P.D X U V → 4*P.u < P.D Z U V →
    P.D U X Z = 0 ∨ P.D V X Z = 0

def Block (P : Space α) (a b : Int) : Prop :=
  (2*P.u < a → b < P.u) ∧ (2*P.u < b → a < P.u) ∧
  (4*P.u < a → b = 0) ∧ (4*P.u < b → a = 0) ∧
  (3*P.u < 2*a → 2*b ≤ 3*P.u) ∧ (3*P.u < 2*b → 2*a ≤ 3*P.u)

theorem Extra.block (c : Extra P) (X Y Z : α) :
    Block P (P.D X Y Z) (P.D Y X Z) :=
  ⟨P.weak _ _ _,P.weak _ _ _,P.pin _ _ _,P.pin _ _ _,c.symmetric _ _ _,c.symmetric _ _ _⟩

namespace Motion
variable {g f : Motion P} {X Y V U : α} {i : Int}
theorem high_ne (b : P.H < g.angle Y) : Y ≠ g.f 1 Y ∧ Y ≠ g.f (-1) Y :=
  next_ne (by have := P.pos;have := P.room;omega)

theorem unrelated {X Y : α} (ne : ¬g.Rel X Y) (i : Int) : Y ≠ g.f i X :=
  fun a => ne ⟨i,a.symm⟩

theorem unrelated₀ (ne : ¬g.Rel X Y) : Y ≠ X :=
  fun a => ne ⟨0,(g.zero _).trans a.symm⟩

theorem pivotLong (c : Extra P) (ne : ¬g.Rel X Y)
    (h : 3*P.u < P.D Y (g.f (-1) X) X)
    (k : 3*P.u < P.D Y X (g.f 1 X)) : g.angle X < P.u := by
  have _ := ne
  rw [P.sym] at h
  exact c.arms Y X (g.f (-1) X) (g.f 1 X) h k

theorem hinge (c : Extra P) (ne : ¬g.Rel X Y) :
    let a := P.D Y (g.f (-1) X) X
    let b := P.D Y X (g.f 1 X)
    (3*P.u < a → 3*P.u < b → g.angle X < P.u) ∧
    ∃ r s, Block P a r ∧ Block P b s ∧ g.angle X ≤ r+s ∧
      (r = 0 → g.angle X = s) ∧ (s = 0 → g.angle X = r) := by
  have p := c.block Y X (g.f (-1) X)
  rw [P.sym Y] at p
  have r := c.block Y X (g.f 1 X)
  have a := P.tri X (g.f (-1) X) Y (g.f 1 X) (unrelated₀ ne).symm
  rw [P.sym X (g.f (-1) X) Y] at a
  refine ⟨pivotLong c ne,_,_,p,r,a,?_,?_⟩
  · intro e
    have := P.pos
    by_cases h : X = g.f (-1) X
    · rw [←h] at e
      have g0 := congrArg (g.f 1) h
      rw [g.add,show (1:Int)+ -1=0 by omega,g.zero] at g0
      simp [angle,←h,g0,P.sym X Y X,P.diag,P.self]
    exact (Space.extR e (unrelated₀ ne).symm h _).symm
  intro e
  by_cases h : X = g.f 1 X
  · have g0 := congrArg (g.f (-1)) h
    rw [g.cancel] at g0
    simp [angle,←h,g0,P.sym X Y X,P.diag,P.self]
  unfold angle;rw [P.sym]
  exact (Space.extR e (unrelated₀ ne).symm h _).symm

theorem L0 (g : Motion P) (Y X : α) : g.L Y X 0 = P.D Y (g.f (-1) Y) X := by
  unfold L;rw [g.zero]
theorem R0 (g : Motion P) (Y X : α) : g.R Y X 0 = P.D Y (g.f 1 Y) X := by
  unfold R;rw [g.zero]

theorem slide (g : Motion P) (Y X : α) :
    g.R Y X 1 = P.D (g.f (-1) Y) Y X := by
  simpa only [Int.zero_add,g.zero] using g.after Y X 0

theorem slant (g : Motion P) (Y X : α) :
    P.D Y (g.f (-1) X) X = g.Edge X (g.f 1 Y) := by
  rw [←g.dist 1,g.add,show (1:Int)+ -1=0 by omega,g.zero];rfl

end Motion
end Ridge
