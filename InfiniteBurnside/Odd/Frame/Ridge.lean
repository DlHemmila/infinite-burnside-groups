import Std

set_option autoImplicit false
set_option maxHeartbeats 900000

/-! Turn angles, with zero assigned when the observer is itself an endpoint. -/
namespace Ridge
structure Space (α : Type) where
  D : α → α → α → Int
  u : Int
  H : Int
  pos : 0 < u
  room : 5*u < H
  sym : ∀ x y z, D x y z = D x z y
  diag : ∀ x y, D x y y = 0
  self : ∀ x y, D x x y = 0
  tri : ∀ x y z w, x ≠ z → D x y w ≤ D x y z + D x z w
  weak : ∀ x y z, 2*u < D x y z → D y x z < u
  pin : ∀ x y z, 4*u < D x y z → D y x z = 0
  finite : ∀ v w, ∃ xs : List α, ∀ y, H < D y v w → y ∈ xs

variable {α : Type} {P : Space α}
namespace Space
variable {x y z t v : α}
theorem ne (h : 0 < P.D x y z) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl; rw [P.self] at h; omega
  · rintro rfl; rw [P.sym,P.self] at h; omega
  · rintro rfl; rw [P.diag] at h; omega

theorem extR (h : P.D x y z = 0) (xy : x ≠ y) (xz : x ≠ z) (t : α) :
    P.D x y t = P.D x z t := by
  have := P.tri x y z t xz
  have := P.tri x z y t xy
  rw [P.sym x z y] at this
  omega

theorem extL (h : P.D x y z = 0) (xy : x ≠ y) (xz : x ≠ z) (t : α) :
    P.D x t y = P.D x t z := by
  rw [P.sym x t y,P.sym x t z,extR h xy xz]

theorem two (hx : P.H < P.D x v t) (hy : 4*P.u < P.D y v t) (n : x ≠ y) :
    P.D x y t = 0 ∧ P.D y x v = 0 ∨ P.D x y v = 0 ∧ P.D y x t = 0 := by
  have := P.pos
  have := P.room
  have xx := P.tri x v y t n
  have yy := P.tri y v x t n.symm
  rw [P.sym x v y] at xx
  rw [P.sym y v x] at yy
  by_cases h : 2*P.u < P.D y x v
  · have := P.weak _ _ _ h
    have a := P.pin x y t (by omega)
    exact .inr ⟨P.pin _ _ _ (by omega),a⟩
  have := P.weak y x t (by omega)
  have a := P.pin x y v (by omega)
  exact .inl ⟨P.pin _ _ _ (by omega),a⟩
end Space

structure Motion (P : Space α) where
  f : Int → α → α
  zero : ∀ x, f 0 x = x
  add : ∀ i j x, f i (f j x) = f (i+j) x
  dist : ∀ i x y z, P.D (f i x) (f i y) (f i z) = P.D x y z
end Ridge

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

def angle (g : Motion P) (X : α) := P.D X (g.f (-1) X) (g.f 1 X)
def Rel (g : Motion P) (X Y : α) := ∃ i, g.f i X = Y
def Edge (g : Motion P) (X Y : α) := P.D Y X (g.f 1 X)

theorem cancel (g : Motion P) (i : Int) (X : α) : g.f (-i) (g.f i X) = X := by
  rw [g.add,show -i+i=0 by omega,g.zero]

theorem inject (g : Motion P) (h : g.f i X = g.f i Y) : X = Y := by
  have := congrArg (g.f (-i)) h
  rwa [g.cancel,g.cancel] at this

theorem Rel.symm (h : g.Rel X Y) : g.Rel Y X := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨-i,g.cancel _ _⟩

theorem Rel.trans (h : g.Rel X Y) (k : g.Rel Y Z) : g.Rel X Z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨j+i,(g.add _ _ _).symm⟩

theorem Rel.angle_eq (h : g.Rel X Y) : g.angle X = g.angle Y := by
  obtain ⟨i,rfl⟩ := h
  unfold angle
  rw [←g.dist i X, g.add, g.add, g.add, g.add,Int.add_comm i (-1),Int.add_comm i 1]

end Motion
end Ridge
