import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order

set_option autoImplicit false
set_option linter.unusedVariables false

/-!
# Projections with two laws

`p X z` is the coordinate of the object `z` on the line `X`.  Two laws are used.

* `W`: more than `2 lam` on one of two lines leaves less than `lam` on the other.
* `S`: more than `a` on one of two lines makes the reading on the other exact.

A turn at a line moves its coordinate by `2 H`.  The only numerical assumptions are
`4 lam ≤ a` and `a + lam < H`.
-/
namespace Sharp
open Tight (dst)

structure Proj (α : Type) where
  line : α → Prop
  p : α → α → Int
  lam : Int
  a : Int
  H : Int
  lam_pos : 0 < lam
  wide : 4 * lam ≤ a
  half : a + lam < H
  W : ∀ X Y z, line X → line Y → X ≠ Y → z ≠ X → z ≠ Y →
    2 * lam < dst (p Y X) (p Y z) → dst (p X Y) (p X z) < lam
  S : ∀ X Y z, line X → line Y → X ≠ Y → z ≠ X → z ≠ Y →
    a < dst (p Y X) (p Y z) → p X Y = p X z
  F : ∀ u v, ∃ xs : List α, ∀ Y, line Y → Y ≠ u → Y ≠ v → H < dst (p Y u) (p Y v) → Y ∈ xs

structure Rot {α : Type} (P : Proj α) where
  rot : α → Int → α → α
  zero : ∀ X z, P.line X → rot X 0 z = z
  add : ∀ X j k z, P.line X → rot X j (rot X k z) = rot X (j + k) z
  fix : ∀ X k, P.line X → rot X k X = X
  line_iff : ∀ X k z, P.line X → (P.line (rot X k z) ↔ P.line z)
  shift : ∀ X k z, P.line X → z ≠ X → P.p X (rot X k z) = P.p X z + k * (2 * P.H)
  equi : ∀ X k Y, P.line X → P.line Y →
    ∃ c, ∀ z, z ≠ Y → P.p (rot X k Y) (rot X k z) = P.p Y z + c
  conj : ∀ X j Y k z, P.line X → P.line Y →
    rot (rot X j Y) k (rot X j z) = rot X j (rot Y k z)
  odd : ∀ X u v k, P.line X → u ≠ X → v ≠ X → P.p X u - P.p X v ≠ (2 * k + 1) * P.H

namespace Proj
variable {α : Type} (P : Proj α)

/-- The distance of `u` and `v` seen from the line `Y`. -/
def d (Y u v : α) : Int := dst (P.p Y u) (P.p Y v)

/-- `X` sees `z` more than half a turn from the base point. -/
def Viol (o z X : α) : Prop := P.line X ∧ X ≠ z ∧ P.H < P.d X o z

/-- No line sees `t` more than half a turn from the base point. -/
def Tight (o t : α) : Prop := ∀ X, P.line X → X ≠ t → P.d X o t < P.H

/-- `X` comes before `Y` on the way from `o` to `z`. -/
def Lt (o z X Y : α) : Prop := P.p X Y = P.p X z ∧ P.p Y X = P.p Y o

end Proj

/-- Linear arithmetic after unfolding distances. -/
macro "arith" : tactic =>
  `(tactic| (simp only [Proj.d, Proj.Lt, Tight.dst] at *; omega))

namespace Proj
variable {α : Type} {P : Proj α} {o z X Y U V : α}

theorem sizes (P : Proj α) : 0 < P.lam ∧ 4 * P.lam ≤ P.a ∧ P.a + P.lam < P.H ∧ 0 < P.H := by
  have := P.lam_pos
  have := P.wide
  have := P.half
  omega

theorem line_ne (no : ¬ P.line o) (lX : P.line X) : o ≠ X := fun e => no (e ▸ lX)

/-- Two violations are comparable. -/
theorem Viol.cmp (no : ¬ P.line o) (vX : P.Viol o z X) (vY : P.Viol o z Y) (ne : X ≠ Y) :
    P.Lt o z X Y ∨ P.Lt o z Y X := by
  obtain ⟨lX, Xz, hX⟩ := vX
  obtain ⟨lY, Yz, hY⟩ := vY
  have size := P.sizes
  have oX := line_ne no lX
  have oY := line_ne no lY
  by_cases c : 2 * P.lam < P.d X Y z
  · right
    have w := P.W Y X z lY lX ne.symm Yz.symm Xz.symm (by unfold d at c; exact c)
    have s1 := P.S X Y o lX lY ne oX oY (by arith)
    have s2 := P.S Y X z lY lX ne.symm Yz.symm Xz.symm (by rw [s1]; arith)
    exact ⟨s2, s1⟩
  · left
    have w := P.W Y X o lY lX ne.symm oY oX (by arith)
    have s1 := P.S X Y z lX lY ne Xz.symm Yz.symm (by arith)
    have s2 := P.S Y X o lY lX ne.symm oY oX (by rw [s1]; arith)
    exact ⟨s1, s2⟩

/-- The violations of a violation are the earlier ones, with the same angles. -/
theorem Viol.sub (no : ¬ P.line o) (vY : P.Viol o z Y) (vU : P.Viol o Y U) :
    P.Viol o z U ∧ P.Lt o z U Y ∧ P.d U o Y = P.d U o z := by
  obtain ⟨lY, Yz, hY⟩ := vY
  obtain ⟨lU, UY, hU⟩ := vU
  have size := P.sizes
  have s1 := P.S Y U o lY lU UY.symm (line_ne no lY) (line_ne no lU) (by arith)
  have Uz : U ≠ z := by
    rintro rfl
    arith
  have s2 := P.S U Y z lU lY UY Uz.symm Yz.symm (by rw [s1]; arith)
  exact ⟨⟨lU, Uz, by arith⟩, ⟨s2, s1⟩, by arith⟩

theorem Viol.up (vU : P.Viol o z U) (lt : P.Lt o z U Y) (ne : U ≠ Y) :
    P.Viol o Y U ∧ P.d U o Y = P.d U o z := by
  obtain ⟨lU, Uz, hU⟩ := vU
  exact ⟨⟨lU, ne, by arith⟩, by arith⟩

end Proj
end Sharp
