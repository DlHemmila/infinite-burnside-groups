import InfiniteBurnside.Odd.Frame.TwoLaws.Turns

set_option autoImplicit false

/-!
# New violations

`Mid` is a new violation whose angle exceeds `H + lam`.  Its angle is smaller than the
one that was turned, the angle left at the pivot is at most `2 lam`, and there are at
most two of them.  If there are two, both angles are below `H + 2 lam`.
-/
namespace Sharp
namespace Proj
variable {α : Type} {P : Proj α} {o z X U V Y : α}

/-- A new violation at the pivot `X` that is not light. -/
structure Mid (P : Proj α) (o z X U : α) : Prop where
  line : P.line U
  ne : U ≠ X
  nz : U ≠ z
  left : P.d U o X < P.H
  right : P.d U X z < P.H
  big : P.H + P.lam < P.d U o z

theorem Mid.viol (m : P.Mid o z X U) : P.Viol o z U :=
  ⟨m.line, m.nz, by have := m.big; have := P.lam_pos; omega⟩

/-- The angle left at the pivot is at most `2 lam`, and the new angle is smaller than
the least angle that can have been turned. -/
theorem Mid.bound (no : ¬ P.line o) (lX : P.line X) (zX : z ≠ X) (m : P.Mid o z X U) :
    P.d X o z ≤ 2 * P.lam ∧ P.d U o z < 2 * P.H - P.d X o z := by
  obtain ⟨lU, UX, Uz, l, r, b⟩ := m
  have size := P.sizes
  have oX := P.line_ne no lX
  have oU := P.line_ne no lU
  have s1 := P.S X U o lX lU UX.symm oX oU
  have s2 := P.S X U z lX lU UX.symm zX Uz.symm
  have w1 := P.W X U o lX lU UX.symm oX oU
  have w2 := P.W X U z lX lU UX.symm zX Uz.symm
  have w3 := P.W U X o lU lX UX oU oX
  have w4 := P.W U X z lU lX UX Uz.symm zX
  simp only [Proj.d, Tight.dst] at *
  by_cases a1 : P.a < (((P.p U X - P.p U o).natAbs : Nat) : Int) <;>
  by_cases a2 : P.a < (((P.p U X - P.p U z).natAbs : Nat) : Int) <;>
  simp only [a1, a2, true_implies, false_implies] at s1 s2 <;> omega

/-- Of two new violations the angles are below `H + 2 lam`, and the pivot is within
`2 lam` on the side between them. -/
theorem Mid.pair (_ : P.line X) (m : P.Mid o z X U) (k : P.Mid o z X V) (ne : U ≠ V)
    (lt : P.Lt o z U V) :
    P.d U X z ≤ 2 * P.lam ∧ P.d V o X ≤ 2 * P.lam ∧
    P.d U o z < P.H + 2 * P.lam ∧ P.d V o z < P.H + 2 * P.lam := by
  obtain ⟨lU, UX, Uz, l, r, b⟩ := m
  obtain ⟨lV, VX, Vz, l', r', b'⟩ := k
  have size := P.sizes
  have w1 := P.W V U X lV lU ne.symm VX.symm UX.symm
  have w2 := P.W U V X lU lV ne UX.symm VX.symm
  obtain ⟨e1, e2⟩ := lt
  simp only [Proj.d, Tight.dst] at *
  omega

/-- There are no three. -/
theorem Mid.no_three (no : ¬ P.line o) (lX : P.line X) (m : P.Mid o z X U)
    (k : P.Mid o z X V) (h : P.Mid o z X Y) (UV : U ≠ V) (UY : U ≠ Y) (VY : V ≠ Y) :
    False := by
  have size := P.sizes
  have b1 := m.big
  have b2 := k.big
  have b3 := h.big
  have t1 : P.d U o z ≤ P.d U o X + P.d U X z := by arith
  have t2 : P.d V o z ≤ P.d V o X + P.d V X z := by arith
  have t3 : P.d Y o z ≤ P.d Y o X + P.d Y X z := by arith
  have c1 := (m.viol.cmp no k.viol UV).imp (m.pair lX k UV) (k.pair lX m UV.symm)
  have c2 := (m.viol.cmp no h.viol UY).imp (m.pair lX h UY) (h.pair lX m UY.symm)
  have c3 := (k.viol.cmp no h.viol VY).imp (k.pair lX h VY) (h.pair lX k VY.symm)
  omega

end Proj
end Sharp
