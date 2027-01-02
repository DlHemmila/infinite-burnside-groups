set_option autoImplicit false

/-!
# Groups, words and their values

A group with a set of signed letters.  A word is a list of letters.  Its value
is the product of its letters, and its inverse word is the reversed word with
each letter replaced by the opposite letter.  Nothing here uses a library.
-/

namespace EPaths

/-- A group, given by its left laws. -/
class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc' : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul' : ∀ a : G, mul one a = a
  inv_mul' : ∀ a : G, mul (inv a) a = one

variable {G : Type} [Grp G]

instance : Mul G := ⟨Grp.mul⟩
instance : Inv G := ⟨Grp.inv⟩
instance : OfNat G 1 := ⟨Grp.one⟩

theorem mul_assoc (a b c : G) : a * b * c = a * (b * c) := Grp.mul_assoc' a b c
theorem one_mul (a : G) : 1 * a = a := Grp.one_mul' a
theorem inv_mul (a : G) : a⁻¹ * a = 1 := Grp.inv_mul' a

theorem inv_mul_left (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul, one_mul]

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  have e := congrArg (fun x => a⁻¹ * x) h
  simp only [inv_mul_left] at e
  exact e

theorem mul_one (a : G) : a * 1 = a := by
  apply mul_left_cancel (a := a⁻¹)
  rw [inv_mul_left, inv_mul]

theorem mul_inv (a : G) : a * a⁻¹ = 1 := by
  apply mul_left_cancel (a := a⁻¹)
  rw [inv_mul_left, mul_one]

theorem mul_inv_left (a b : G) : a * (a⁻¹ * b) = b := by
  rw [← mul_assoc, mul_inv, one_mul]

theorem mul_right_cancel {a b c : G} (h : a * b = c * b) : a = c := by
  have e := congrArg (fun x => x * b⁻¹) h
  simp only [mul_assoc, mul_inv, mul_one] at e
  exact e

theorem inv_eq_of_mul {a b : G} (h : a * b = 1) : a⁻¹ = b := by
  apply mul_left_cancel (a := a)
  rw [mul_inv, h]

theorem inv_inv (a : G) : a⁻¹⁻¹ = a := inv_eq_of_mul (inv_mul a)

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  apply inv_eq_of_mul
  rw [mul_assoc, mul_inv_left, mul_inv]

theorem inv_one : (1 : G)⁻¹ = 1 := inv_eq_of_mul (one_mul 1)

/-- Normalizes a product in a group: reassociates to the right and cancels
adjacent inverse pairs. -/
macro "group" : tactic =>
  `(tactic| simp only [mul_assoc, one_mul, mul_one, inv_mul, mul_inv, inv_mul_left,
    mul_inv_left, inv_inv, mul_inv_rev, inv_one])

/-- Powers of a group element. -/
def gpow (a : G) : Nat → G
  | 0 => 1
  | n + 1 => a * gpow a n

theorem gp_swap {g a t : G} (h : g * a = a * t) (n : Nat) : gpow g n * a = a * gpow t n := by
  induction n with
  | zero => rw [gpow, gpow, one_mul, mul_one]
  | succ k ih => rw [gpow, gpow, mul_assoc, ih, ← mul_assoc, h, mul_assoc]

variable {A : Type}

/-- Powers of a word. -/
def wpow (U : List A) : Nat → List A
  | 0 => []
  | k + 1 => U ++ wpow U k

theorem wpow_zero (U : List A) : wpow U 0 = [] := rfl
theorem wpow_succ (U : List A) (k : Nat) : wpow U (k + 1) = U ++ wpow U k := rfl

theorem length_wpow (U : List A) (k : Nat) : (wpow U k).length = k * U.length := by
  induction k with
  | zero => simp [wpow]
  | succ k ih =>
    rw [wpow_succ, List.length_append, ih, Nat.succ_mul]
    omega

/-- The letters of a group: a map to the group and the opposite of a letter. -/
structure Gens (G : Type) [Grp G] (A : Type) where
  gen : A → G
  bar : A → A
  bar_bar : ∀ a, bar (bar a) = a
  gen_bar : ∀ a, gen (bar a) = (gen a)⁻¹

namespace Gens

variable (S : Gens G A)

/-- The value of a word. -/
def ev : List A → G
  | [] => 1
  | x :: w => S.gen x * ev w

/-- The inverse word. -/
def winv (w : List A) : List A := (w.map S.bar).reverse

theorem ev_nil : S.ev [] = 1 := rfl
theorem ev_cons (x : A) (w : List A) : S.ev (x :: w) = S.gen x * S.ev w := rfl

theorem ev_append (u v : List A) : S.ev (u ++ v) = S.ev u * S.ev v := by
  induction u with
  | nil => rw [List.nil_append, ev_nil, one_mul]
  | cons x u ih => rw [List.cons_append, ev_cons, ev_cons, ih, mul_assoc]

theorem ev_singleton (x : A) : S.ev [x] = S.gen x := by
  rw [ev_cons, ev_nil, mul_one]

theorem winv_cons (x : A) (w : List A) : S.winv (x :: w) = S.winv w ++ [S.bar x] := by
  simp [winv]

theorem ev_winv (w : List A) : S.ev (S.winv w) = (S.ev w)⁻¹ := by
  induction w with
  | nil => exact inv_one.symm
  | cons x w ih =>
    rw [winv_cons, ev_append, ih, ev_singleton, ev_cons, S.gen_bar, mul_inv_rev]

theorem ev_wpow (U : List A) (k : Nat) : S.ev (wpow U k) = gpow (S.ev U) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wpow_succ, ev_append, ih]; rfl

end Gens

end EPaths
