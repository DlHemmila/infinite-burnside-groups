set_option autoImplicit false

/-!
# Groups, words and their values

A group with a set of signed letters.  A word is a list of letters.  Its value
is the product of its letters, and its inverse word is the reversed word with
each letter replaced by the opposite letter.  Nothing here uses a library.
-/

namespace Paths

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

/-- `a = b * c` read as `b⁻¹ * a = c`. -/
theorem inv_mul_eq {a b c : G} (h : a = b * c) : b⁻¹ * a = c := by
  rw [h, inv_mul_left]

/-- Normalizes a product in a group: reassociates to the right and cancels
adjacent inverse pairs. -/
macro "group" : tactic =>
  `(tactic| simp only [mul_assoc, one_mul, mul_one, inv_mul, mul_inv, inv_mul_left,
    mul_inv_left, inv_inv, mul_inv_rev, inv_one])

/-- Powers of a group element. -/
def gpow (a : G) : Nat → G
  | 0 => 1
  | n + 1 => a * gpow a n

theorem gp_add (t : G) (i j : Nat) : gpow t (i + j) = gpow t i * gpow t j := by
  induction i with
  | zero => rw [Nat.zero_add, gpow, one_mul]
  | succ i h => rw [Nat.succ_add, gpow, h, gpow, mul_assoc]

theorem gp_inv (t : G) (k : Nat) : gpow t⁻¹ k = (gpow t k)⁻¹ := by
  induction k with
  | zero => simp only [gpow, inv_one]
  | succ i h =>
    have e : gpow t (i + 1) = gpow t i * t := by rw [gp_add, gpow, gpow, mul_one]
    rw [e, gpow, h, mul_inv_rev]

theorem gp_mul (t : G) (m i : Nat) : gpow (gpow t m) i = gpow t (i * m) := by
  induction i with
  | zero => rw [Nat.zero_mul]; rfl
  | succ i ih => rw [Nat.succ_mul, Nat.add_comm (i * m) m, gp_add t, gpow, ih]

theorem gp_swap {g a t : G} (h : g * a = a * t) (n : Nat) : gpow g n * a = a * gpow t n := by
  induction n with
  | zero => rw [gpow, gpow, one_mul, mul_one]
  | succ k ih => rw [gpow, gpow, mul_assoc, ih, ← mul_assoc, h, mul_assoc]

theorem gp_unit (m : Nat) : gpow (1 : G) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [gpow, one_mul, ih]

variable {A : Type}

/-- Powers of a word. -/
def wpow (U : List A) : Nat → List A
  | 0 => []
  | k + 1 => U ++ wpow U k

theorem wpow_zero (U : List A) : wpow U 0 = [] := rfl
theorem wpow_succ (U : List A) (k : Nat) : wpow U (k + 1) = U ++ wpow U k := rfl

theorem wpow_add (U : List A) (m n : Nat) : wpow U (m + n) = wpow U m ++ wpow U n := by
  induction m with
  | zero => simp [wpow]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e, wpow_succ, wpow_succ, ih, List.append_assoc]

theorem wpow_succ' (U : List A) (k : Nat) : wpow U (k + 1) = wpow U k ++ U := by
  rw [wpow_add]
  simp [wpow]

theorem length_wpow (U : List A) (k : Nat) : (wpow U k).length = k * U.length := by
  induction k with
  | zero => simp [wpow]
  | succ k ih =>
    rw [wpow_succ, List.length_append, ih, Nat.succ_mul]
    omega

theorem wpow_ne_nil {U : List A} (h : U ≠ []) {k : Nat} (hk : 0 < k) : wpow U k ≠ [] := by
  cases k with
  | zero => omega
  | succ k =>
    rw [wpow_succ]
    intro e
    exact h (List.append_eq_nil_iff.mp e).1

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

theorem winv_append (u v : List A) : S.winv (u ++ v) = S.winv v ++ S.winv u := by
  simp [winv]

theorem winv_cons (x : A) (w : List A) : S.winv (x :: w) = S.winv w ++ [S.bar x] := by
  simp [winv]

theorem winv_singleton (x : A) : S.winv [x] = [S.bar x] := rfl

theorem length_winv (w : List A) : (S.winv w).length = w.length := by
  simp [winv]

theorem winv_winv (w : List A) : S.winv (S.winv w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [winv_cons, winv_append, ih, winv_singleton, S.bar_bar]
    rfl

theorem ev_winv (w : List A) : S.ev (S.winv w) = (S.ev w)⁻¹ := by
  induction w with
  | nil => exact inv_one.symm
  | cons x w ih =>
    rw [winv_cons, ev_append, ih, ev_singleton, ev_cons, S.gen_bar, mul_inv_rev]

theorem winv_wpow (U : List A) (k : Nat) : S.winv (wpow U k) = wpow (S.winv U) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wpow_succ, winv_append, ih, ← wpow_succ']

theorem ev_wpow (U : List A) (k : Nat) : S.ev (wpow U k) = gpow (S.ev U) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wpow_succ, ev_append, ih]; rfl

end Gens

end Paths
