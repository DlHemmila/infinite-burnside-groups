import Burnside381.Even.SignedWords

set_option autoImplicit false

/- The two-generator Burnside quotient as a setoid on signed words.
   This file uses Lean's standard library alone. -/
namespace EOdd

def opp (a : Letter) : Letter := (a.1, !a.2)

structure Congruence (R : Word → Word → Prop) : Prop where
  eqv : Equivalence R
  mul : ∀ {a b c d}, R a b → R c d → R (a ++ c) (b ++ d)
  cancel : ∀ a, R [a, opp a] []

/-- Least multiplicative equivalence containing free cancellation
    and every n-th power relation, including powers of signed words. -/
def BurnRel (n : Nat) (a b : Word) : Prop :=
  ∀ R, Congruence R → (∀ w, R (copies w n) []) → R a b

theorem burnCongruence (n : Nat) : Congruence (BurnRel n) where
  eqv := {
    refl := fun a _ c _ => c.eqv.refl a
    symm := fun h R c e => c.eqv.symm (h R c e)
    trans := fun h k R c e => c.eqv.trans (h R c e) (k R c e)
  }
  mul := fun h k R c e => c.mul (h R c e) (k R c e)
  cancel := fun a _ c _ => c.cancel a

def burnSetoid (n : Nat) : Setoid Word := ⟨BurnRel n, (burnCongruence n).eqv⟩
def Burnside (n : Nat) := Quotient (burnSetoid n)
def classOf (n : Nat) (u : Word) : Burnside n := Quotient.mk (burnSetoid n) u

namespace Burnside
variable {n : Nat}
instance : One (Burnside n) := ⟨classOf n []⟩
instance : Mul (Burnside n) where
  mul a b := Quotient.liftOn₂ (s₁ := burnSetoid n) (s₂ := burnSetoid n) a b
    (fun u v => classOf n (u ++ v))
    (fun _ _ _ _ h k => Quotient.sound (s := burnSetoid n) ((burnCongruence n).mul h k))

theorem assoc (a b c : Burnside n) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ (s₁ := burnSetoid n) (s₂ := burnSetoid n)
    (s₃ := burnSetoid n) a b c ?_
  intro u v w
  change classOf n ((u ++ v) ++ w) = classOf n (u ++ (v ++ w))
  rw [List.append_assoc]

theorem one_mul (a : Burnside n) : 1 * a = a := by
  refine Quotient.inductionOn (s := burnSetoid n) a ?_
  intro u
  rfl

theorem mul_one (a : Burnside n) : a * 1 = a := by
  refine Quotient.inductionOn (s := burnSetoid n) a ?_
  intro u
  change classOf n (u ++ []) = classOf n u
  rw [List.append_nil]

private def reverseSigns (w : Word) : Word := w.reverse.map opp

private theorem cancelWord (w : Word) :
    classOf n (reverseSigns w) * classOf n w = 1 ∧
    classOf n w * classOf n (reverseSigns w) = 1 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih =>
    have flip : reverseSigns (a :: w) = reverseSigns w ++ [opp a] := by
      simp [reverseSigns]
    have right : classOf n [a] * classOf n [opp a] = 1 :=
      Quotient.sound (s := burnSetoid n) ((burnCongruence n).cancel a)
    have left : classOf n [opp a] * classOf n [a] = 1 := by
      have h := (burnCongruence n).cancel (opp a)
      rw [show opp (opp a) = a by simp [opp]] at h
      exact Quotient.sound (s := burnSetoid n) h
    rw [flip]
    let x := classOf n [a]
    let y := classOf n [opp a]
    let u := classOf n w
    let v := classOf n (reverseSigns w)
    change (v * y) * (x * u) = 1 ∧ (x * u) * (v * y) = 1
    change y * x = 1 at left
    change x * y = 1 at right
    change v * u = 1 ∧ u * v = 1 at ih
    constructor
    · rw [assoc, ← assoc y, left, one_mul, ih.1]
    · rw [assoc, ← assoc u, ih.2, one_mul, right]

/-- The quotient is a group even at exponent zero. Inverses are
well defined by uniqueness of a two-sided inverse. -/
instance : EPaths.Grp (Burnside n) where
  mul := (· * ·)
  one := 1
  inv := Quotient.lift (s := burnSetoid n) (fun w => classOf n (reverseSigns w)) (by
    intro u v eq
    have e : classOf n u = classOf n v := Quotient.sound (s := burnSetoid n) eq
    calc
      _ = classOf n (reverseSigns u) * (classOf n v * classOf n (reverseSigns v)) := by
        rw [(cancelWord v).2, mul_one]
      _ = _ := by rw [← assoc, ← e, (cancelWord u).1, one_mul])
  mul_assoc' := assoc
  one_mul' := one_mul
  inv_mul' := fun a => Quotient.inductionOn (s := burnSetoid n) a fun w => (cancelWord w).1

abbrev power (a : Burnside n) := EPaths.gpow a

theorem power_word (a : Word) (k : Nat) :
    power (classOf n a) k = classOf n (copies a k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change classOf n a * power (classOf n a) k = _
    rw [ih]
    rfl

theorem exponent (a : Burnside n) : power a n = 1 := by
  refine Quotient.inductionOn (s := burnSetoid n) a ?_
  intro u
  change power (classOf n u) n = _
  rw [power_word]
  exact Quotient.sound (s := burnSetoid n)
    (show BurnRel n (copies u n) [] from fun _ _ e => e u)

theorem equality {a b : Word} (e : classOf n a = classOf n b) : BurnRel n a b :=
  Quotient.exact (s := burnSetoid n) e

end Burnside
end EOdd

/- A separate check of the target, independent of the geometric induction.
   The two positive letters generate, and their images may be chosen freely
   in any group satisfying the nth-power law. -/
namespace EOdd
open EPaths

def generator (n : Nat) (i : Bool) := classOf n [(i, true)]

variable {G : Type} [Grp G] {n : Nat}

def signs (f : Bool → G) : Gens G Letter where
  gen := fun a => if a.2 then f a.1 else (f a.1)⁻¹
  bar := opp
  bar_bar := by intro a; simp [opp]
  gen_bar := by rintro ⟨i, b⟩; cases b <;> simp [opp, EPaths.inv_inv]

end EOdd
