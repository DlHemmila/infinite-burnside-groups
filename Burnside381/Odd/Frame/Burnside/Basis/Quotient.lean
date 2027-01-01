import Burnside381.Odd.Frame.Burnside.Basis.SignedWords

set_option autoImplicit false

/- The two-generator Burnside quotient as a setoid on signed words.
   This file uses Lean's standard library alone. -/
namespace Odd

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

theorem equality {a b : Word} (e : classOf n a = classOf n b) : BurnRel n a b :=
  Quotient.exact (s := burnSetoid n) e

end Burnside
end Odd

/- A separate check of the target, independent of the geometric induction.
   The two positive letters generate, and their images may be chosen freely
   in any group satisfying the nth-power law. -/
