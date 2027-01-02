import InfiniteBurnside.Odd.Frame.Burnside.Transfer.Coverage

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The next quotient

`New R n` kills the `n`-th powers of the current laps. `newGens` are its letters, and `new_ev` gives the
values of words. Its preferred words are chosen in `Frame/LiftRowN`.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Scene

variable (R : Ranks O) (n : Int)

/-- Two elements that differ by a relation. -/
def kerSetoid : Setoid G where
  r := fun a b => ∃ g, Ker R n g ∧ b = g * a
  iseqv := by
    refine ⟨fun a => ⟨1, .one, (one_mul a).symm⟩, ?_, ?_⟩
    · rintro a b ⟨g, hg, rfl⟩
      exact ⟨g⁻¹, hg.inv, by group⟩
    · rintro a b c ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
      exact ⟨h * g, hh.mul hg, by group⟩

/-- The new group. -/
def New : Type := Quotient (kerSetoid R n)

variable {R n}

/-- The class of an old element. -/
def toNew (R : Ranks O) (n : Int) (a : G) : New R n := Quotient.mk (kerSetoid R n) a

theorem toNew_eq {a b : G} : toNew R n a = toNew R n b ↔ ∃ g, Ker R n g ∧ b = g * a :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem new_ind {p : New R n → Prop} (h : ∀ a, p (toNew R n a)) (x : New R n) : p x :=
  Quotient.ind h x

def newMul : New R n → New R n → New R n :=
  Quotient.lift₂ (s₁ := kerSetoid R n) (s₂ := kerSetoid R n) (fun a b => toNew R n (a * b)) (by
    rintro a b a' b' ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    refine toNew_eq.mpr ⟨g * (a * h * a⁻¹), hg.mul (hh.conj a), ?_⟩
    group)

def newInv : New R n → New R n :=
  Quotient.lift (s := kerSetoid R n) (fun a => toNew R n a⁻¹) (by
    rintro a b ⟨g, hg, rfl⟩
    refine toNew_eq.mpr ⟨a⁻¹ * g⁻¹ * a, ?_, ?_⟩
    · have := hg.inv.conj a⁻¹
      rw [inv_inv] at this
      exact this
    · group)

instance : Grp (New R n) where
  mul := newMul
  one := toNew R n 1
  inv := newInv
  mul_assoc' := by
    intro x y z
    induction x using new_ind with | _ a =>
    induction y using new_ind with | _ b =>
    induction z using new_ind with | _ c =>
    exact congrArg (toNew R n) (mul_assoc a b c)
  one_mul' := by
    intro x
    induction x using new_ind with | _ a =>
    exact congrArg (toNew R n) (one_mul a)
  inv_mul' := by
    intro x
    induction x using new_ind with | _ a =>
    exact congrArg (toNew R n) (inv_mul a)

theorem toNew_mul (a b : G) : toNew R n (a * b) = toNew R n a * toNew R n b := rfl
theorem toNew_inv (a : G) : toNew R n a⁻¹ = (toNew R n a)⁻¹ := rfl
theorem toNew_one : toNew R n (1 : G) = 1 := rfl

/-- The same letters in the new group. -/
def newGens (R : Ranks O) (n : Int) : Gens (New R n) A where
  gen := fun x => toNew R n (S.gen x)
  bar := S.bar
  bar_bar := S.bar_bar
  gen_bar := fun x => by rw [S.gen_bar, toNew_inv]

theorem new_ev (w : List A) : (newGens R n).ev w = toNew R n (S.ev w) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [Gens.ev_cons, Gens.ev_cons, ih, toNew_mul]
    rfl

theorem new_winv (w : List A) : (newGens R n).winv w = S.winv w := rfl

variable {r₀ : Raw R} {markSize : 6 ≤ O.d} [Paths.Scene.Ungapped O] {hodd : n % 2 = 1}

end Scene

end Paths
