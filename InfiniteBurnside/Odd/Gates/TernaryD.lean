import InfiniteBurnside.Odd.Frame.Burnside.Basis.ThueMorse
set_option autoImplicit false

namespace ThreeGates

/-- The zero in pair i of the Thue–Morse word is here. -/
def bit (i : Nat) : Int := if Words.tm i then 1 else 0

def gate (i : Nat) : Int := 25 + 6 * (bit (i+1) - bit i)

theorem first : gate 0 = 31 := by
  have z : Words.tm 0 = false := Words.tm_zero
  have o : Words.tm 1 = true := by simpa [z] using Words.tm_odd 0
  simp [gate, bit, z, o]

theorem allowed (i : Nat) : gate i = 19 ∨ gate i = 25 ∨ gate i = 31 := by
  unfold gate bit
  cases Words.tm i <;> cases Words.tm (i+1) <;> decide

private theorem eq_bits {i j : Nat} (h : bit i = bit j) : Words.tm i = Words.tm j := by
  unfold bit at h
  cases h₁ : Words.tm i <;> cases h₂ : Words.tm j <;> simp_all

/-- A square in the first differences makes the displacement constant.
A length-three arithmetic progression of bits must be constant. -/
theorem square_free (a s : Nat) (hs : 0 < s)
    (repeatGate : ∀ j, j < s → gate (a+j) = gate (a+j+s)) : False := by
  have shift : ∀ j, j ≤ s → bit (a+j+s) - bit (a+j) = bit (a+s) - bit a := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have step := repeatGate j (by omega)
      have prev := ih (by omega)
      unfold gate at step
      rw [show a+j+s+1 = a+j+1+s by omega] at step
      rw [← Nat.add_assoc a j 1]
      omega
  have e := shift s (Nat.le_refl _)
  have start : bit (a+s) = bit a := by
    unfold bit at e ⊢
    cases h₁ : Words.tm (a+s+s) <;> cases h₂ : Words.tm (a+s) <;> cases h₃ : Words.tm a <;> simp_all
  apply Words.tm_no_overlap s hs a
  intro j hj
  have h := shift j hj
  apply eq_bits
  omega

end ThreeGates
