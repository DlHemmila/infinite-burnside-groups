import InfiniteBurnside.Even.ThueMorse
import InfiniteBurnside.Even.Words
import Std

set_option autoImplicit false

/- Signed words for the two-generator free Burnside group.
   The second Boolean is the sign, true is positive. -/
namespace EOdd

abbrev Letter := Bool × Bool
abbrev Word := List Letter

/-- A signed-word power uses the same concatenation as every lap. -/
abbrev copies (u : Word) (k : Nat) : Word := EPaths.wpow u k

open EWords (tm)

/-- The first `n` bits of Thue–Morse, written with positive signs. -/
def binary (n : Nat) : Word :=
  List.ofFn (fun i : Fin n => (tm i.val, true))

@[simp] theorem binary_len (n : Nat) : (binary n).length = n := by
  simp [binary]

end EOdd
