import InfiniteBurnside.Odd.Frame.Burnside.Basis.ThueMorse
import InfiniteBurnside.Odd.Frame.Burnside.Basis.Words
import Std

set_option autoImplicit false

/- Explicitly separated candidates for the two-generator free Burnside group.
   The second Boolean is the sign. True is positive. -/
namespace Odd

abbrev Letter := Bool × Bool
abbrev Word := List Letter

/-- A signed-word power uses the same concatenation as every lap. -/
abbrev copies (u : Word) (k : Nat) : Word := Paths.wpow u k

def Contains (w t : Word) : Prop := ∃ a b : Word, w = a ++ t ++ b

open Words (tm)

/-- The first `n` bits of Thue–Morse, written with positive signs. -/
def binary (n : Nat) : Word :=
  List.ofFn (fun i : Fin n => (tm i.val, true))

@[simp] theorem binary_len (n : Nat) : (binary n).length = n := by
  simp [binary]

theorem binary_at (n i : Nat) (hi : i < (binary n).length) :
    (binary n)[i] = (tm i, true) := by
  unfold binary
  rw [List.getElem_ofFn]

theorem wordAt {n : Nat} {a b c : Word} (eq : binary n = a ++ b ++ c)
    (j : Nat) (hj : j < b.length) : (tm (a.length + j), true) = b[j] := by
  have cap : a.length + j < (binary n).length := by rw [eq]; simp; omega
  have idx : a.length + j < (a ++ b).length := by simp; omega
  have read := (binary_at n (a.length + j) cap).symm
  simp only [eq] at read
  rw [List.getElem_append_left idx, List.getElem_append_right (by omega)] at read
  simpa using read

theorem binary_cube_free (n : Nat) (t : Word) (pos : t ≠ [])
    (contains : Contains (binary n) (copies t 3)) : False := by
  obtain ⟨a, b, eq⟩ := contains
  have hp : 0 < t.length := by cases t <;> simp_all
  apply Words.tm_no_cube hp a.length
  intro j hj
  have j2 : j < (t ++ t).length := by rw [List.length_append]; omega
  have e₁ : binary n = a ++ (t ++ t) ++ (t ++ b) := by
    simpa only [copies, Paths.wpow, List.append_nil, List.append_assoc] using eq
  have e₂ : binary n = (a ++ t) ++ (t ++ t) ++ b := by
    simpa only [copies, Paths.wpow, List.append_nil, List.append_assoc] using eq
  have same := congrArg Prod.fst ((wordAt e₁ j j2).trans (wordAt e₂ j j2).symm)
  simp only [List.length_append] at same
  rw [show a.length + j + t.length = a.length + t.length + j by omega]
  exact same

end Odd
