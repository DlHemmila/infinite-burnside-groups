import InfiniteBurnside.Even.Burn
import Mathlib.Tactic
/-! Four entries of a sequence of consecutive conjugates suffice
once the dihedral recurrence has been established at one position. -/
namespace EB.Window
variable {G : Type} [Group G] {n : ℕ}

def entry (t w : G) (i : ℤ) := (t^i)⁻¹ * w * t^i
def Third (t w : G) : Prop := entry t w 3 = entry t w 1 * w⁻¹ * entry t w 2

theorem nat_entry (t w : G) (i : ℕ) : entry t w i = (t^i)⁻¹ * w * t^i := by
  rw [entry,zpow_natCast]

theorem Third.all {t w : G} (h : Third t w) (i : ℤ) :
    entry t w (i+3) = entry t w (i+1) * (entry t w i)⁻¹ * entry t w (i+2) := by
  have e (j : ℤ) : entry t w (i+j) = (t^i)⁻¹ * entry t w j * t^i := by
    rw [entry,entry,add_comm i j,zpow_add,mul_inv_rev];group
  rw [e 3,e 1,e 2,show entry t w 3 = _ from h]
  unfold entry
  group

theorem Third.closes {t w : G} (h : Third t w) {K : Subgroup G}
    (m : ∀ i : ℕ, i < 6 → (t^i)⁻¹*w*t^i ∈ K) (j : ℤ) : entry t w j ∈ K := by
  have m0 (i : ℕ) (b : i < 6) : entry t w i ∈ K := by rw [nat_entry]; exact m i b
  suffices all : ∀ i : ℤ, entry t w i ∈ K ∧ entry t w (i+1) ∈ K ∧ entry t w (i+2) ∈ K from (all j).1
  intro i
  induction i using Int.induction_on with
  | zero => exact ⟨m0 0 (by decide),m0 1 (by decide),m0 2 (by decide)⟩
  | succ i ih =>
    rw [show (i:ℤ)+1+1 = i+2 by omega,show (i:ℤ)+1+2 = i+3 by omega,h.all]
    exact ⟨ih.2.1,ih.2.2,K.mul_mem (K.mul_mem ih.2.1 (K.inv_mem ih.1)) ih.2.2⟩
  | pred i ih =>
    have e := h.all (-(i:ℤ)-1)
    rw [show -(i:ℤ)-1+3 = -↑i+2 by omega,show -(i:ℤ)-1+1 = -↑i by omega,
      show -(i:ℤ)-1+2 = -↑i+1 by omega] at e
    rw [show -(i:ℤ)-1+1 = -↑i by omega,show -(i:ℤ)-1+2 = -↑i+1 by omega]
    have r : entry t w (-↑i-1) =
        entry t w (-↑i+1) * (entry t w (-↑i+2))⁻¹ * entry t w (-↑i) := by rw [e];group
    rw [r]
    exact ⟨K.mul_mem (K.mul_mem ih.2.1 (K.inv_mem ih.2.2)) ih.1,ih.1,ih.2.1⟩

end EB.Window
