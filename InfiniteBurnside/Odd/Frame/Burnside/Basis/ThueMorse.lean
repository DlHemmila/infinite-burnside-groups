set_option autoImplicit false

/-!
# The bits of the clock

`tm k` is the parity of the binary digit sum of `k`.  The sequence has no
factor of period `m` and length `2 m + 1`.
-/

namespace Words

/-- The number of ones in the binary form of `n`. -/
def ones : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + ones ((n + 1) / 2)
decreasing_by omega

theorem ones_double (k : Nat) : ones (2 * k) = ones k := by
  cases k with
  | zero => rfl
  | succ k =>
    have half : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have bit : (2 * k + 1 + 1) % 2 = 0 := by omega
    show ones (2 * k + 1 + 1) = ones (k + 1)
    rw [ones, half, bit, Nat.zero_add]

theorem ones_double_add_one (k : Nat) : ones (2 * k + 1) = ones k + 1 := by
  have half : (2 * k + 1) / 2 = k := by omega
  have bit : (2 * k + 1) % 2 = 1 := by omega
  rw [ones, half, bit, Nat.add_comm]

/-- The Thue–Morse sequence: is the number of ones odd? -/
def tm (n : Nat) : Bool := decide (ones n % 2 = 1)

theorem tm_zero : tm 0 = false := by simp [tm, ones]

theorem tm_even (k : Nat) : tm (2 * k) = tm k := by rw [tm, tm, ones_double]

theorem tm_odd (k : Nat) : tm (2 * k + 1) = !tm k := by
  rw [tm, tm, ones_double_add_one]
  rcases Nat.mod_two_eq_zero_or_one (ones k) with h | h
  · rw [h, show (ones k + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (ones k + 1) % 2 = 0 by omega]; rfl

/-- A bit differs from the next one at every even place. -/
theorem tm_next {j : Nat} (h : j % 2 = 0) : tm j ≠ tm (j + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
  rw [tm_even, tm_odd]
  cases tm k <;> decide

/-- Without two equal neighbours the bits alternate. -/
theorem alternate {s : Nat → Bool} {k : Nat} :
    ∀ m, (∀ i, i < m → s (k + i) ≠ s (k + i + 1)) →
      s (k + m) = xor (m % 2 == 1) (s k) := by
  intro m
  induction m with
  | zero => intro _; rw [Nat.add_zero]; cases s k <;> rfl
  | succ m ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    have e : k + (m + 1) = k + m + 1 := by omega
    rw [e]
    rcases (by omega : m % 2 = 0 ∧ (m + 1) % 2 = 1 ∨ m % 2 = 1 ∧ (m + 1) % 2 = 0) with
      ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at h1 <;> rw [b] <;>
      cases h3 : s (k + m) <;> cases h4 : s (k + m + 1) <;> cases h5 : s k <;> simp_all

/-- No factor of period `m` and length `2 m + 1`. -/
theorem tm_no_overlap : ∀ m, 0 < m → ∀ k, ¬ ∀ i, i ≤ m → tm (k + i) = tm (k + i + m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm k h
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with he | ho
    · -- an even period is halved on the places of one parity
      obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
      apply ih r (by omega) (by omega) (k / 2)
      intro i hi
      have h1 := h (2 * i) (by omega)
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
      · have e1 : k + 2 * i = 2 * (k / 2 + i) := by omega
        have e2 : k + 2 * i + 2 * r = 2 * (k / 2 + i + r) := by omega
        rw [e2, e1, tm_even, tm_even] at h1
        exact h1
      · have e1 : k + 2 * i = 2 * (k / 2 + i) + 1 := by omega
        have e2 : k + 2 * i + 2 * r = 2 * (k / 2 + i + r) + 1 := by omega
        rw [e2, e1, tm_odd, tm_odd] at h1
        cases h2 : tm (k / 2 + i) <;> cases h3 : tm (k / 2 + i + r) <;> simp_all
    · -- an odd period puts two equal neighbours at places of both parities
      by_cases hc : ∃ i, i < m ∧ tm (k + i) = tm (k + i + 1)
      · obtain ⟨i, hi, e⟩ := hc
        have h1 := h i (by omega)
        have h2 := h (i + 1) (by omega)
        have e1 : k + (i + 1) = k + i + 1 := by omega
        have e2 : k + i + 1 + m = k + i + m + 1 := by omega
        rw [e1, e2] at h2
        rcases (by omega : (k + i) % 2 = 0 ∨ (k + i + m) % 2 = 0) with hp | hp
        · exact tm_next hp e
        · exact tm_next hp (h1.symm.trans (e.trans h2))
      · have h1 := alternate (s := tm) (k := k) m (fun i hi e => hc ⟨i, hi, e⟩)
        have h2 := h 0 (by omega)
        rw [Nat.add_zero] at h2
        rw [ho, ← h2] at h1
        cases h3 : tm k <;> simp_all

/-- In particular the bits of three consecutive lists of length `m` are never the same. -/
theorem tm_no_cube {m : Nat} (hm : 0 < m) (k : Nat) :
    ¬ ∀ i, i < 2 * m → tm (k + i) = tm (k + i + m) :=
  fun h => tm_no_overlap m hm k (fun i hi => h i (by omega))

end Words
