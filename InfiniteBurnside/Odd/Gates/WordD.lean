import InfiniteBurnside.Odd.Gates.TernaryD

set_option autoImplicit false

/-! # The order of the gates: 31, 19, 25, 31, 25, 19, …

These are the numbers for seven laps. With six laps the same order reads 25, 15, 20, 25, 20, 15, …

Lemmas on words, without the
imports of the real scene. -/

namespace ThreeGates

/-- Permute the alphabet, keeping the first gate and making the second
as far away as possible. -/
def amended (j : Nat) : Int :=
  if gate j = 25 then 19 else if gate j = 19 then 25 else 31

theorem start : amended 0 = 31 := by simp [amended, first]

theorem next : amended 1 = 19 := by
  have z : Words.tm 0 = false := Words.tm_zero
  have o : Words.tm 1 = true := by simpa [z] using Words.tm_odd 0
  have e : Words.tm 2 = true := by simpa [o] using Words.tm_even 1
  simp [amended,gate,bit,o,e]

theorem amended_free (a s : Nat) (hs : 0 < s)
    (equal : ∀ j, j < s → amended (a+j) = amended (a+j+s)) : False := by
  apply square_free a s hs
  intro j hj
  have e := equal j hj
  unfold amended at e
  rcases allowed (a+j) with p|p|p <;> rcases allowed (a+j+s) with q|q|q <;> rw [p,q] at e ⊢ <;> simp at e ⊢

private theorem init3 :
    Words.tm 0 = false ∧ Words.tm 1 = true ∧ Words.tm 2 = true ∧ Words.tm 3 = false := by
  have a : Words.tm 0 = false := Words.tm_zero
  have b : Words.tm 1 = true := by simpa [a] using Words.tm_odd 0
  have c : Words.tm 2 = true := by simpa [b] using Words.tm_even 1
  have d : Words.tm 3 = false := by simpa [b] using Words.tm_odd 1
  exact ⟨a,b,c,d⟩

/-- A square cannot start at the very first bit. -/
theorem no_bit_prefix (s : Nat) (hs : 0 < s)
    (same : ∀ j, j < s → Words.tm j = Words.tm (j+s)) : False := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    obtain ⟨a,b,c,_⟩ := init3
    have h := same 0 hs
    by_cases h1 : s = 1
    · subst s; simp [a,b] at h
    by_cases h2 : s = 2
    · subst s; simp [a,c] at h
    have even : s % 2 = 0 := by
      apply Classical.byContradiction
      intro odd
      apply Words.tm_next (j:=1+s) (by omega)
      rw [show 1+s+1=2+s by omega, ←same 1 (by omega), ←same 2 (by omega), b,c]
    apply ih (s/2) (by omega) (by omega)
    intro i hi
    have p := same (2*i) (by omega)
    rwa [show 2*i+s = 2*(i+s/2) by omega, Words.tm_even, Words.tm_even] at p

/-- A square cannot start at bit one either, except for the initial 11. -/
theorem no_bit_second (s : Nat) (hs : 2 ≤ s)
    (same : ∀ j, 1 ≤ j → j ≤ s → Words.tm j = Words.tm (j+s)) : False := by
  obtain ⟨_,b,c,_⟩ := init3
  have even : s % 2 = 0 := by
    apply Classical.byContradiction
    intro odd
    apply Words.tm_next (j:=1+s) (by omega)
    rw [show 1+s+1=2+s by omega, ←same 1 (by decide) (by omega),
      ←same 2 (by decide) (by omega), b,c]
  apply no_bit_prefix s (by omega)
  intro j hj
  by_cases j0 : j=0
  · subst j
    have e := same 1 (by decide) (by omega)
    have l := Words.tm_next (j:=0) (by decide)
    have r := Words.tm_next even
    rw [Nat.zero_add]
    rw [Nat.add_comm 1 s] at e
    change Words.tm 0 ≠ Words.tm 1 at l
    rw [← e] at r
    cases p : Words.tm 0 <;> cases q : Words.tm 1 <;> cases z : Words.tm s <;> simp_all
  · exact same j (by omega) (by omega)

theorem decode {x y : Nat} (h : amended x = amended y) : gate x = gate y := by
  unfold amended at h
  rcases allowed x with p|p|p <;> rcases allowed y with q|q|q <;> rw [p,q] at h ⊢ <;> simp at h ⊢

private theorem steps {b s : Nat}
    (same : ∀ j, b ≤ j → j < b+s-1 → amended j = amended (j+s)) :
    ∀ j, b ≤ j → j < b+s → bit (j+s) - bit j = bit (b+s) - bit b := by
  intro j
  induction j with
  | zero => intro h _; rw [show b = 0 by omega]
  | succ j ih =>
    intro h l
    by_cases p : j + 1 = b
    · rw [p]
    have e := decode (same j (by omega) (by omega))
    unfold gate at e
    rw [show j+s+1=j+1+s by omega] at e
    have := ih (by omega) (by omega)
    omega

private theorem zero_or_one (i : Nat) : 0 ≤ bit i ∧ bit i ≤ 1 := by
  unfold bit; cases Words.tm i <;> decide

private theorem on_bits {i j : Nat} (h : bit i = bit j) : Words.tm i = Words.tm j := by
  unfold bit at h
  cases a : Words.tm i <;> cases b : Words.tm j <;> simp_all

/-- The first big line is omitted. Compare the other s-1 pairs,
numbering the very first actual big gate as zero. -/
theorem skipped (s : Nat) (hs : 2 ≤ s)
    (same : ∀ j, j < s-1 → amended j = amended (j+s)) : False := by
  have step := steps (b:=0) (s:=s) (by intro j _ hj; exact same j (by omega))
  have p := step 1 (by omega) (by omega)
  obtain ⟨a,b,_,_⟩ := init3
  have u : bit 0 = 0 := by simp [bit,a]
  have v : bit 1 = 1 := by simp [bit,b]
  have := zero_or_one (1+s)
  have := zero_or_one (0+s)
  apply no_bit_prefix s (by omega)
  intro j hj
  have := step j (by omega) (by omega)
  apply on_bits; omega

/-- The first big line is present but its comparison is completely
unreliable. Erase it. All remaining pairs still cannot match. -/
theorem erased (s : Nat) (hs : 2 ≤ s)
    (same : ∀ j, 1 ≤ j → j < s → amended j = amended (j+s)) : False := by
  obtain ⟨_,b,_,d⟩ := init3
  have step := steps (b:=1) (s:=s) (by intro j hj hk; exact same j hj (by omega))
  have v : bit 1 = 1 := by simp [bit,b]
  by_cases h : s=2
  · subst s
    have e := decode (same 1 (by decide) (by decide))
    have c := init3.2.2.1
    have f : Words.tm 4 = true := by simpa [c] using Words.tm_even 2
    simp [gate,bit,b,c,d,f] at e
  have p := step 3 (by omega) (by omega)
  have w : bit 3 = 0 := by simp [bit,d]
  have := zero_or_one (3+s)
  have := zero_or_one (1+s)
  apply no_bit_second s hs
  intro j h1 hj
  have := step j h1 (by omega)
  apply on_bits; omega

end ThreeGates
