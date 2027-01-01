import Mathlib.Tactic
import Mathlib.Data.List.Basic

/-! Finite pieces of two-sided sequences, as lists. -/
namespace EB
variable {E : Type}

/-- The piece of `f` that starts at `c` and has `m` terms. -/
def seg (f : ℤ → E) (c : ℤ) (m : ℕ) : List E := (List.range m).map (fun k : ℕ => f (c + (k : ℤ)))

@[simp] theorem length_seg (f : ℤ → E) (c : ℤ) (m : ℕ) : (seg f c m).length = m := by simp [seg]

theorem seg_get (f : ℤ → E) (c : ℤ) (m k : ℕ) (h : k < m) : (seg f c m)[k]? = some (f (c + k)) := by
  simp [seg, h]

theorem seg_get_none (f : ℤ → E) (c : ℤ) (m k : ℕ) (h : m ≤ k) : (seg f c m)[k]? = none := by
  simp [seg, h]

theorem seg_add (f : ℤ → E) (c : ℤ) (m k : ℕ) : seg f c (m + k) = seg f c m ++ seg f (c + m) k := by
  apply List.ext_getElem?
  intro i
  by_cases h1 : i < m
  · rw [seg_get _ _ _ _ (by omega), List.getElem?_append_left (by simpa using h1), seg_get _ _ _ _ h1]
  · rw [List.getElem?_append_right (by simpa using h1)]
    by_cases h2 : i < m + k
    · rw [seg_get _ _ _ _ h2, length_seg, seg_get _ _ _ _ (by omega)]
      congr 2; push_cast [Nat.sub_eq, Int.natCast_sub (not_lt.mp h1)]; omega
    · rw [seg_get_none _ _ _ _ (by omega), length_seg, seg_get_none _ _ _ _ (by omega)]

/-- `l` reads `f` from index `c` at the places `i, ..., i+m-1`. -/
def At (l : List E) (i : ℕ) (f : ℤ → E) (c : ℤ) (m : ℕ) : Prop :=
  ∀ k : ℕ, k < m → l[i + k]? = some (f (c + k))

theorem At.mono {l : List E} {i : ℕ} {f : ℤ → E} {c : ℤ} {m : ℕ} (h : At l i f c m) (j k : ℕ) (hk : j + k ≤ m) :
    At l (i + j) f (c + j) k := by
  intro a ha
  have := h (j + a) (by omega)
  rw [show i + j + a = i + (j + a) by omega, this]; congr 2; push_cast; ring

theorem At.len {l : List E} {i : ℕ} {f : ℤ → E} {c : ℤ} {m : ℕ} (h : At l i f c m) (hm : 0 < m) :
    i + m ≤ l.length := by
  have := h (m - 1) (by omega)
  have h2 := (List.getElem?_eq_some_iff.mp this).1
  omega

theorem At.split {l : List E} {i : ℕ} {f : ℤ → E} {c : ℤ} {m : ℕ} (h : At l i f c m) (hi : i ≤ l.length) :
    l = l.take i ++ seg f c m ++ l.drop (i + m) := by
  apply List.ext_getElem?
  intro j
  by_cases h1 : j < i
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1]
  · have hl : (l.take i).length = i := by simp [hi]
    rw [List.append_assoc, List.getElem?_append_right (by omega), hl]
    by_cases h2 : j < i + m
    · rw [List.getElem?_append_left (by simp; omega), seg_get _ _ _ _ (by omega), ← h (j - i) (by omega)]
      congr 1; omega
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop, length_seg]
      congr 1; omega

theorem at_of_split {l U V : List E} {f : ℤ → E} {c : ℤ} {m : ℕ} (h : l = U ++ seg f c m ++ V) :
    At l U.length f c m := by
  intro k hk
  rw [h, List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_left (by simp; omega)]
  rw [show U.length + k - U.length = k by omega, seg_get _ _ _ _ hk]

theorem infix_at {l : List E} {f : ℤ → E} {c : ℤ} {m : ℕ} (h : seg f c m <:+: l) : ∃ i, At l i f c m := by
  obtain ⟨U, V, h⟩ := h
  exact ⟨U.length, at_of_split h.symm⟩

end EB
