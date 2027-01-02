set_option autoImplicit false

/-!
# A tree of paths

`Tree N Z` keeps what is used about the paths from one end of a fixed line `X`. `Z` are the
destinations, `N` the directed current lines other than `X`. Positions along a path are integers.

* `agree z w c`: the paths to `z` and `w` agree up to the cut `c`.
* `e n`: the end of `n` in its direction. The run on `n` is the part of the path to `e n` from
  `σ n` on. Its laps have length `p n` and start at `a n`.
* `b n`: the birth of `n`, where the paths to its two ends separate.
* `D z`: where the path to `z` leaves `X`.
-/

namespace Clock

structure Tree (N Z : Type) where
  d : Int
  d_pos : 0 < d
  d_two : 2 ≤ d
  d_three : 3 ≤ d
  agree : Z → Z → Int → Prop
  refl : ∀ z c, agree z z c
  symm : ∀ z w c, agree z w c → agree w z c
  trans : ∀ z w u c, agree z w c → agree w u c → agree z u c
  mono : ∀ z w c c', agree z w c → c' ≤ c → agree z w c'
  e : N → Z
  rev : N → N
  p : N → Int
  a : N → Int
  σ : N → Int
  b : N → Int
  p_pos : ∀ n, 0 < p n
  start : ∀ n, σ n ≤ a n
  birth : ∀ n c, agree (e n) (e (rev n)) c ↔ c ≤ b n
  p_rev : ∀ n, p (rev n) = p n
  b_rev : ∀ n, b (rev n) = b n
  rev_rev : ∀ n, rev (rev n) = n
  /-- the first `d` laps of a run are not finished at the birth -/
  early : ∀ n, b n < a n + d * p n
  /-- An unbordered lap cannot sit on a different line of no greater period. -/
  one : ∀ l n c i, l ≠ n → p n ≤ p l → agree (e l) (e n) c → 0 ≤ i →
    σ n ≤ a l + i * p l → ¬ a l + (i + 1) * p l ≤ c
  /-- two different lines share no `d` laps -/
  only : ∀ m n c i, m ≠ n → agree (e m) (e n) c → 0 ≤ i → σ n ≤ a m + i * p m →
    ¬ a m + (i + d) * p m ≤ c
  /-- between the birth and the start of the run there are no `d` laps -/
  gap : ∀ m n c i, agree (e m) (e n) c → 0 ≤ i → b n ≤ a m + i * p m →
    a m + (i + d) * p m ≤ c → ¬ a m + (i + d) * p m ≤ σ n
  /-- For interior marks one of the two spare laps can be used,
      according to the preferred direction of the period. -/
  inner : ∀ m n c i, agree (e m) (e n) c → 1 ≤ i → b n ≤ a m + i * p m →
    a m + (i + d) * p m ≤ c → ¬ a m + (i + d - 1) * p m ≤ σ n
  D : Z → Int
  dep : ∀ z w c, agree z w c → D z < c → D w = D z
  /-- the first `d` laps of a run are not all on `X` -/
  off : ∀ n, D (e n) < a n + d * p n

namespace Tree

variable {N Z : Type} (T : Tree N Z)

/-- The cut where the run on `n` completes `k` laps. -/
def cut (n : N) (k : Int) : Int := T.a n + k * T.p n

theorem cut_mono (n : N) {k l : Int} (h : k ≤ l) : T.cut n k ≤ T.cut n l := by
  have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (T.p_pos n))
  unfold cut
  omega

/-- At most one run with `d` laps is in progress at a cut. -/
theorem same {m n : N} {c : Int} (h : T.agree (T.e m) (T.e n) c) (hm : T.cut m T.d ≤ c)
    (hn : T.cut n T.d ≤ c) : m = n := by
  by_cases hne : m = n
  · exact hne
  · exfalso
    unfold cut at hm hn
    rcases Int.le_total (T.σ n) (T.σ m) with hs | hs
    · refine T.only m n c 0 hne h (Int.le_refl _) ?_ (by rw [Int.zero_add]; exact hm)
      have := T.start m
      omega
    · refine T.only n m c 0 (Ne.symm hne) (T.symm _ _ _ h) (Int.le_refl _) ?_
        (by rw [Int.zero_add]; exact hn)
      have := T.start n
      omega

end Tree

namespace Rule

variable {N Z : Type} {T : Tree N Z}

theorem agree_birth (n : N) : T.agree (T.e n) (T.e (T.rev n)) (T.b n) :=
  (T.birth n _).mpr (Int.le_refl _)

end Rule

end Clock
