import InfiniteBurnside.Check

/-!
# The statements of `Challenge.lean`, with proofs

Same names and same statements as in `Challenge.lean`. The proofs refer to `InfiniteBurnside/Check.lean`.
-/

/-- **Odd exponents.** `B(m, n)` is infinite for all `m ≥ 2` and all odd `n ≥ 93`. -/
theorem freeBurnside_infinite_of_odd (m n : ℕ) (hm : 2 ≤ m) (hn : 93 ≤ n) (odd : Odd n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  InfiniteBurnside.odd_from_93 m n hm hn odd

/-- **Even exponents.** `B(m, n)` is infinite for all `m ≥ 2` and all even `n ≥ 366`. -/
theorem freeBurnside_infinite_of_even (m n : ℕ) (hm : 2 ≤ m) (hn : 366 ≤ n) (even : Even n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  InfiniteBurnside.even_from_366 m n hm hn even

/-- **Multiples of 8** from 240 on. -/
theorem freeBurnside_infinite_of_eight_dvd (m n : ℕ) (hm : 2 ≤ m) (hn : 240 ≤ n) (h : 8 ∣ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) :=
  InfiniteBurnside.eight_from_240 m n hm hn h

/-- The theorem of Novikov and Adian with Adian's bound, in the form of
<https://lean-lang.org/eval/problems/novikov_adian_burnside_odd/> (statement from there, Apache 2.0). -/
theorem novikov_adian_burnside_odd {m n : ℕ} (hm : 2 ≤ m) (hodd : Odd n) (hn : 665 ≤ n) :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧
      (∃ g : Fin m → G, Subgroup.closure (Set.range g) = ⊤) ∧
      ∀ x : G, x ^ n = 1 :=
  InfiniteBurnside.novikov_adian_burnside_odd hm hodd hn

/-- Ivanov's theorem for even exponents, in the form of
<https://lean-lang.org/eval/problems/ivanov_burnside_even/> (statement from there, Apache 2.0). -/
theorem ivanov_burnside_even {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ^ 48 ≤ n) (hdvd : 2 ^ 9 ∣ n) :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧
      (∃ g : Fin m → G, Subgroup.closure (Set.range g) = ⊤) ∧
      ∀ x : G, x ^ n = 1 :=
  InfiniteBurnside.ivanov_burnside_even hm hn hdvd
