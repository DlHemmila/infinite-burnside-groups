import InfiniteBurnside.Odd.Frame.RootCoordinate

set_option autoImplicit false
namespace NoClock
open Clock (Tree)
variable {N Z : Type} {T : Tree N Z} {w : N → Int} {φ : Int → Int} {p : Z → Int}
    {x y z : Z} {n m : N} {L H : Int}

/-- A full initial gate, before choosing any policy. -/
inductive Follows (T : Tree N Z) (w : N → Int) : Z → Z → Prop
  | refl (x) : Follows T w x x
  | step {x m y} (a : T.agree x (T.e m) (lo T w m)) (b : Follows T w (T.e m) y) :
      Follows T w x y

theorem Wait.offLo (W : Wait T w) (n : N) : T.D (T.e n) < lo T w n := by
  have d := T.d_pos
  have := W.big n
  exact Int.lt_of_lt_of_le (T.off n) (T.cut_mono n (by omega : T.d ≤ T.d+w n))

theorem Follows.dep (h : Follows T w x z) (W : Wait T w) : T.D x = T.D z := by
  induction h with
  | refl => rfl
  | @step x m y a _ ih =>
    exact (T.dep _ _ _ (T.symm _ _ _ a) (W.offLo _)).trans ih

theorem Wait.unique_root (W : Wait T w)
    (a : T.agree z (T.e n) (lo T w n)) (b : T.agree z (T.e m) (lo T w m))
    (born : Root T m) (le : lo T w n ≤ lo T w m) : n = m := by
  by_cases h : n = m
  · exact h
  have c := T.trans _ _ _ _ (T.symm _ _ _ a) (T.mono _ _ _ _ b le)
  have d := T.dep _ _ _ c (W.offLo n)
  have k := W.wait n m _ h (Int.le_refl _) c
  have o : T.D (T.e n) < T.cut n T.d := T.off _
  unfold Root at born
  omega

theorem Follows.retain (h : Follows T w x z) (W : Wait T w) (born : Root T n)
    (a : T.agree x (T.e n) (lo T w n)) : T.agree z (T.e n) (lo T w n) := by
  induction h with
  | refl => exact a
  | @step x m y b _ ih =>
    apply ih
    rcases Int.le_total (lo T w m) (lo T w n) with s|s
    · rw [W.unique_root b a born s]
      exact T.refl _ _
    exact T.trans _ _ _ _ (T.symm _ _ _ (T.mono _ _ _ _ b s)) a

/-- All histories leading to the same terminal end have at most two
prices together. In particular one cannot stack two different increases
on successive views up to the lowest gate of other lines. -/
theorem Coordinate.two (Q : Coordinate T L H φ p) (W : Wait T w) (le : ∀ n, T.d + w n ≤ L) (z : Z) :
    ∃ v : Int, ∀ x, Follows T w x z → p x = φ (T.D z) ∨ p x = v := by
  have trace : ∀ z, p z = φ (T.D z) ∨
      ∃ n, Root T n ∧ T.agree z (T.e n) (lo T w n) ∧ T.D z = T.D (T.e n) ∧ p z = p (T.e n) := by
    intro z
    rcases Q.trace z with h | ⟨n, a, b, c⟩
    · exact .inl h
    · exact .inr ⟨n, a, T.mono _ _ _ _ b (T.cut_mono n (le n)), c⟩
  by_cases a : ∃ n, Root T n ∧ T.agree z (T.e n) (lo T w n)
  · obtain ⟨n,b,c⟩ := a
    refine ⟨p (T.e n),fun x h => ?_⟩
    rcases trace x with t|⟨m,e,f,_,u⟩
    · exact .inl ((h.dep W) ▸ t)
    have j := h.retain W e f
    have eq : m = n := (Int.le_total (lo T w m) (lo T w n)).elim
      (W.unique_root j c b) (fun l => (W.unique_root c j e l).symm)
    exact .inr (eq ▸ u)
  refine ⟨p z,fun x h => ?_⟩
  rcases trace x with t|⟨m,e,f,_,_⟩
  · exact .inl ((h.dep W) ▸ t)
  exact (a ⟨m,e,h.retain W e f⟩).elim
end NoClock
