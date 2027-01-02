import InfiniteBurnside.Odd.Short.DecidingD
import InfiniteBurnside.Odd.Gates.HiddenD

/-! The first extra line in (5.1). The birth bound alone does not assert
that the new line was followed to its low gate. Here both the low gate
and its predecessor (or the uncorrected value at b) are retained. -/
set_option autoImplicit false
namespace Gates.Short97
open Clock
variable {N Z : Type} {T : Tree N Z} {Γ : Law} [Fits T Γ]
    {b c : Z} {m t : Int} {φ : Int → Int}

structure Added (T : Tree N Z) (Γ : Law) (φ : Int → Int) (b c : Z)
    (m t : Int) (n : N) : Prop where
  born : T.b n ≤ m
  front : T.agree b (T.e n) t
  low : T.agree c (T.e n) (L T Γ n)
  missed : ¬ T.agree b (T.e n) (L T Γ n)
  prev : value T Γ φ b = φ (T.D b) ∨
    ∃ s, T.agree c (T.e s.line) (L T Γ s.line) ∧ Step T Γ c s n

/-- Every low display born by m has ended before m on b. On a shared
prefix past m the only possible change is an extra line on c. -/
theorem added (W : Lag T Γ) (ag : T.agree b c t)
    (early : T.D b ≤ m) (far : m < t)
    (cost : value T Γ φ b ≠ value T Γ φ c)
    (cap : ∀ n, T.b n ≤ m → ∀ k, L T Γ n ≤ k → T.agree b (T.e n) k → k < m) :
    ∃ n, Added T Γ φ b c m t n := by
  have dep := T.dep _ _ _ ag (by omega)
  let P := fun s : State N => T.b s.line ≤ m ∧ T.agree b (T.e s.line) (L T Γ s.line)
  have ended (s : State N) (p : P s) {k} (hit : T.agree b (T.e s.line) k) : k < m := by
    by_cases e : L T Γ s.line ≤ k
    · exact cap _ p.1 _ e hit
    · have := cap _ p.1 _ (Int.le_refl _) p.2
      omega
  apply Classical.byContradiction
  intro none
  have roots (n : N) : Starts T Γ b n ↔ Starts T Γ c n := by
    constructor
    · intro h
      have bd : T.b n ≤ m := by have := h.root; have := h.dep; unfold Root at *; omega
      have e := cap _ bd _ (Int.le_refl _) h.on
      exact ⟨h.root,swap (down ag (by omega)) h.on⟩
    · intro h
      by_cases yes : T.agree b (T.e n) (L T Γ n)
      · exact ⟨h.root,yes⟩
      have lt : t < L T Γ n := Int.lt_of_not_ge fun e =>
        yes (T.trans _ _ _ _ (down ag e) h.on)
      have bd : T.b n ≤ m := by have := h.root; have := h.dep; unfold Root at *; omega
      exfalso
      apply none
      refine ⟨n,bd,T.trans _ _ _ _ ag (down h.on (by omega)),h.on,yes, .inl ?_⟩
      apply value_low
      rintro ⟨r,rr⟩
      have rd : T.b r ≤ m := Int.le_trans rr.1.root (by rw [←rr.1.dep]; exact early)
      have re := cap _ rd _ (Int.le_refl _) rr.1.on
      have rh : Starts T Γ c r := ⟨rr.1.root,swap (down ag (by omega)) rr.1.on⟩
      have eq := h.unique W rh
      subst n
      exact yes rr.1.on
  have moves (s : State N) (p : P s) :
      (behind T Γ b s ↔ behind T Γ c s) ∧
      ∀ n, (Step T Γ b s n ↔ Step T Γ c s n) ∧ (Step T Γ b s n → P (adv T Γ b s n)) := by
    have off : ¬T.agree b (T.e s.line) t := fun hit => Int.not_lt_of_ge (Int.le_of_lt far) (ended s p hit)
    have ex := same_exit off ag
    refine ⟨ex _,fun n => ⟨⟨?_,?_⟩,?_⟩⟩
    · intro st
      have lim := cap n (Int.le_of_lt (ended s p st.leave.born)) _ (Int.le_refl _) st.on
      exact st.congr off ag p.2 (by omega)
    · intro st
      have low := (ex _).mp p.2
      have bd := ended s p ((ex _).mpr st.leave.born)
      by_cases le : L T Γ n ≤ t
      · exact st.congr (fun h => off ((ex _).mpr h)) (T.symm _ _ _ ag) low le
      exfalso
      exact none ⟨n,Int.le_of_lt bd,T.trans _ _ _ _ ag (down st.on (by omega)),
        st.on,fun h => le (by have := cap n (Int.le_of_lt bd) _ (Int.le_refl _) h; omega),
        .inr ⟨s,low,st⟩⟩
    · intro st
      exact ⟨Int.le_of_lt (ended s p st.leave.born), st.on⟩
  apply cost
  apply value_same W dep.symm
  intro n
  have initP (h : Starts T Γ b n) : P (init n) :=
    ⟨Int.le_trans h.root (by rw [←h.dep];exact early),h.on⟩
  constructor
  · intro h
    exact ⟨(roots n).mp h.1,End.move P moves h.2 (initP h.1)⟩
  · intro h
    have st := (roots n).mpr h.1
    refine ⟨st,End.move P ?_ h.2 (initP st)⟩
    intro s p
    obtain ⟨hs,go⟩ := moves s p
    exact ⟨hs.symm,fun r => ⟨(go r).1.symm,fun g => (go r).2 ((go r).1.mpr g)⟩⟩

end Gates.Short97
