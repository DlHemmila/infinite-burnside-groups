import Burnside381.Odd.Medium.Law97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# The line on which the misread point parts from the other one, on the tree

(6.3) of docs/odd.md, for one observer. `z` is b and `u` is c. `J₂, J₁, J` are the lines of three consecutive copies of the run of largest period, and `P` is the period.
Both targets follow `J₁`, and `J` for `j` laps, `1 ≤ j ≤ 10`. They are read differently, and `J` is not in the chain of `z`.

`part_line`: then `u` follows a line `n` for 16 counted laps, `z` does not follow it for six, and the back end of `n` separates before the first lap of `J` ends. The cases
`α ≥ 6` and `α ≤ 5` of the text are treated alike.
-/

namespace Gates
open Clock
variable {N Z : Type} {T : Tree N Z} {Γ : Law} [Fits T Γ] (W : Lag T Γ) {z u : Z} {t : Int} {φ : Int → Int}

/-- A step is the same for two targets that agree beyond the place where the line is left. -/
theorem Step.move {s : State N} {n : N} (a : T.agree z u t) (st : Step T Γ u s n) (off : ¬ T.agree z (T.e s.line) t) (on : T.agree z (T.e n) (L T Γ n))
    (lt : t < L T Γ n) : Step T Γ z s n := by
  have ex := same_exit off a
  have off' : ¬ T.agree u (T.e s.line) t := fun x => off ((ex t).mpr x)
  have bt : T.b n < t := Int.lt_of_not_ge fun ge => off' (down st.leave.born ge)
  refine ⟨⟨st.leave.ne, (ex _).mpr st.leave.born, ⟨_, Int.le_refl _, on, fun x => off (down x (Int.le_of_lt lt))⟩⟩, fun x => st.free ((ex _).mp x), ?_, ?_⟩
  · intro h; exact st.back.1 ((ex _).mp h)
  · intro h; exact st.back.2 fun x => h ((ex _).mpr x)

include W in
/-- **The line on which two targets with different readings part**, with the line before it. -/
theorem fork_line (a : T.agree z u t) (d : T.D z < t) (ne : value T Γ φ z ≠ value T Γ φ u) :
    ∃ n x, (x = z ∨ x = u) ∧ T.agree x (T.e n) t ∧ T.agree x (T.e n) (L T Γ n) ∧
      (Root T n ∨ ∃ R, T.agree z (T.e R) (L T Γ R) ∧ L T Γ R ≤ t ∧ ¬ T.agree z (T.e R) t ∧ T.agree z (T.e R) (T.b n)) ∧
      (T.agree z (T.e n) (L T Γ n) → ∃ k f, Chain T Γ z k f ∧ (f k).line = n) := by
  have D : T.D u = T.D z := T.dep _ _ _ a d
  -- one of the two has the larger value through `R`
  have go : ∀ {x y R}, (x = z ∧ y = u ∨ x = u ∧ y = z) → T.agree x y t → High T Γ x R → ¬ High T Γ y R →
      ∃ n x, (x = z ∨ x = u) ∧ T.agree x (T.e n) t ∧ T.agree x (T.e n) (L T Γ n) ∧
      (Root T n ∨ ∃ R, T.agree z (T.e R) (L T Γ R) ∧ L T Γ R ≤ t ∧ ¬ T.agree z (T.e R) t ∧ T.agree z (T.e R) (T.b n)) ∧
      (T.agree z (T.e n) (L T Γ n) → ∃ k f, Chain T Γ z k f ∧ (f k).line = n) := by
    intro x y R who axy h h'
    have mem : x = z ∨ x = u := who.elim (fun h => .inl h.1) (fun h => .inr h.1)
    have toz : T.agree x z t := by
      rcases who with h | h
      · rw [h.1]; exact T.refl _ _
      · rw [h.1]; exact T.symm _ _ _ a
    by_cases le : L T Γ R ≤ t
    · have su : Starts T Γ y R := ⟨h.1.root, swap (down axy le) h.1.on⟩
      rcases h.2.fork axy (fun e => h' ⟨su, e⟩) (Chain.one h.1) rfl le with ⟨k, f, C, le', on⟩ | ⟨k, f, n, C, le', off, on, lt, st⟩
      · have Cz := C.congr toz le'
        refine ⟨_, x, mem, on, C.on (Nat.le_refl _), ?_, fun _ => ⟨k, f, Cz, rfl⟩⟩
        by_cases k0 : k = 0
        · subst k0; exact .inl C.root.root
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
          have st := Cz.step m (by omega)
          have lo := Cz.on (i := m) (by omega)
          have r := Cz.rise (i := m) (by omega)
          have dl := d_le_L (T := T) (Γ := Γ) (f (m + 1)).line
          have l' : L T Γ (f (m + 1)).line ≤ t := le'
          exact .inr ⟨(f m).line, lo, by omega, fun x => st.leave.seven lo (down x (by omega)), st.leave.born⟩
      · have Cz := C.congr toz le'
        have offz : ¬ T.agree z (T.e (f k).line) t := fun x => off (T.trans _ _ _ _ toz x)
        have ofR := Cz.on (i := k) (Nat.le_refl _)
        -- the one that steps
        have step : ∃ x', (x' = z ∨ x' = u) ∧ T.agree z x' t ∧ Step T Γ x' (f k) n := by
          rcases st with st | st
          · exact ⟨x, mem, T.symm _ _ _ toz, st⟩
          · refine ⟨y, ?_, T.trans _ _ _ _ (T.symm _ _ _ toz) axy, st⟩
            exact who.elim (fun h => .inr h.2) (fun h => .inl h.2)
        obtain ⟨x', mem', ax', st'⟩ := step
        have on' := st'.on
        have bt : T.b n < t := Int.lt_of_not_ge fun ge => offz (T.trans _ _ _ _ ax' (down st'.leave.born ge))
        refine ⟨n, x', mem', down on' (Int.le_of_lt lt), on',
          .inr ⟨(f k).line, ofR, le', offz, T.trans _ _ _ _ (down ax' (Int.le_of_lt bt)) st'.leave.born⟩, fun onz => ?_⟩
        obtain ⟨f', C', _, new⟩ := Cz.extend (st'.move ax' offz onz lt)
        exact ⟨k + 1, f', C', new⟩
    · refine ⟨R, x, mem, down h.1.on (by omega), h.1.on, .inl h.1.root, fun onz => ⟨0, _, Chain.one ⟨h.1.root, onz⟩, rfl⟩⟩
  have : ∃ R, ¬ (High T Γ z R ↔ High T Γ u R) := by
    apply Classical.byContradiction
    intro no
    exact ne (value_same W D.symm fun R => Classical.byContradiction fun x => no ⟨R, x⟩)
  obtain ⟨R, hR⟩ := this
  by_cases h : High T Γ z R
  · exact go (.inl ⟨rfl, rfl⟩) a h (fun h' => hR ⟨fun _ => h', fun _ => h⟩)
  · exact go (.inr ⟨rfl, rfl⟩) (T.symm _ _ _ a) (Classical.byContradiction fun x => hR ⟨fun y => absurd y h, fun y => absurd y x⟩) h

/-- A target that is read differently from one with which it agrees through the lowest gate of `J` has `J` in its chain. (Here from
`fork_line`.) -/
theorem in_chain {A : Three} [Good3 T A] (W : Lag T A.law) {J : N} (a : T.agree z u (L T A.law J)) (on : T.agree z (T.e J) (L T A.law J))
    (ne : value T A.law φ z ≠ value T A.law φ u) : ∃ k f, Chain T A.law z k f ∧ (f k).line = J := by
  have off : T.D (T.e J) < T.cut J T.d := T.off J
  have dj := d_le_L (T := T) (Γ := A.law) J
  have dz := T.dep _ _ _ (T.symm _ _ _ on) (Int.lt_of_lt_of_le off dj)
  have du := T.dep _ _ _ a (by omega)
  apply Classical.byContradiction
  intro h
  have no (x : Z) (ax : T.agree z x (L T A.law J)) (R : N) : ¬ High T A.law x R := by
    rintro ⟨st, _⟩
    by_cases lt : L T A.law R < L T A.law J
    · exact h (reach W a on ne R (T.trans _ _ _ _ (down ax (Int.le_of_lt lt)) st.on) lt)
    have front := T.trans _ _ _ _ ax (down st.on (Int.le_of_not_gt lt))
    by_cases eq : J = R
    · subst R
      exact h ⟨0, _, Chain.one ⟨st.root, on⟩, rfl⟩
    have born := W.low J R eq (swap on front)
    have dr := T.dep _ _ _ front (by omega)
    have root := st.root
    unfold Root at root
    omega
  apply ne
  apply value_same W du.symm
  exact fun R => ⟨fun q => (no z (T.refl _ _) R q).elim, fun q => (no u a R q).elim⟩

/-- **The line on which the misread point parts.** -/
theorem part_line (d6 : T.d = 6) (W : Lag T law97.law) (sh : Sharp T 5) {J₂ J₁ J : N} {P s v E : Int} {k j : Nat} {r₂ : Int}
    (k16 : 16 ≤ k) (fit : (k : Int) * P ≤ v) (j1 : 1 ≤ j) (j10 : j ≤ 10) (P0 : 0 < P)
    (p₂ : T.p J₂ = P) (p₁ : T.p J₁ = P) (p : T.p J = P) (aJ : T.a J = s) (aJ₁ : T.a J₁ = s - v) (r0 : 0 ≤ r₂) (at₂ : T.cut J₂ r₂ = s - 2 * v + 10 * P)
    (on₁ : T.agree z (T.e J₁) (s - v + k * P)) (off₁ : ¬ T.agree z (T.e J₁) (s + P)) (on : T.agree z (T.e J) (s + k * P))
    (out : ¬ T.agree u (T.e J) (T.cut J 11)) (low : T.D z ≤ s - 2 * v + 11 * P) (room : s + 10 * P ≤ E)
    (a : T.agree z u (s + j * P)) (ne : value T law97.law φ z ≠ value T law97.law φ u)
    (notJ : ¬ ∃ k f, Chain T law97.law z k f ∧ (f k).line = J)
    (small : ∀ R, R ≠ J₂ → T.agree z (T.e R) (L T law97.law R) → L T law97.law R ≤ E → T.agree z (T.e R) (s - 2 * v + 10 * P) → T.p R ≤ P)
    (lap : ∀ n, T.agree z (T.e n) E → ¬ T.σ n ≤ s)
    (back : ∀ n c, T.cut J₁ 10 < T.σ n → T.cut n 6 ≤ c → T.agree z (T.e n) c → c ≤ E →
      ∃ n₂, T.p n₂ = T.p n ∧ T.a n₂ = T.a n - v ∧ T.σ n₂ = T.σ n - v ∧ T.agree z (T.e n₂) (c - v)) :
    ∃ n, T.agree u (T.e n) (L T law97.law n) ∧ T.agree u (T.e n) (s + j * P) ∧ T.b n < s + P ∧ T.cut J₁ 10 < T.σ n ∧ ¬ T.agree z (T.e n) (T.cut n 6) := by
  haveI := good97 d6
  have L16 : ∀ n, L T law97.law n = T.cut n 16 := fun _ => rfl
  have kP : 16 * P ≤ (k : Int) * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have jP : P ≤ (j : Int) * P := by have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ j by omega) (show (0 : Int) ≤ P by omega); omega
  have jP' : (j : Int) * P ≤ 10 * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have cJ : ∀ i : Int, T.cut J i = s + i * P := by intro i; unfold Tree.cut; rw [aJ, p]
  have cJ₁ : ∀ i : Int, T.cut J₁ i = s - v + i * P := by intro i; unfold Tree.cut; rw [aJ₁, p₁]
  have sJ := T.start J
  have sJ₁ := T.start J₁
  have sJ₂ : T.σ J₂ ≤ s - 2 * v + 10 * P := by
    have := T.start J₂; have := T.cut_mono J₂ r0; rw [at₂] at this; unfold Tree.cut at this; omega
  have ne12 : J₁ ≠ J₂ := by
    intro e; rw [e] at aJ₁
    have := T.cut_mono J₂ r0; rw [at₂] at this; unfold Tree.cut at this; omega
  have dt : T.D z < s + j * P := by omega
  obtain ⟨n, x, mem, onx, onL, birth, chain⟩ := fork_line (φ := φ) W a dt ne
  have toz : T.agree z x (s + j * P) := mem.elim (fun e => by rw [e]; exact T.refl _ _) (fun e => by rw [e]; exact a)
  have onz : T.agree z (T.e n) (s + j * P) := T.trans _ _ _ _ toz onx
  -- it is not the line of the third copy
  have nJ : n ≠ J := by
    intro e
    rw [e] at onL chain
    rcases mem with h | h
    · rw [h] at onL; exact notJ (chain onL)
    · rw [h] at onL; exact out (down onL (by rw [L16]; exact T.cut_mono J (by decide)))
  -- it starts behind lap 10 of the second copy
  have start : T.cut J₁ 10 < T.σ n := by
    apply Int.lt_of_not_ge
    intro le
    have e : J₁ = n := Classical.byContradiction fun e => T.only J₁ n (T.cut J₁ 16) 10 e
      (swap (down on₁ (by rw [cJ₁]; omega)) (down onz (by rw [cJ₁]; omega))) (by decide) le (by rw [d6]; exact Int.le_refl _)
    rw [← e] at onz
    exact off₁ (down onz (by omega))
  -- a line that is followed for 16 laps does not show the first lap of the third copy
  have early : ∀ R, T.agree z (T.e R) (L T law97.law R) → L T law97.law R ≤ s + j * P → ¬ T.agree z (T.e R) (s + P) := by
    intro R lo le on'
    have RJ : J ≠ R := by
      intro e; rw [← e, L16, cJ] at le; omega
    have pR : T.p R ≤ P := by
      by_cases e : R = J₂
      · rw [e, p₂]; exact Int.le_refl _
      · exact small R e lo (by omega) (down on' (by omega))
    by_cases c : T.σ R ≤ s
    · refine T.one J R (s + P) 0 RJ (by rw [p]; exact pR) (swap (down on (by omega)) on') (Int.le_refl _) (by rw [aJ]; omega) ?_
      rw [aJ, p]; omega
    · refine T.only R J (L T law97.law R) 0 (Ne.symm RJ) (swap lo (down on (by omega))) (Int.le_refl _) ?_ ?_
      · have := T.start R; omega
      · rw [d6]; exact T.cut_mono R (by decide)
  have born : T.b n < s + P := by
    rcases birth with r | ⟨R, lo, le, _, bo⟩
    · have same : T.D (T.e n) = T.D z := T.dep _ _ _ onz dt
      have r : T.b n ≤ T.D (T.e n) := r
      omega
    · exact Int.lt_of_not_ge fun ge => early R lo le (down bo ge)
  have six : ¬ T.agree z (T.e n) (T.cut n 6) := by
    intro on6
    have pn := T.p_pos n
    have sn := T.start n
    by_cases c : T.σ n ≤ s
    · -- it contains the first lap of the third copy, so it is heavier
      have big : P < T.p n := by
        apply Int.lt_of_not_ge
        intro le
        refine T.one J n (s + P) 0 (Ne.symm nJ) (by rw [p]; exact le) (swap (down on (by omega)) (down onz (by omega))) (Int.le_refl _) (by rw [aJ]; omega) ?_
        rw [aJ, p]; omega
      -- the six laps end on the third copy
      have short : T.cut n 6 < s + k * P := by
        apply Int.lt_of_not_ge
        intro ge
        exact T.only J n (T.cut J 6) 0 (Ne.symm nJ) (swap (down on (by rw [cJ]; omega)) (down on6 (by rw [cJ]; omega))) (Int.le_refl _) (by rw [aJ]; omega)
          (by rw [d6]; exact Int.le_refl _)
      have inE : T.cut n 6 ≤ E := by
        apply Int.le_of_not_gt
        intro gt
        exact lap n (down on6 (Int.le_of_lt gt)) c
      obtain ⟨c₀, hc⟩ : ∃ c₀, c₀ = max (s + j * P) (T.cut n 6) := ⟨_, rfl⟩
      have onc : T.agree z (T.e n) c₀ := by
        rcases Int.le_total (s + j * P) (T.cut n 6) with h | h
        · rw [hc, Int.max_eq_right h]; exact on6
        · rw [hc, Int.max_eq_left h]; exact onz
      obtain ⟨n₂, pp, pa, ps, on₂⟩ := back n c₀ start (by omega) onc (by omega)
      have cn₂ : ∀ i : Int, T.cut n₂ i = T.cut n i - v := by intro i; unfold Tree.cut; rw [pa, pp]; omega
      have on6' : T.agree z (T.e n₂) (T.cut n₂ 6) := down on₂ (by rw [cn₂]; omega)
      have sn₂ : s - 2 * v + 10 * P < T.σ n₂ := by rw [cJ₁] at start; omega
      have n21 : n₂ ≠ J₁ := by intro e; rw [e, p₁] at pp; omega
      have n22 : n₂ ≠ J₂ := by intro e; rw [e, p₂] at pp; omega
      have a61 : T.agree (T.e n₂) (T.e J₁) (T.cut n₂ 6) := swap on6' (down on₁ (by rw [cn₂]; omega))
      -- the last of these laps does not lie on the second copy
      have five : T.cut n₂ 5 < T.σ J₁ := by
        apply Int.lt_of_not_ge
        intro le
        exact T.one n₂ J₁ (T.cut n₂ 6) 5 n21 (by rw [p₁, pp]; omega) a61 (by decide) le (Int.le_refl _)
      -- so the back end of the second copy separates behind the first of them
      have late : T.cut n₂ 1 < T.b J₁ := by
        apply Int.lt_of_not_ge
        intro le
        have := sh n₂ J₁ (T.cut n₂ 6) 1 a61 (by decide) le (Int.le_refl _)
        rw [show (1 : Int) + 5 - 1 = 5 by decide] at this
        omega
      have one' : T.cut n₂ 0 < T.cut n₂ 1 := by unfold Tree.cut; have := T.p_pos n₂; omega
      have o1 : T.cut n₂ 1 = T.a n₂ + T.p n₂ := by unfold Tree.cut; omega
      have sa := T.start n₂
      have s0 : T.σ n₂ ≤ T.cut n₂ 0 := by have := T.start n₂; unfold Tree.cut; omega
      -- but the second copy is in the chain
      have o16 : T.agree z (T.e J₁) (L T law97.law J₁) := down on₁ (by rw [L16, cJ₁]; omega)
      obtain ⟨i, f, C, last⟩ := in_chain (A := law97) (φ := φ) W (down a (by rw [L16, cJ₁]; omega)) o16 ne
      by_cases i0 : i = 0
      · subst i0
        have r := C.root.root
        rw [last] at r
        have same : T.D (T.e J₁) = T.D z := T.dep _ _ _ o16 (by rw [L16, cJ₁]; omega)
        have r : T.b J₁ ≤ T.D (T.e J₁) := r
        omega
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0
        have st := C.step m (by omega)
        have lo := C.on (i := m) (by omega)
        have r := C.rise (i := m) (by omega)
        have last' : (f (m + 1)).line = J₁ := last
        rw [last'] at st r
        rw [d6, cJ₁] at r
        obtain ⟨Q, hQ⟩ : ∃ Q, Q = (f m).line := ⟨_, rfl⟩
        rw [← hQ] at lo r
        have bo : T.agree z (T.e Q) (T.b J₁) := by rw [hQ]; exact st.leave.born
        have QJ : Q ≠ J₁ := by rw [hQ]; exact Ne.symm st.leave.ne
        have pQ : T.p Q ≤ P := by
          by_cases e : Q = J₂
          · rw [e, p₂]; exact Int.le_refl _
          · exact small Q e lo (by omega) (down bo (by omega))
        have Qn : n₂ ≠ Q := by intro e; rw [← e, pp] at pQ; omega
        by_cases c' : T.σ Q ≤ T.cut n₂ 0
        · exact T.one n₂ Q (T.cut n₂ 1) 0 Qn (by rw [pp]; omega) (swap (down on6' (T.cut_mono n₂ (by decide))) (down bo (Int.le_of_lt late))) (Int.le_refl _) c'
            (Int.le_refl _)
        · have sQ := T.start Q
          have more : c₀ - v < T.cut Q 6 := by
            apply Int.lt_of_not_ge
            intro le
            exact T.only Q n₂ (T.cut Q 6) 0 (Ne.symm Qn) (swap (down lo (T.cut_mono Q (by decide))) (down on₂ le)) (Int.le_refl _) (by omega)
              (by rw [d6]; exact Int.le_refl _)
          exact T.only Q J₁ (T.cut Q 12) 6 QJ (swap (down lo (T.cut_mono Q (by decide))) (down on₁ (by
            have := T.cut_mono Q (show (12 : Int) ≤ 16 by decide); rw [L16] at r; omega))) (by decide) (by show T.σ J₁ ≤ T.cut Q 6; omega)
            (by rw [d6]; exact Int.le_refl _)
    · -- it starts inside the third copy
      by_cases c2 : T.cut n 6 ≤ s + k * P
      · exact T.only n J (T.cut n 6) 0 nJ (swap on6 (down on c2)) (Int.le_refl _) (by omega) (by rw [d6]; exact Int.le_refl _)
      · have ag : T.agree (T.e J) (T.e n) (s + k * P) := swap on (down on6 (by omega))
        have q := sh J n _ 1 ag (by decide) (by rw [cJ]; omega) (by rw [cJ]; omega)
        exact T.only J n (T.cut J 11) 5 (Ne.symm nJ) (down ag (by rw [cJ]; omega)) (by decide) (by
          rw [show (1 : Int) + 5 - 1 = 5 by decide] at q; exact Int.le_of_lt q) (by rw [d6]; exact Int.le_refl _)
  refine ⟨n, ?_, ?_, born, start, six⟩
  · rcases mem with e | e
    · rw [e] at onL; exact absurd (down onL (by rw [L16]; exact T.cut_mono n (by decide))) six
    · rw [e] at onL; exact onL
  · exact swap a onz

end Gates
