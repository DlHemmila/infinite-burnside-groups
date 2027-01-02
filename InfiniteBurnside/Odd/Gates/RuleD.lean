import InfiniteBurnside.Odd.Frame.Burnside.Clock.Tree

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The gate rule with variable numbers

For exponent 93 the numbers are 6 (laps that two lines never share), 9, 15 and 25.
Here they are `T.d`, `Γ.w`, `Γ.lo` and `Γ.hi`, and the proofs use only `T.d + w ≤ lo` and `lo + w ≤ hi` (`Fits`).
The place where the laps of a line are counted from is `T.a`. It depends on the observer and the line, not on the target.
-/

namespace Gates
open Clock

variable {N Z : Type}

/-- The current line of a chain, the periods before it, and which of the two
values is attached to the far side of the gate. -/
structure State (N : Type) where
  line : N
  past : List Int
  flip : Bool

/-- The gates, as a function of the periods before the current line and its own period, with three
numbers: another line goes on for fewer than `w` laps, `lo` is the lowest gate, `hi` the highest one. -/
structure Law where
  w : Int
  lo : Int
  hi : Int
  g : List Int → Int → Int

/-- What the numbers have to satisfy. `T.d` is the number of laps that two lines never share. -/
class Fits (T : Tree N Z) (Γ : Law) : Prop where
  nn : 0 ≤ Γ.w
  low : T.d + Γ.w ≤ Γ.lo
  high : Γ.lo + Γ.w ≤ Γ.hi

variable (T : Tree N Z) (Γ : Law)

/-- The ends of lap `lo` and of lap `hi`. -/
abbrev L (n : N) : Int := T.cut n Γ.lo
abbrev H (n : N) : Int := T.cut n Γ.hi

/-- The departure of a line that separates on `X`. -/
def Root (T : Tree N Z) (n : N) : Prop := T.b n ≤ T.D (T.e n)

theorem Root.rev {T : Tree N Z} {n : N} (h : Root T n) : Root T (T.rev n) := by
  unfold Root at *
  rw [T.b_rev]
  apply Int.not_lt.mp
  intro lt
  have := T.dep _ _ _ (T.symm _ _ _ ((T.birth n (T.b n)).mpr (Int.le_refl _))) lt
  omega

def gate (s : State N) : Int := T.cut s.line (Γ.g s.past (T.p s.line))

/-- `z` leaves the current line and goes on to `n`, without the condition on the back end. -/
structure Leave (z : Z) (R n : N) : Prop where
  ne : n ≠ R
  born : T.agree z (T.e R) (T.b n)
  beyond : ∃ c, L T Γ n ≤ c ∧ T.agree z (T.e n) c ∧ ¬ T.agree z (T.e R) c

def behind (z : Z) (s : State N) : Prop := T.agree z (T.e s.line) (gate T Γ s)

structure Step (z : Z) (s : State N) (n : N) : Prop where
  leave : Leave T Γ z s.line n
  free : ¬ T.agree z (T.e s.line) (H T Γ s.line)
  back : (behind T Γ z s → ¬ T.agree (T.e (T.rev n)) (T.e s.line) (L T Γ s.line)) ∧
    (¬ behind T Γ z s → T.agree (T.e (T.rev n)) (T.e s.line) (gate T Γ s))

open Classical in
noncomputable def side (z : Z) (s : State N) : Bool := decide (behind T Γ z s)

noncomputable def adv (z : Z) (s : State N) (n : N) : State N :=
  ⟨n, T.p s.line :: s.past, Bool.xor s.flip (side T Γ z s)⟩

/-- The side on which the chain of `z` ends, starting from a state. -/
inductive End (z : Z) : State N → Bool → Prop
  | stop (s : State N) (h : ∀ n, ¬ Step T Γ z s n) : End z s (Bool.xor (side T Γ z s) s.flip)
  | go (s : State N) (n : N) (h : Step T Γ z s n) (b : Bool) (e : End z (adv T Γ z s n) b) : End z s b

def init (R : N) : State N := ⟨R, [], false⟩

structure Starts (z : Z) (R : N) : Prop where
  root : Root T R
  on : T.agree z (T.e R) (L T Γ R)

def High (z : Z) (R : N) : Prop := Starts T Γ z R ∧ End T Γ z (init R) true

open Classical in
noncomputable def value (φ : Int → Int) (z : Z) : Int :=
  if h : ∃ R, High T Γ z R then max (φ (T.D (T.e h.choose))) (φ (T.D (T.e (T.rev h.choose))))
  else φ (T.D z)

/-- All gates lie between the lowest and the highest one. -/
def Range (_ : Tree N Z) (Γ : Law) : Prop := ∀ l p, Γ.lo ≤ Γ.g l p ∧ Γ.g l p ≤ Γ.hi

/-- After the separation of `n` fewer than `Γ.w` further laps of another line `m` follow. -/
structure Lag (T : Tree N Z) (Γ : Law) : Prop where
  wait : ∀ m n i, m ≠ n → T.d ≤ i → T.agree (T.e m) (T.e n) (T.cut m (i + Γ.w)) → T.cut m i ≤ T.b n

variable {T Γ} [Fits T Γ] (W : Lag T Γ) (G : Range T Γ)
  {z u y : Z} {R R' n n' l : N} {s : State N} {b b' : Bool} {c : Int}

theorem side_iff : side T Γ z s = true ↔ behind T Γ z s := by simp [side]

theorem side_eq (h : behind T Γ z s ↔ behind T Γ u s) : side T Γ z s = side T Γ u s := by
  simp [side, h]

theorem L_le_H (n : N) : L T Γ n ≤ H T Γ n :=
  T.cut_mono n (by have := Fits.high (T := T) (Γ := Γ); have := Fits.nn (T := T) (Γ := Γ); omega)
theorem d_le_L (n : N) : T.cut n T.d ≤ L T Γ n :=
  T.cut_mono n (by have := Fits.low (T := T) (Γ := Γ); have := Fits.nn (T := T) (Γ := Γ); omega)

/-- The waiting law at the lowest gate and at the highest one. -/
theorem Lag.low (W : Lag T Γ) (m n : N) (ne : m ≠ n) (h : T.agree (T.e m) (T.e n) (L T Γ m)) : T.cut m T.d ≤ T.b n :=
  W.wait m n T.d ne (Int.le_refl _) (T.mono _ _ _ _ h (T.cut_mono m (Fits.low (T := T) (Γ := Γ))))

theorem Lag.high (W : Lag T Γ) (m n : N) (ne : m ≠ n) (h : T.agree (T.e m) (T.e n) (H T Γ m)) : L T Γ m ≤ T.b n :=
  W.wait m n Γ.lo ne (by have := Fits.low (T := T) (Γ := Γ); have := Fits.nn (T := T) (Γ := Γ); omega)
    (T.mono _ _ _ _ h (T.cut_mono m (Fits.high (T := T) (Γ := Γ))))

include G in
theorem gate_ge (s : State N) : L T Γ s.line ≤ gate T Γ s := T.cut_mono _ (G _ _).1
include G in
theorem gate_le (s : State N) : gate T Γ s ≤ H T Γ s.line := T.cut_mono _ (G _ _).2

theorem swap (a : T.agree z u c) (h : T.agree z y c) : T.agree u y c :=
  T.trans _ _ _ _ (T.symm _ _ _ a) h

theorem down {c' : Int} (h : T.agree z u c) (le : c' ≤ c) : T.agree z u c' := T.mono _ _ _ _ h le

/-- The current line is left before the seventh lap of the next one ends. -/
theorem Leave.seven (h : Leave T Γ z R n) (low : T.agree z (T.e R) (L T Γ R)) :
    ¬ T.agree z (T.e R) (T.cut n T.d) := by
  intro bad
  obtain ⟨c, hc, a, off⟩ := h.beyond
  rcases Int.le_total (T.cut n T.d) (L T Γ R) with le | le
  · have : L T Γ R < c := Int.lt_of_not_ge fun g => off (down low g)
    exact h.ne (T.same (swap (down a (by omega)) low) le (d_le_L R))
  · have := d_le_L (T := T) (Γ := Γ) n
    exact h.ne (T.same (swap (down a (by omega)) bad) (Int.le_refl _) (by have := d_le_L (T := T) (Γ := Γ) R; omega))

include W in
/-- There is at most one next line. -/
theorem Leave.unique (h : Leave T Γ z R n) (h' : Leave T Γ z R n')
    (low : T.agree z (T.e R) (L T Γ R)) : n = n' := by
  have key : ∀ {n n'}, Leave T Γ z R n → Leave T Γ z R n' → L T Γ n ≤ L T Γ n' → n = n' := by
    intro n n' h h' le
    obtain ⟨c, hc, a, _⟩ := h.beyond
    obtain ⟨c', hc', a', _⟩ := h'.beyond
    have ag := swap (down a hc) (down a' (Int.le_trans le hc'))
    by_cases x : T.cut n' T.d ≤ L T Γ n
    · exact T.same ag (d_le_L n) x
    · apply Classical.byContradiction
      intro ne
      have := W.low n n' ne ag
      exact h.seven low (down h'.born this)
  rcases Int.le_total (L T Γ n) (L T Γ n') with le | le
  · exact key h h' le
  · exact (key h' h le).symm

include W in
theorem Starts.unique (h : Starts T Γ z R) (h' : Starts T Γ z R') : R = R' := by
  have key : ∀ {R R'}, Starts T Γ z R → Starts T Γ z R' → L T Γ R ≤ L T Γ R' → R = R' := by
    intro R R' h h' le
    have ag := swap h.on (down h'.on le)
    apply Classical.byContradiction
    intro ne
    have b1 := W.low R R' ne ag
    have b2 := h'.root
    have o := T.off R
    have o' := T.off R'
    have e1 := T.dep _ _ _ (T.symm _ _ _ h.on) (Int.lt_of_lt_of_le o (d_le_L R))
    have e2 := T.dep _ _ _ (T.symm _ _ _ h'.on) (Int.lt_of_lt_of_le o' (d_le_L R'))
    unfold Root at b2
    unfold Tree.cut at b1
    omega
  rcases Int.le_total (L T Γ R) (L T Γ R') with le | le
  · exact key h h' le
  · exact (key h' h le).symm

theorem Step.on (h : Step T Γ z s n) : T.agree z (T.e n) (L T Γ n) := by
  obtain ⟨c, hc, a, _⟩ := h.leave.beyond
  exact down a hc

/-- The chain has one end. -/
theorem End.unique (W : Lag T Γ) (h : End T Γ z s b) (low : T.agree z (T.e s.line) (L T Γ s.line))
    (h' : End T Γ z s b') : b = b' := by
  induction h generalizing b' with
  | stop s no =>
    cases h' with
    | stop => rfl
    | go _ n st => exact absurd st (no n)
  | go s n st b e ih =>
    cases h' with
    | stop _ no => exact absurd st (no n)
    | go _ n' st' _ e' =>
      have := st.leave.unique W st'.leave low
      subst this
      exact ih st.on e'

/-- Neither end of a line follows the line backwards. -/
theorem not_back (l : N) : ¬ T.agree (T.e (T.rev l)) (T.e l) (T.cut l T.d) := by
  intro h
  have := (T.birth l _).mp (T.symm _ _ _ h)
  have := T.early l
  unfold Tree.cut at *
  omega

/-- The two ends of a line and their common part. -/
theorem common (l : N) : T.agree (T.e l) (T.e (T.rev l)) (T.b l) :=
  (T.birth l _).mpr (Int.le_refl _)

/-- The end of `l` leaves another line before the seventh lap of `l` ends. -/
theorem own_seven (ne : R ≠ l) (low : T.agree (T.e l) (T.e R) (L T Γ R)) :
    ¬ T.agree (T.e l) (T.e R) (T.cut l T.d) ∧ L T Γ R < T.cut l T.d := by
  have h1 : L T Γ R < T.cut l T.d := Int.lt_of_not_ge fun g =>
    ne (T.same (T.symm _ _ _ low) (d_le_L R) g)
  exact ⟨fun h => ne (T.same (T.symm _ _ _ h) (by have := d_le_L (T := T) (Γ := Γ) R; omega) (Int.le_refl _)), h1⟩

include W in
theorem own_low (ne : R ≠ l) (back : ¬ T.agree (T.e (T.rev l)) (T.e R) (L T Γ R)) :
    ¬ T.agree (T.e l) (T.e R) (H T Γ R) := by
  intro h
  have := W.high R l ne (T.symm _ _ _ h)
  exact back (swap (down (common l) this) (down h (L_le_H R)))

include W G in
/-- If only one end follows a line to the lowest gate, this end keeps the value it had before. -/
theorem lone (low : T.agree (T.e l) (T.e s.line) (L T Γ s.line)) (ne : s.line ≠ l)
    (back : ¬ T.agree (T.e (T.rev l)) (T.e s.line) (L T Γ s.line))
    (h : End T Γ (T.e l) s b) : b = s.flip := by
  have no := own_low W ne back
  have bl : T.agree (T.e l) (T.e s.line) (T.b l) := by
    apply down low
    apply Int.le_of_not_gt
    intro lt
    exact back (swap (down (common l) (by omega)) low)
  obtain ⟨o1, o2⟩ := own_seven ne low
  have lv : Leave T Γ (T.e l) s.line l := ⟨fun e => ne e.symm, bl, L T Γ l, Int.le_refl _, T.refl _ _,
    fun h => o1 (down h (d_le_L l))⟩
  by_cases bh : behind T Γ (T.e l) s
  · have st : Step T Γ (T.e l) s l := ⟨lv, no, fun _ => back, fun x => absurd bh x⟩
    cases h with
    | stop _ h => exact absurd st (h l)
    | go _ n st' _ e =>
      have := st'.leave.unique W lv low
      subst this
      have : End T Γ (T.e n) (adv T Γ (T.e n) s n) (Bool.xor (side T Γ (T.e n) (adv T Γ (T.e n) s n)) (adv T Γ (T.e n) s n).flip) :=
        .stop _ fun m st => st.free (T.refl _ _)
      rw [e.unique W (T.refl _ _) this]
      have a : side T Γ (T.e n) (adv T Γ (T.e n) s n) = true := side_iff.mpr (T.refl _ _)
      have a' : side T Γ (T.e n) s = true := side_iff.mpr bh
      simp only [a]
      simp [adv, a']
  · cases h with
    | stop _ h =>
      have : side T Γ (T.e l) s = false := by simpa [side] using bh
      simp [this]
    | go _ n st' _ e =>
      have := st'.leave.unique W lv low
      subst this
      exact absurd (down (st'.back.2 bh) (gate_ge G s)) back

include W in
/-- If one end goes on to `n`, then the other end leaves the line at the same place
and can only go on to `n`. -/
theorem partner (low : T.agree (T.e l) (T.e R) (L T Γ R)) (low' : T.agree (T.e (T.rev l)) (T.e R) (L T Γ R))
    (h : Leave T Γ (T.e l) R n) (h' : Leave T Γ (T.e (T.rev l)) R n') (ne : n ≠ l) (ne' : n' ≠ T.rev l) :
    n = n' := by
  obtain ⟨c, hc, a, _⟩ := h.beyond
  obtain ⟨c', hc', a', _⟩ := h'.beyond
  have a := down a hc
  have a' := down a' hc'
  have w := W.low n l ne (T.symm _ _ _ a)
  have w' := W.low n' (T.rev l) ne' (T.symm _ _ _ a')
  rw [T.b_rev] at w'
  have j : T.agree (T.e (T.rev l)) (T.e n) (T.cut n T.d) :=
    swap (down (common l) w) (down a (d_le_L n))
  have j' : T.agree (T.e l) (T.e n') (T.cut n' T.d) :=
    T.trans _ _ _ _ (down (common l) w') (down a' (d_le_L n'))
  apply Classical.byContradiction
  intro nn
  rcases Int.le_total (T.cut n T.d) (T.cut n' T.d) with le | le
  · by_cases x : T.cut n' T.d ≤ L T Γ n
    · exact nn (T.same (swap (down a x) j') le (Int.le_refl _))
    · have := W.low n n' nn (swap a (down j' (by show L T Γ n ≤ _; omega)))
      exact h.seven low (T.trans _ _ _ _ (down (common l) w) (down h'.born this))
  · by_cases x : T.cut n T.d ≤ L T Γ n'
    · exact nn (T.same (swap j (down a' x)) (Int.le_refl _) le)
    · have := W.low n' n (Ne.symm nn) (swap a' (down j (by show L T Γ n' ≤ _; omega)))
      exact h'.seven low' (swap (down (common l) w') (down h.born this))

/-- Two targets that agree to the lowest gate of the next line go on together. -/
theorem Leave.congr (h : Leave T Γ z R n) (low : T.agree z (T.e R) (L T Γ R)) (a : T.agree z u (L T Γ n)) :
    Leave T Γ u R n ∧ (¬ T.agree z (T.e R) (H T Γ R) → ¬ T.agree u (T.e R) (H T Γ R)) := by
  obtain ⟨c, hc, k, _⟩ := h.beyond
  have s := h.seven low
  have bn : T.b n ≤ L T Γ n := by
    have := T.early n; have := d_le_L (T := T) (Γ := Γ) n; unfold Tree.cut at *; omega
  refine ⟨⟨h.ne, swap (down a bn) h.born, L T Γ n, Int.le_refl _, swap a (down k hc), ?_⟩, ?_⟩
  · intro x
    exact s (down (T.trans _ _ _ _ a x) (d_le_L n))
  · intro no x
    rcases Int.le_total (H T Γ R) (L T Γ n) with le | le
    · exact no (T.trans _ _ _ _ (down a le) x)
    · exact s (down (T.trans _ _ _ _ a (down x le)) (d_le_L n))

include W G in
/-- **Both ends of a line end on the same side.** -/
theorem End.ends (h : End T Γ (T.e l) s b) (ne : s.line ≠ l) (ne' : s.line ≠ T.rev l)
    (low : T.agree (T.e l) (T.e s.line) (L T Γ s.line))
    (low' : T.agree (T.e (T.rev l)) (T.e s.line) (L T Γ s.line))
    (h' : End T Γ (T.e (T.rev l)) s b') : b = b' := by
  -- one end before the gate, the other one behind it
  have mixed : ∀ {l : N} {s : State N} {b b' : Bool}, End T Γ (T.e l) s b → End T Γ (T.e (T.rev l)) s b' →
      s.line ≠ l → s.line ≠ T.rev l → T.agree (T.e l) (T.e s.line) (L T Γ s.line) →
      T.agree (T.e (T.rev l)) (T.e s.line) (L T Γ s.line) →
      ¬ behind T Γ (T.e l) s → behind T Γ (T.e (T.rev l)) s → b = b' := by
    intro l s b b' h h' ne ne' low low' nb bh
    have bg : T.b l < gate T Γ s := by
      apply Int.lt_of_not_ge
      intro g
      exact nb (T.trans _ _ _ _ (down (common l) g) bh)
    have ag : T.agree (T.e l) (T.e s.line) (T.b l) :=
      T.trans _ _ _ _ (common l) (down bh (by omega))
    have lv : Leave T Γ (T.e l) s.line l := ⟨fun e => ne e.symm, ag, L T Γ l, Int.le_refl _, T.refl _ _,
      fun h => (own_seven ne low).1 (down h (d_le_L l))⟩
    have st : Step T Γ (T.e l) s l := ⟨lv, fun x => nb (down x (gate_le G s)), fun x => absurd x nb,
      fun _ => bh⟩
    have e1 : b = Bool.xor true s.flip := by
      cases h with
      | stop _ h => exact absurd st (h l)
      | go _ n st' _ e =>
        have := st'.leave.unique W lv low
        subst this
        have : End T Γ (T.e n) (adv T Γ (T.e n) s n)
            (Bool.xor (side T Γ (T.e n) (adv T Γ (T.e n) s n)) (adv T Γ (T.e n) s n).flip) :=
          .stop _ fun m st => st.free (T.refl _ _)
        rw [e.unique W (T.refl _ _) this]
        have a : side T Γ (T.e n) (adv T Γ (T.e n) s n) = true := side_iff.mpr (T.refl _ _)
        have a' : side T Γ (T.e n) s = false := by simpa [side] using nb
        simp only [a]
        simp [adv, a']
    have e2 : b' = Bool.xor true s.flip := by
      cases h' with
      | stop _ h => rw [side_iff.mpr bh]
      | go _ n st' _ e =>
        exfalso
        have lv' : Leave T Γ (T.e (T.rev l)) s.line (T.rev l) := by
          refine ⟨fun e => ne' e.symm, ?_, max (H T Γ s.line) (L T Γ (T.rev l)), by omega, T.refl _ _,
            fun h => st'.free (down h (by omega))⟩
          rw [T.b_rev]; exact down bh (by omega)
        have := st'.leave.unique W lv' low'
        subst this
        have := st'.back.1 bh
        rw [T.rev_rev] at this
        exact this low
    rw [e1, e2]
  -- one end goes on to a line which the other end does not follow
  have rest : ∀ {l : N} {s : State N} {b b' : Bool}, End T Γ (T.e l) s b → End T Γ (T.e (T.rev l)) s b' →
      s.line ≠ l → s.line ≠ T.rev l → T.agree (T.e l) (T.e s.line) (L T Γ s.line) →
      T.agree (T.e (T.rev l)) (T.e s.line) (L T Γ s.line) →
      (behind T Γ (T.e l) s ↔ behind T Γ (T.e (T.rev l)) s) → ∀ n, Step T Γ (T.e l) s n →
      n ≠ l ∧ (T.agree (T.e (T.rev l)) (T.e n) (L T Γ n) → Step T Γ (T.e (T.rev l)) s n ∧ n ≠ T.rev l ∧
        adv T Γ (T.e l) s n = adv T Γ (T.e (T.rev l)) s n) ∧
      (¬ T.agree (T.e (T.rev l)) (T.e n) (L T Γ n) → b = b') := by
    intro l s b b' h h' ne ne' low low' sb n st
    have nl : n ≠ l := by
      intro e; subst e
      by_cases bh : behind T Γ (T.e n) s
      · exact st.back.1 bh low'
      · exact bh (sb.mpr (st.back.2 bh))
    refine ⟨nl, fun on => ?_, fun off => ?_⟩
    · have c := st.leave.congr low (T.trans _ _ _ _ st.on (T.symm _ _ _ on))
      refine ⟨⟨c.1, c.2 st.free, by rw [← sb]; exact st.back⟩, ?_, ?_⟩
      · intro e; subst e
        exact not_back _ (by rw [T.rev_rev]; exact down st.on (d_le_L _))
      · simp only [adv, side_eq sb]
    · -- the first end
      have e1 : b = Bool.xor (side T Γ (T.e l) s) s.flip := by
        cases h with
        | stop _ h => rfl
        | go _ n' st' _ e =>
          have := st'.leave.unique W st.leave low
          subst this
          rw [lone W G st.on nl off e]
          simp [adv, Bool.xor_comm]
      have e2 : b' = Bool.xor (side T Γ (T.e (T.rev l)) s) s.flip := by
        cases h' with
        | stop _ h => rfl
        | go _ n' st' _ e =>
          exfalso
          have ne2 : n' ≠ T.rev l := by
            intro e; subst e
            by_cases bh : behind T Γ (T.e (T.rev l)) s
            · have := st'.back.1 bh; rw [T.rev_rev] at this; exact this low
            · have := st'.back.2 bh; rw [T.rev_rev] at this; exact bh (sb.mp this)
          have := partner W low low' st.leave st'.leave nl ne2
          subst this
          exact off st'.on
      rw [e1, e2, side_eq sb]
  generalize hz : T.e l = z at h low
  induction h generalizing b' with
  | stop s no =>
    subst hz
    by_cases sb : behind T Γ (T.e l) s ↔ behind T Γ (T.e (T.rev l)) s
    · cases h' with
      | stop _ h => rw [side_eq sb]
      | go _ n st _ e =>
        have r := rest (l := T.rev l) (b := b') (.go _ n st _ e) (by rw [T.rev_rev]; exact .stop _ no) ne'
          (by rw [T.rev_rev]; exact ne) low' (by rw [T.rev_rev]; exact low) (by rw [T.rev_rev]; exact sb.symm) n st
        rw [T.rev_rev] at r
        by_cases on : T.agree (T.e l) (T.e n) (L T Γ n)
        · exact absurd (r.2.1 on).1 (no n)
        · exact (r.2.2 on).symm
    · by_cases bh : behind T Γ (T.e l) s
      · have nb : ¬ behind T Γ (T.e (T.rev l)) s := fun x => sb ⟨fun _ => x, fun _ => bh⟩
        exact (mixed h' (by rw [T.rev_rev]; exact .stop _ no) ne' (by rw [T.rev_rev]; exact ne) low'
          (by rw [T.rev_rev]; exact low) nb (by rw [T.rev_rev]; exact bh)).symm
      · have b2 : behind T Γ (T.e (T.rev l)) s := by
          apply Classical.byContradiction
          intro x; exact sb ⟨fun y => absurd y bh, fun y => absurd y x⟩
        exact mixed (.stop _ no) h' ne ne' low low' bh b2
  | go s n st b e ih =>
    subst hz
    by_cases sb : behind T Γ (T.e l) s ↔ behind T Γ (T.e (T.rev l)) s
    · have r := rest (.go _ n st _ e) h' ne ne' low low' sb n st
      by_cases on : T.agree (T.e (T.rev l)) (T.e n) (L T Γ n)
      · obtain ⟨st2, n2, ea⟩ := r.2.1 on
        cases h' with
        | stop _ no => exact absurd st2 (no n)
        | go _ n' st' _ e' =>
          have := st'.leave.unique W st2.leave low'
          subst this
          exact ih r.1 n2 on (by rw [ea]; exact e') st.on
      · exact r.2.2 on
    · by_cases bh : behind T Γ (T.e l) s
      · have nb : ¬ behind T Γ (T.e (T.rev l)) s := fun x => sb ⟨fun _ => x, fun _ => bh⟩
        exact (mixed h' (by rw [T.rev_rev]; exact .go _ n st _ e) ne' (by rw [T.rev_rev]; exact ne) low'
          (by rw [T.rev_rev]; exact low) nb (by rw [T.rev_rev]; exact bh)).symm
      · have b2 : behind T Γ (T.e (T.rev l)) s := by
          apply Classical.byContradiction
          intro x; exact sb ⟨fun y => absurd y bh, fun y => absurd y x⟩
        exact mixed (.go _ n st _ e) h' ne ne' low low' bh b2

/-- The chain of the end of a line stops. -/
theorem End.exists (T : Tree N Z) (Γ : Law) [Fits T Γ] (l : N) : ∀ (s : State N), T.agree (T.e l) (T.e s.line) (L T Γ s.line) →
    ∃ b, End T Γ (T.e l) s b := by
  intro s
  obtain ⟨k, hk⟩ : ∃ k, k = (T.cut l T.d - L T Γ s.line).toNat := ⟨_, rfl⟩
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    intro low
    by_cases ex : ∃ n, Step T Γ (T.e l) s n
    · obtain ⟨n, st⟩ := ex
      by_cases nl : n = l
      · subst nl
        exact ⟨_, .go _ n st _ (.stop _ fun m st => st.free (T.refl _ _))⟩
      · have h1 := (own_seven nl st.on).2
        have h2 : L T Γ s.line < T.cut n T.d := Int.lt_of_not_ge fun g => st.leave.seven low (down low g)
        have h3 := d_le_L (T := T) (Γ := Γ) n
        obtain ⟨b, e⟩ := ih (T.cut l T.d - L T Γ n).toNat (by omega) (adv T Γ (T.e l) s n) rfl st.on
        exact ⟨b, .go _ n st _ e⟩
    · exact ⟨_, .stop _ fun n st => ex ⟨n, st⟩⟩

end Gates
