import InfiniteBurnside.Odd.Gates.RuleD
import InfiniteBurnside.Odd.Frame.SafeCut

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The laws of the gate rule, with variable numbers -/

namespace Gates
open Clock
variable {N Z : Type} {T : Tree N Z} {Γ : Law} [Fits T Γ] (W : Lag T Γ) (G : Range T Γ)
  {z u y : Z} {R R' n n' l : N} {s : State N} {b b' : Bool} {c t m : Int} {φ : Int → Int}

/-- Two targets with the same next lines and the same sides end alike. -/
theorem End.move (P : State N → Prop)
    (hs : ∀ s, P s → (behind T Γ z s ↔ behind T Γ u s) ∧
      ∀ n, (Step T Γ z s n ↔ Step T Γ u s n) ∧ (Step T Γ z s n → P (adv T Γ z s n)))
    (h : End T Γ z s b) (p : P s) : End T Γ u s b := by
  induction h with
  | stop s no =>
    rw [side_eq (hs s p).1]
    exact .stop _ fun n st => no n (((hs s p).2 n).1.mpr st)
  | go s n st b e ih =>
    have q := (hs s p).2 n
    refine .go _ n (q.1.mp st) _ ?_
    have : adv T Γ u s n = adv T Γ z s n := by unfold adv; rw [side_eq (hs s p).1]
    rw [this]
    exact ih (q.2 st)

theorem Starts.dep (h : Starts T Γ z R) : T.D z = T.D (T.e R) :=
  T.dep _ _ _ (T.symm _ _ _ h.on) (Int.lt_of_lt_of_le (T.off R) (d_le_L R))

include W in
theorem value_high (h : High T Γ z R) :
    value T Γ φ z = max (φ (T.D (T.e R))) (φ (T.D (T.e (T.rev R)))) := by
  have ex : ∃ R, High T Γ z R := ⟨R, h⟩
  unfold value
  rw [dif_pos ex, ex.choose_spec.1.unique W h.1]

theorem value_low (h : ¬ ∃ R, High T Γ z R) : value T Γ φ z = φ (T.D z) := by
  unfold value; rw [dif_neg h]

include W in
/-- Targets that end alike from the same root line have the same value. -/
theorem value_same (hD : T.D z = T.D u) (h : ∀ R, High T Γ z R ↔ High T Γ u R) :
    value T Γ φ z = value T Γ φ u := by
  by_cases ex : ∃ R, High T Γ z R
  · obtain ⟨R, r⟩ := ex
    rw [value_high W r, value_high W ((h R).mp r)]
  · rw [value_low ex, value_low (fun ⟨R, r⟩ => ex ⟨R, (h R).mpr r⟩), hD]

theorem root_end (r : Root T l) : High T Γ (T.e l) l := by
  refine ⟨⟨r, T.refl _ _⟩, ?_⟩
  have : End T Γ (T.e l) (init l) (Bool.xor (side T Γ (T.e l) (init l)) (init l).flip) :=
    .stop _ fun m st => st.free (T.refl _ _)
  have a : side T Γ (T.e l) (init l) = true := side_iff.mpr (T.refl _ _)
  rw [a] at this
  exact this

theorem not_root (r : ¬ Root T l) : T.D (T.e (T.rev l)) = T.D (T.e l) :=
  T.dep _ _ _ (common l) (Int.lt_of_not_ge r)

include W G in
theorem high_rev (r : ¬ Root T l) (h : High T Γ (T.e l) R) : High T Γ (T.e (T.rev l)) R := by
  have r' : ¬ Root T (T.rev l) := fun x => r (by have := x.rev; rwa [T.rev_rev] at this)
  have ne : R ≠ l := fun e => r (e ▸ h.1.root)
  have ne' : R ≠ T.rev l := fun e => r' (e ▸ h.1.root)
  by_cases on : T.agree (T.e (T.rev l)) (T.e R) (L T Γ R)
  · refine ⟨⟨h.1.root, on⟩, ?_⟩
    obtain ⟨b, e⟩ := End.exists T Γ (T.rev l) (init R) on
    have := h.2.ends W G ne ne' h.1.on on e
    rw [this]; exact e
  · have := lone W G (s := init R) h.1.on ne on h.2
    exact absurd this (by simp [init])

include W G in
/-- **The two ends of a line have one value.** -/
theorem value_ends (l : N) : value T Γ φ (T.e (T.rev l)) = value T Γ φ (T.e l) := by
  by_cases r : Root T l
  · rw [value_high W (root_end r), value_high W (root_end r.rev), T.rev_rev, Int.max_comm]
  · have r' : ¬ Root T (T.rev l) := fun x => r (by have := x.rev; rwa [T.rev_rev] at this)
    apply value_same W (not_root r)
    intro R
    refine ⟨fun h => ?_, high_rev W G r⟩
    have := high_rev W G r' h
    rwa [T.rev_rev] at this

theorem same_exit (no : ¬ T.agree z (T.e R) t) (a : T.agree z u t) (c : Int) :
    T.agree z (T.e R) c ↔ T.agree u (T.e R) c := by
  have no' : ¬ T.agree u (T.e R) t := fun h => no (T.trans _ _ _ _ a h)
  by_cases le : c ≤ t
  · exact ⟨fun h => swap (down a le) h, fun h => T.trans _ _ _ _ (down a le) h⟩
  · exact ⟨fun h => absurd (down h (by omega)) no, fun h => absurd (down h (by omega)) no'⟩

/-- A step that only depends on what is visible before `t`. -/
theorem Step.congr (st : Step T Γ z s n) (no : ¬ T.agree z (T.e s.line) t) (a : T.agree z u t)
    (low : T.agree z (T.e s.line) (L T Γ s.line)) (le : L T Γ n ≤ t) : Step T Γ u s n := by
  have ex := same_exit no a
  have := st.leave.congr low (down a le)
  refine ⟨this.1, this.2 st.free, ?_⟩
  have e : behind T Γ u s ↔ behind T Γ z s := (ex _).symm
  rw [e]; exact st.back

include W G in
/-- **A target that follows a line to the highest gate has the value of this line.** -/
theorem value_freeze (h : T.agree z (T.e l) (H T Γ l)) : value T Γ φ z = value T Γ φ (T.e l) := by
  have hd : T.cut l T.d ≤ H T Γ l := by
    have := d_le_L (T := T) (Γ := Γ) l; have := L_le_H (T := T) (Γ := Γ) l; omega
  have D : T.D z = T.D (T.e l) :=
    T.dep _ _ _ (T.symm _ _ _ h) (Int.lt_of_lt_of_le (T.off l) hd)
  -- the two targets behave alike at every line which both follow
  have key : ∀ s : State N, T.agree (T.e l) (T.e s.line) (L T Γ s.line) →
      (behind T Γ (T.e l) s ↔ behind T Γ z s) ∧
      ∀ n, (Step T Γ (T.e l) s n ↔ Step T Γ z s n) ∧
        (Step T Γ (T.e l) s n → T.agree (T.e l) (T.e n) (L T Γ n)) := by
    intro s low
    by_cases e : s.line = l
    · subst e
      refine ⟨⟨fun _ => down h (gate_le G s), fun _ => T.refl _ _⟩, fun n => ⟨⟨fun st => ?_, fun st => ?_⟩, Step.on⟩⟩
      · exact absurd (T.refl _ _) st.free
      · exact absurd h st.free
    have o := own_seven e low
    have no : ¬ T.agree (T.e l) (T.e s.line) (H T Γ l) := fun x => o.1 (down x hd)
    have h' := T.symm _ _ _ h
    have lowz : T.agree z (T.e s.line) (L T Γ s.line) := swap (down h' (by omega)) low
    have noz : ¬ T.agree z (T.e s.line) (H T Γ l) := fun x => no (T.trans _ _ _ _ h' x)
    refine ⟨same_exit no h' _, fun n => ⟨⟨fun st => ?_, fun st => ?_⟩, Step.on⟩⟩
    · refine st.congr no h' low ?_
      by_cases x : n = l
      · subst x; exact L_le_H n
      · have := (own_seven x st.on).2; omega
    · by_cases le : L T Γ n ≤ H T Γ l
      · exact st.congr noz h lowz le
      · exfalso
        by_cases x : l = n
        · subst x; exact le (L_le_H l)
        have ag : T.agree (T.e l) (T.e n) (H T Γ l) := swap h (down st.on (by omega))
        have := W.high l n x ag
        have bd := down st.leave.born this
        exact o.1 (T.trans _ _ _ _ (down h' hd) (down bd (d_le_L l)))
  apply value_same W D
  intro R
  have on : ∀ {R}, Starts T Γ z R → Starts T Γ (T.e l) R := by
    intro R st
    refine ⟨st.root, ?_⟩
    by_cases le : L T Γ R ≤ H T Γ l
    · exact swap (down h le) st.on
    · exfalso
      by_cases x : l = R
      · subst x; exact le (L_le_H l)
      have ag : T.agree (T.e l) (T.e R) (H T Γ l) := swap h (down st.on (by omega))
      have := W.high l R x ag
      have r := st.root
      unfold Root at r
      have o := T.off l
      have : T.cut l T.d ≤ L T Γ l := d_le_L (T := T) (Γ := Γ) l
      have := st.dep
      unfold Tree.cut at *
      omega
  constructor
  · rintro ⟨st, e⟩
    exact ⟨on st, e.move (fun s => T.agree (T.e l) (T.e s.line) (L T Γ s.line))
      (fun s p => ⟨(key s p).1.symm, fun n => ⟨((key s p).2 n).1.symm,
        fun x => ((key s p).2 n).2 (((key s p).2 n).1.mpr x)⟩⟩) (on st).on⟩
  · rintro ⟨st, e⟩
    refine ⟨⟨st.root, ?_⟩, e.move (fun s => T.agree (T.e l) (T.e s.line) (L T Γ s.line)) key st.on⟩
    by_cases x : R = l
    · subst x; exact down h (L_le_H R)
    · have := (own_seven x st.on).2
      exact swap (T.symm _ _ _ (down h (by omega))) st.on

/-- A value other than the departure comes from a root line. -/
theorem value_trace (z : Z) : value T Γ φ z = φ (T.D z) ∨ ∃ n, High T Γ z n := by
  by_cases ex : ∃ R, High T Γ z R
  · exact .inr ex
  · exact .inl (value_low ex)

/-- Laps of a line followed after the lowest gate and before `t` end at `m`. -/
def Before (T : Tree N Z) (Γ : Law) (z : Z) (t m : Int) : Prop :=
  ∀ n k, L T Γ n ≤ k → k < t → T.agree z (T.e n) k → k ≤ m

/-- `z` follows `n` to the highest gate, or a line whose back end does. -/
def TwoGates (T : Tree N Z) (Γ : Law) (n : N) (z : Z) : Prop :=
  T.agree z (T.e n) (H T Γ n) ∨
  ∃ m, m ≠ n ∧ L T Γ n ≤ T.b m ∧ T.b m < H T Γ n ∧ T.agree (T.e (T.rev m)) (T.e n) (H T Γ n) ∧ T.agree z (T.e m) (L T Γ m)

/-- Two targets agree up to `t`, and one ends on the far side while the other does not.
Then some line runs through `t` and was born no later than the last exit before `t`. -/
theorem End.split (a : T.agree z u t) (h : End T Γ z s true) (h' : ¬ End T Γ u s true)
    (low : T.agree z (T.e s.line) (L T Γ s.line)) (lt : L T Γ s.line ≤ t)
    (born : T.b s.line ≤ m) (bound : Before T Γ z t m) :
    ∃ n, T.agree z (T.e n) t ∧ T.b n ≤ m := by
  generalize hb : true = b at h
  induction h with
  | stop s no =>
    by_cases on : T.agree z (T.e s.line) t
    · exact ⟨_, on, born⟩
    have ex := same_exit on a
    have lowu : T.agree u (T.e s.line) (L T Γ s.line) := (ex _).mp low
    by_cases go : ∃ n, Step T Γ u s n
    · obtain ⟨n, st⟩ := go
      by_cases le : L T Γ n ≤ t
      · have := st.congr (fun x => on (T.trans _ _ _ _ a x)) (T.symm _ _ _ a) lowu le
        exact absurd this (no n)
      · refine ⟨n, T.trans _ _ _ _ a (down st.on (by omega)), ?_⟩
        have bz := (ex _).mpr st.leave.born
        by_cases x : L T Γ s.line ≤ T.b n
        · refine bound s.line _ x ?_ bz
          exact Int.lt_of_not_ge fun g => on (down bz g)
        · have lt' : L T Γ s.line < t := Int.lt_of_not_ge fun g => on (down low g)
          have : L T Γ s.line ≤ m := bound s.line _ (Int.le_refl _) lt' low
          omega
    · exfalso
      apply h'
      rw [hb, side_eq (ex _)]
      exact .stop _ fun n st => go ⟨n, st⟩
  | go s n st b e ih =>
    by_cases on : T.agree z (T.e s.line) t
    · exact ⟨_, on, born⟩
    have ex := same_exit on a
    have bn : T.b n ≤ m := by
      have bz := st.leave.born
      by_cases x : L T Γ s.line ≤ T.b n
      · refine bound s.line _ x ?_ bz
        exact Int.lt_of_not_ge fun g => on (down bz g)
      · have lt' : L T Γ s.line < t := Int.lt_of_not_ge fun g => on (down low g)
        have : L T Γ s.line ≤ m := bound s.line _ (Int.le_refl _) lt' low
        omega
    by_cases le : L T Γ n ≤ t
    · have stu := st.congr on a low le
      refine ih ?_ st.on le bn hb
      intro e'
      apply h'
      refine .go _ n stu _ ?_
      have : adv T Γ u s n = adv T Γ z s n := by unfold adv; rw [side_eq (ex _)]
      rw [this]; exact e'
    · exact ⟨n, down st.on (by omega), bn⟩

include W in
/-- **Different readings of two targets that agree up to `t` leave a line across `t`.** -/
theorem value_birth (a : T.agree z u t) (d : T.D z < t) (ne : value T Γ φ z ≠ value T Γ φ u)
    (early : T.D z ≤ m) (bound : Before T Γ z t m) : ∃ n, T.agree z (T.e n) t ∧ T.b n ≤ m := by
  have D : T.D u = T.D z := T.dep _ _ _ a d
  have go : ∀ {z u R}, T.agree z u t → T.D z ≤ m → Before T Γ z t m → High T Γ z R → ¬ High T Γ u R →
      ∃ n, T.agree z (T.e n) t ∧ T.b n ≤ m := by
    intro z u R a early bound h h'
    have br : T.b R ≤ m := by have := h.1.root; have := h.1.dep; unfold Root at *; omega
    by_cases le : L T Γ R ≤ t
    · have su : Starts T Γ u R := ⟨h.1.root, swap (down a le) h.1.on⟩
      exact h.2.split a (fun e => h' ⟨su, e⟩) h.1.on le br bound
    · exact ⟨R, down h.1.on (by omega), br⟩
  have : ∃ R, ¬ (High T Γ z R ↔ High T Γ u R) := by
    apply Classical.byContradiction
    intro no
    exact ne (value_same W D.symm fun R => Classical.byContradiction fun x => no ⟨R, x⟩)
  obtain ⟨R, hR⟩ := this
  by_cases h : High T Γ z R
  · exact go a early bound h fun h' => hR ⟨fun _ => h', fun _ => h⟩
  · have h' : High T Γ u R := Classical.byContradiction fun x => hR ⟨fun y => absurd y h, fun y => absurd y x⟩
    obtain ⟨n, h1, h2⟩ := go (T.symm _ _ _ a) (by omega)
      (fun n k h1 h2 h3 => bound n k h1 h2 (T.trans _ _ _ _ (down a (by omega)) h3)) h' h
    exact ⟨n, T.trans _ _ _ _ a h1, h2⟩

/-- **The first gate is the highest one.** -/
theorem value_gate (first : ∀ p, Γ.g [] p = Γ.hi) (ne : value T Γ φ z ≠ φ (T.D z)) :
    ∃ v, Root T v ∧ TwoGates T Γ v z := by
  rcases value_trace (T := T) (Γ := Γ) (φ := φ) z with h | ⟨v, st, e⟩
  · exact absurd h ne
  refine ⟨v, st.root, ?_⟩
  have g : gate T Γ (init v) = H T Γ v := by unfold gate; rw [show (init v).past = [] from rfl, first]; rfl
  by_cases bh : behind T Γ z (init v)
  · left; unfold behind at bh; rw [g] at bh; exact bh
  right
  generalize hb : true = b at e
  cases e with
  | stop _ no =>
    have : side T Γ z (init v) = false := by simpa [side] using bh
    rw [this] at hb; simp [init] at hb
  | go _ n s _ e =>
    obtain ⟨c, hc, a, off⟩ := s.leave.beyond
    have back := s.back.2 bh
    rw [g] at back
    refine ⟨n, s.leave.ne, ?_, ?_, back, s.on⟩
    · apply Int.le_of_not_gt
      intro lt
      have lt : T.b n < L T Γ v := lt
      have low := st.on
      have lc : L T Γ v < c := Int.lt_of_not_ge fun g => off (down low g)
      have ag : T.agree (T.e n) (T.e (T.rev n)) (L T Γ v) :=
        swap (down a (by omega)) (T.trans _ _ _ _ low (T.symm _ _ _ (down back (L_le_H v))))
      have := (T.birth n _).mp ag
      omega
    · exact Int.lt_of_not_ge fun g => s.free (down s.leave.born g)

end Gates

namespace Clock.Match
open Gates
variable {N Z N' Z' : Type} {T : Tree N Z} {T' : Tree N' Z'} {sh : Int}
    (F : Match T T' sh) {Γ : Law}

/-- Corresponding states. -/
structure Rel (s : State N) (s' : State N') : Prop where
  line : F.rel s.line s'.line
  past : s'.past = s.past
  flip : s'.flip = s.flip

theorem L_eq {n n'} (h : F.rel n n') : Gates.L T' Γ n' = Gates.L T Γ n - sh := F.cut h _
theorem H_eq {n n'} (h : F.rel n n') : Gates.H T' Γ n' = Gates.H T Γ n - sh := F.cut h _

variable {z : Z} {z' : Z'} {s : State N} {s' : State N'} {n : N} {n' : N'}

theorem gate_eq (r : F.Rel s s') : gate T' Γ s' = gate T Γ s - sh := by
  unfold gate; rw [r.past, F.p r.line]; exact F.cut r.line _

theorem behind_iff (h : F.relZ z z') (r : F.Rel s s') : behind T' Γ z' s' ↔ behind T Γ z s := by
  unfold behind; rw [F.gate_eq r]; exact F.agree' h (F.e r.line) _

theorem ne_of {a b : N} {a' b' : N'} (h : F.rel a a') (h' : F.rel b b')
    (z : Z) (c : Int) (hc : T.agree z (T.e a) c) (no : ¬ T.agree z (T.e b) c) (zz : F.relZ z z') : a' ≠ b' := by
  intro e; subst e
  exact no ((F.agree' zz (F.e h') c).mp ((F.agree' zz (F.e h) c).mpr hc))

theorem step (h : F.relZ z z') (r : F.Rel s s') (hn : F.rel n n') (st : Step T Γ z s n) :
    Step T' Γ z' s' n' := by
  obtain ⟨c, hc, a, off⟩ := st.leave.beyond
  refine ⟨⟨F.ne_of hn r.line z c a off h, ?_, c - sh, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [F.b hn]; exact (F.agree' h (F.e r.line) _).mpr st.leave.born
  · rw [F.L_eq hn]; omega
  · exact (F.agree' h (F.e hn) _).mpr a
  · exact fun x => off ((F.agree' h (F.e r.line) _).mp x)
  · rw [F.H_eq r.line]; exact fun x => st.free ((F.agree' h (F.e r.line) _).mp x)
  · intro x
    have := st.back.1 ((F.behind_iff h r).mp x)
    rw [F.L_eq r.line]
    exact fun y => this ((F.agree' (F.e (F.rev hn)) (F.e r.line) _).mp y)
  · intro x
    have := st.back.2 (fun y => x ((F.behind_iff h r).mpr y))
    rw [F.gate_eq r]
    exact (F.agree' (F.e (F.rev hn)) (F.e r.line) _).mpr this

theorem adv_rel (h : F.relZ z z') (r : F.Rel s s') (hn : F.rel n n') :
    F.Rel (adv T Γ z s n) (adv T' Γ z' s' n') := by
  refine ⟨hn, ?_, ?_⟩
  · simp only [adv, F.p r.line, r.past]
  · have : side T' Γ z' s' = side T Γ z s := by simp [side, F.behind_iff h r]
    simp only [adv, this, r.flip]

theorem fin {b : Bool} (h : F.relZ z z') (e : End T Γ z s b) : ∀ {s'}, F.Rel s s' → End T' Γ z' s' b := by
  induction e with
  | stop s no =>
    intro s' r
    have : side T' Γ z' s' = side T Γ z s := by simp [side, F.behind_iff h r]
    rw [← this, ← r.flip]
    refine .stop _ fun n' st => ?_
    obtain ⟨n, hn⟩ := F.right n'
    exact no n (F.opposite.step (z := z') (z' := z) h ⟨r.line, r.past.symm, r.flip.symm⟩ hn st)
  | go s n st b e ih =>
    intro s' r
    obtain ⟨n', hn⟩ := F.left n
    exact .go _ n' (F.step h r hn st) _ (ih (F.adv_rel h r hn))

theorem high {R : N} {R' : N'} (h : F.relZ z z') (hR : F.rel R R') (e : High T Γ z R) : High T' Γ z' R' := by
  refine ⟨⟨?_, ?_⟩, F.fin h e.2 ⟨hR, rfl, rfl⟩⟩
  · have := e.1.root
    unfold Root at *
    rw [F.b hR, F.D (F.e hR)]; omega
  · rw [F.L_eq hR]; exact (F.agree' h (F.e hR) _).mpr e.1.on

/-- The rule moves along with the group. -/
theorem gate_price [Fits T Γ] [Fits T' Γ] (W : Lag T Γ) (W' : Lag T' Γ) {φ φ' : Int → Int} {κ : Int}
    (hφ : ∀ x, φ' (x - sh) = φ x + κ) (h : F.relZ z z') :
    Gates.value T' Γ φ' z' = Gates.value T Γ φ z + κ := by
  by_cases ex : ∃ R, High T Γ z R
  · obtain ⟨R, e⟩ := ex
    obtain ⟨R', hR⟩ := F.left R
    rw [value_high W e, value_high W' (F.high h hR e), F.D (F.e hR), F.D (F.e (F.rev hR)), hφ, hφ]
    omega
  · have ex' : ¬ ∃ R, High T' Γ z' R := by
      rintro ⟨R', e⟩
      obtain ⟨R, hR⟩ := F.right R'
      exact ex ⟨R, F.opposite.high (z := z') (z' := z) h hR e⟩
    rw [value_low ex, value_low ex', F.D h, hφ]

end Clock.Match
