import InfiniteBurnside.Odd.Gates.LawsD
import InfiniteBurnside.Odd.Gates.WordD

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The count of the lines with the largest period, with variable numbers -/

namespace Gates
open Clock

/-- Earlier lines with the period `p`, counted after the last one with a larger period. -/
def cnt : List Int → Int → Nat
  | [], _ => 0
  | q :: l, p => if p < q then 0 else if q = p then cnt l p + 1 else cnt l p

theorem cnt_step {q p : Int} (h : q ≤ p) (l : List Int) :
    cnt (q :: l) p = cnt l p + if q = p then 1 else 0 := by
  have : ¬ p < q := by omega
  by_cases e : q = p <;> simp [cnt, this, e]

/-- Three gates `lo < mid < hi` in the order of the amended word: hi, lo, mid, hi, mid, lo, … -/
def three (w lo mid hi : Int) : Law where
  w := w
  lo := lo
  hi := hi
  g l p := if ThreeGates.amended (cnt l p) = 19 then lo else if ThreeGates.amended (cnt l p) = 25 then mid else hi

theorem amended_allowed (i : Nat) : ThreeGates.amended i = 19 ∨ ThreeGates.amended i = 25 ∨ ThreeGates.amended i = 31 := by
  unfold ThreeGates.amended
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem three_first {w lo mid hi : Int} (p : Int) : (three w lo mid hi).g [] p = (three w lo mid hi).hi := by
  have : ThreeGates.amended (cnt [] p) = 31 := ThreeGates.start
  simp [three, this]

theorem three_range {N Z : Type} (T : Tree N Z) {w lo mid hi : Int} (h1 : lo ≤ mid) (h2 : mid ≤ hi) : Range T (three w lo mid hi) := by
  intro l p
  unfold three
  rcases amended_allowed (cnt l p) with e | e | e <;> simp [e] <;> omega

/-- A period of a sequence cannot show the same gates twice. -/
theorem core (q : Nat) (P : Nat → Prop) (c : Nat → Nat)
    (ex : ∃ i, i < q ∧ P i) (per : ∀ i, i < q → (P (i + q) ↔ P i))
    (up : ∀ i, i < 2 * q → P i → c (i + 1) = c i + 1)
    (stay : ∀ i, i < 2 * q → ¬ P i → c (i + 1) = c i)
    (eq : ∀ i, i < q → P i → ThreeGates.amended (c i) = ThreeGates.amended (c (i + q))) : False := by
  have mono : ∀ i, i ≤ 2 * q → c 0 ≤ c i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.le_refl _
    | succ i ih =>
      intro h
      have := ih (by omega)
      by_cases p : P i
      · have := up i (by omega) p; omega
      · have := stay i (by omega) p; omega
  have move : ∀ i, i ≤ q → c (i + q) = c i + (c q - c 0) := by
    intro i
    induction i with
    | zero => intro _; have := mono q (by omega); rw [Nat.zero_add]; omega
    | succ i ih =>
      intro h
      have r := ih (by omega)
      have e : i + 1 + q = i + q + 1 := by omega
      rw [e]
      by_cases p : P i
      · rw [up i (by omega) p, up (i + q) (by omega) ((per i (by omega)).mpr p)]; omega
      · rw [stay i (by omega) p, stay (i + q) (by omega) (fun x => p ((per i (by omega)).mp x))]; omega
  have hit : ∀ m, m ≤ q → ∀ j, c 0 + j < c m → ∃ i, i < m ∧ P i ∧ c i = c 0 + j := by
    intro m
    induction m with
    | zero => intro _ j h; omega
    | succ m ih =>
      intro hm j h
      by_cases p : P m
      · have u := up m (by omega) p
        by_cases e : c m = c 0 + j
        · exact ⟨m, by omega, p, e⟩
        · obtain ⟨i, a, b⟩ := ih (by omega) j (by omega)
          exact ⟨i, by omega, b⟩
      · have u := stay m (by omega) p
        obtain ⟨i, a, b⟩ := ih (by omega) j (by omega)
        exact ⟨i, by omega, b⟩
  have grow : ∀ m, m ≤ 2 * q → ∀ i, i < m → P i → c 0 < c m := by
    intro m
    induction m with
    | zero => intro _ i h; omega
    | succ m ih =>
      intro hm i hi p
      have m0 := mono m (by omega)
      by_cases pm : P m
      · have := up m (by omega) pm; omega
      · have e := stay m (by omega) pm
        by_cases x : i = m
        · subst x; exact absurd p pm
        · have := ih (by omega) i (by omega) p; omega
  obtain ⟨i₀, i1, p₀⟩ := ex
  have pos := grow q (by omega) i₀ i1 p₀
  apply ThreeGates.amended_free (c 0) (c q - c 0) (by omega)
  intro j hj
  obtain ⟨i, a, p, e⟩ := hit q (Nat.le_refl _) j (by omega)
  have := eq i a p
  rwa [move i (by omega), e] at this

variable {N Z : Type} {T : Tree N Z} {Γ : Law} [Fits T Γ] (W : Lag T Γ) (G : Range T Γ)
  {z u y : Z} {R n n' K l : N} {s : State N} {b b' : Bool} {c t m : Int} {φ : Int → Int}

/-- The chain of a target, as a sequence. -/
structure Chain (T : Tree N Z) (Γ : Law) (z : Z) (k : Nat) (f : Nat → State N) : Prop where
  root : Starts T Γ z (f 0).line
  first : f 0 = init (f 0).line
  step : ∀ i, i < k → Step T Γ z (f i) (f (i + 1)).line
  next : ∀ i, i < k → f (i + 1) = adv T Γ z (f i) (f (i + 1)).line

namespace Chain
variable {k : Nat} {f : Nat → State N}

theorem on (C : Chain T Γ z k f) {i : Nat} (hi : i ≤ k) : T.agree z (T.e (f i).line) (L T Γ (f i).line) := by
  cases i with
  | zero => exact C.root.on
  | succ i => exact (C.step i (by omega)).on

theorem rise (C : Chain T Γ z k f) {i : Nat} (hi : i < k) : L T Γ (f i).line < T.cut (f (i + 1)).line T.d :=
  Int.lt_of_not_ge fun g => (C.step i hi).leave.seven (C.on (by omega)) (down (C.on (by omega)) g)

theorem mono (C : Chain T Γ z k f) {i j : Nat} (h : i < j) (hj : j ≤ k) : L T Γ (f i).line < L T Γ (f j).line := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := C.rise (i := j) (by omega)
    have b := d_le_L (T := T) (Γ := Γ) (f (j + 1)).line
    by_cases e : i = j
    · subst e; omega
    · have := ih (by omega) (by omega); omega

theorem lt_of (C : Chain T Γ z k f) {i j : Nat} (hi : i ≤ k) (h : L T Γ (f i).line < L T Γ (f j).line) : i < j := by
  apply Nat.lt_of_not_ge
  intro g
  by_cases e : i = j
  · subst e; omega
  · have := C.mono (i := j) (j := i) (by omega) hi; omega

include W in
/-- **The chain is an initial segment of the lines which the target follows to the lowest gate.** -/
theorem initial (C : Chain T Γ z k f) (h : T.agree z (T.e K) (L T Γ K)) :
    ∀ j, j ≤ k → L T Γ K ≤ L T Γ (f j).line → ∃ i, i ≤ j ∧ (f i).line = K := by
  intro j
  induction j with
  | zero =>
    intro _ le
    refine ⟨0, Nat.le_refl _, Classical.byContradiction fun ne => ?_⟩
    have := W.low K (f 0).line (fun e => ne e.symm) (swap h (down C.root.on le))
    have r := C.root.root
    have d := C.root.dep
    have o := T.off K
    have dk := T.dep _ _ _ (T.symm _ _ _ h) (Int.lt_of_lt_of_le o (d_le_L K))
    unfold Root at r
    unfold Tree.cut at this
    omega
  | succ j ih =>
    intro hj le
    by_cases le' : L T Γ K ≤ L T Γ (f j).line
    · obtain ⟨i, a, e⟩ := ih (by omega) le'
      exact ⟨i, by omega, e⟩
    refine ⟨j + 1, Nat.le_refl _, Classical.byContradiction fun ne => ?_⟩
    have st := C.step j (by omega)
    have w := W.low K (f (j + 1)).line (fun e => ne e.symm) (swap h (down st.on le))
    have a1 := down st.leave.born w
    have low := C.on (i := j) (by omega)
    have dk := d_le_L (T := T) (Γ := Γ) K
    have dj := d_le_L (T := T) (Γ := Γ) (f j).line
    have : K = (f j).line := by
      by_cases x : T.cut K T.d ≤ L T Γ (f j).line
      · exact T.same (swap (down h (by omega)) low) x dj
      · exact T.same (swap (down h dk) a1) (Int.le_refl _) (by omega)
    rw [this] at le'; omega

/-- A chain can be continued by one step. -/
theorem extend (C : Chain T Γ z k f) (st : Step T Γ z (f k) n) :
    ∃ f', Chain T Γ z (k + 1) f' ∧ (∀ i, i ≤ k → f' i = f i) ∧ (f' (k + 1)).line = n := by
  let f' : Nat → State N := fun i => if i ≤ k then f i else adv T Γ z (f k) n
  have old : ∀ i, i ≤ k → f' i = f i := fun i h => if_pos h
  have new : f' (k + 1) = adv T Γ z (f k) n := if_neg (by omega)
  refine ⟨f', ⟨by rw [old 0 (by omega)]; exact C.root, by rw [old 0 (by omega)]; exact C.first, ?_, ?_⟩, old, by rw [new]; rfl⟩
  · intro i hi
    rw [old i (by omega)]
    by_cases e : i = k
    · subst e; rw [new]; exact st
    · rw [old (i + 1) (by omega)]; exact C.step i (by omega)
  · intro i hi
    rw [old i (by omega)]
    by_cases e : i = k
    · subst e; rw [new]; rfl
    · rw [old (i + 1) (by omega)]; exact C.next i (by omega)

end Chain

/-- Two targets agree up to `t` and end differently. Then one of them goes on, from a
common line that both leave before `t`, to a line which runs through `t`. -/
theorem End.fork (a : T.agree z u t) (h : End T Γ z s true) (h' : ¬ End T Γ u s true)
    {k : Nat} {f : Nat → State N} (C : Chain T Γ z k f) (hs : f k = s) (lt : L T Γ s.line ≤ t) :
    (∃ k f, Chain T Γ z k f ∧ L T Γ (f k).line ≤ t ∧ T.agree z (T.e (f k).line) t) ∨
    ∃ k f n, Chain T Γ z k f ∧ L T Γ (f k).line ≤ t ∧ ¬ T.agree z (T.e (f k).line) t ∧
      T.agree z (T.e n) t ∧ t < L T Γ n ∧ (Step T Γ z (f k) n ∨ Step T Γ u (f k) n) := by
  generalize hb : true = b at h
  induction h generalizing k f with
  | stop s no =>
    subst hs
    by_cases on : T.agree z (T.e (f k).line) t
    · exact .inl ⟨k, f, C, lt, on⟩
    have ex := same_exit on a
    have low := C.on (i := k) (Nat.le_refl _)
    by_cases go : ∃ n, Step T Γ u (f k) n
    · obtain ⟨n, st⟩ := go
      by_cases le : L T Γ n ≤ t
      · have := st.congr (fun x => on (T.trans _ _ _ _ a x)) (T.symm _ _ _ a) ((ex _).mp low) le
        exact absurd this (no n)
      · exact .inr ⟨k, f, n, C, lt, on, T.trans _ _ _ _ a (down st.on (by omega)), by omega, .inr st⟩
    · exfalso
      apply h'
      rw [hb, side_eq (ex _)]
      exact .stop _ fun n st => go ⟨n, st⟩
  | go s n st b e ih =>
    subst hs
    by_cases on : T.agree z (T.e (f k).line) t
    · exact .inl ⟨k, f, C, lt, on⟩
    have ex := same_exit on a
    have low := C.on (i := k) (Nat.le_refl _)
    by_cases le : L T Γ n ≤ t
    · obtain ⟨f', C', old, new⟩ := C.extend st
      have fk := old k (Nat.le_refl _)
      have e1 : f' (k + 1) = adv T Γ z (f k) n := by
        have := C'.next k (by omega); rwa [fk, new] at this
      refine ih ?_ C' e1 le hb
      intro e'
      apply h'
      refine .go _ n (st.congr on a low le) _ ?_
      have : adv T Γ u (f k) n = adv T Γ z (f k) n := by unfold adv; rw [side_eq (ex _)]
      rw [this]; exact e'
    · exact .inr ⟨k, f, n, C, lt, on, down st.on (by omega), by omega, .inl st⟩

theorem Chain.one (st : Starts T Γ z R) : Chain T Γ z 0 (fun _ => init R) :=
  ⟨st, rfl, fun i h => by omega, fun i h => by omega⟩

theorem Step.congr' {k : Nat} {f : Nat → State N} (C : Chain T Γ z k f) (a : T.agree z u t)
    (h : L T Γ (f k).line ≤ t) : ∀ {i}, i ≤ k → T.agree u (T.e (f i).line) (L T Γ (f i).line) := by
  intro i hi
  have : L T Γ (f i).line ≤ L T Γ (f k).line := by
    by_cases e : i = k
    · rw [e]; exact Int.le_refl _
    · exact Int.le_of_lt (C.mono (by omega) (Nat.le_refl _))
  exact swap (down a (by omega)) (C.on hi)

include W in
/-- **The fork of two targets with different readings.** -/
theorem value_fork (a : T.agree z u t) (d : T.D z < t) (ne : value T Γ φ z ≠ value T Γ φ u) :
    (∃ n, Root T n ∧ T.agree z (T.e n) t ∧ T.D z = T.D (T.e n)) ∨
    ∃ x y, ((x = z ∧ y = u) ∨ (x = u ∧ y = z)) ∧
      ((∃ k f, Chain T Γ x k f ∧ 0 < k ∧ L T Γ (f k).line ≤ t ∧ T.agree x (T.e (f k).line) t) ∨
      ∃ k f n, Chain T Γ x k f ∧ L T Γ (f k).line ≤ t ∧ ¬ T.agree x (T.e (f k).line) t ∧
        T.agree x (T.e n) t ∧ t < L T Γ n ∧ (Step T Γ x (f k) n ∨ Step T Γ y (f k) n)) := by
  have D : T.D u = T.D z := T.dep _ _ _ a d
  have go : ∀ {x y R}, T.agree x y t → High T Γ x R → ¬ High T Γ y R →
      (∃ n, Root T n ∧ T.agree x (T.e n) t ∧ T.D x = T.D (T.e n)) ∨
      ((∃ k f, Chain T Γ x k f ∧ 0 < k ∧ L T Γ (f k).line ≤ t ∧ T.agree x (T.e (f k).line) t) ∨
      ∃ k f n, Chain T Γ x k f ∧ L T Γ (f k).line ≤ t ∧ ¬ T.agree x (T.e (f k).line) t ∧
        T.agree x (T.e n) t ∧ t < L T Γ n ∧ (Step T Γ x (f k) n ∨ Step T Γ y (f k) n)) := by
    intro x y R a h h'
    by_cases le : L T Γ R ≤ t
    · have su : Starts T Γ y R := ⟨h.1.root, swap (down a le) h.1.on⟩
      rcases h.2.fork a (fun e => h' ⟨su, e⟩) (Chain.one h.1) rfl le with ⟨k, f, C, le', on⟩ | r
      · by_cases k0 : k = 0
        · subst k0
          exact .inl ⟨_, C.root.root, on, C.root.dep⟩
        · exact .inr (.inl ⟨k, f, C, by omega, le', on⟩)
      · exact .inr (.inr r)
    · exact .inl ⟨R, h.1.root, down h.1.on (by omega), h.1.dep⟩
  have : ∃ R, ¬ (High T Γ z R ↔ High T Γ u R) := by
    apply Classical.byContradiction
    intro no
    exact ne (value_same W D.symm fun R => Classical.byContradiction fun x => no ⟨R, x⟩)
  obtain ⟨R, hR⟩ := this
  by_cases h : High T Γ z R
  · rcases go a h (fun h' => hR ⟨fun _ => h', fun _ => h⟩) with x | x
    · exact .inl x
    · exact .inr ⟨z, u, .inl ⟨rfl, rfl⟩, x⟩
  · have h' : High T Γ u R := Classical.byContradiction fun x => hR ⟨fun y => absurd y h, fun y => absurd y x⟩
    rcases go (T.symm _ _ _ a) h' h with ⟨n, r, x, y⟩ | x
    · exact .inl ⟨n, r, T.trans _ _ _ _ a x, by omega⟩
    · exact .inr ⟨u, z, .inr ⟨rfl, rfl⟩, x⟩

/-- One end of `n` follows `R` for `g` laps and the other one does not. -/
def Sep (T : Tree N Z) (R n : N) (g : Int) : Prop :=
  (T.agree (T.e n) (T.e R) (T.cut R g) ∧ ¬ T.agree (T.e (T.rev n)) (T.e R) (T.cut R g)) ∨
  (¬ T.agree (T.e n) (T.e R) (T.cut R g) ∧ T.agree (T.e (T.rev n)) (T.e R) (T.cut R g))

include G in
/-- At a step the gate separates the two exits of the next line. -/
theorem Step.sep (st : Step T Γ z s n) : Sep T s.line n (Γ.g s.past (T.p s.line)) := by
  obtain ⟨c, hc, a, off⟩ := st.leave.beyond
  have e := same_exit off a (gate T Γ s)
  by_cases bh : behind T Γ z s
  · exact .inl ⟨e.mp bh, fun x => st.back.1 bh (down x (gate_ge G s))⟩
  · exact .inr ⟨fun x => bh (e.mpr x), st.back.2 bh⟩

/-- The start of a run is less than one interior lap after `e` laps from the separation. This is the
rule for `e + 1` consecutive laps, for lines. -/
def Sharp (T : Tree N Z) (e : Int) : Prop := ∀ m n c i, T.agree (T.e m) (T.e n) c → 1 ≤ i → T.b n ≤ T.cut m i →
  T.cut m (i + e) ≤ c → T.σ n < T.cut m (i + e - 1)

/-- **At most one of two gates that are `e` laps apart separates the ends of a line
with no greater period.** -/
theorem Sep.far {e : Int} (e1 : 1 ≤ e) (sh : Sharp T e) (p : T.p n ≤ T.p R) (ne : R ≠ n) (ne' : R ≠ T.rev n) {g g' : Int}
    (g1 : 1 ≤ g) (gg : g + e ≤ g') (h : Sep T R n g) (h' : Sep T R n g') : False := by
  have bd : T.b n < T.cut R g := by
    apply Int.lt_of_not_ge
    intro le
    have c := down (common (T := T) n) le
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact b (swap c a)
    · exact a (T.trans _ _ _ _ c b)
  have key : ∀ n, R ≠ n → T.p n ≤ T.p R → T.b n < T.cut R g → ¬ T.agree (T.e n) (T.e R) (T.cut R g') := by
    intro n ne p bd h
    have x := T.symm _ _ _ (down h (T.cut_mono R gg))
    have s := sh R n _ g x g1 (Int.le_of_lt bd) (Int.le_refl _)
    refine T.one R n _ (g + e - 1) ne p x (by omega) (Int.le_of_lt s) ?_
    show T.cut R (g + e - 1 + 1) ≤ _
    exact T.cut_mono R (by omega)
  rcases h' with ⟨a, _⟩ | ⟨_, a⟩
  · exact key n ne p bd a
  · exact key (T.rev n) ne' (by rw [T.p_rev]; exact p) (by rw [T.b_rev]; exact bd) a

/-- Only one gate of the word separates the ends of a line with no greater period. -/
theorem Sep.unique {w lo mid hi e : Int} (e1 : 1 ≤ e) (sh : Sharp T e) (l1 : 1 ≤ lo) (h1 : lo + e ≤ mid) (h2 : mid + e ≤ hi)
    (p : T.p n ≤ T.p R) (ne : R ≠ n) (ne' : R ≠ T.rev n) {l l' : List Int} {q q' : Int}
    (h : Sep T R n ((three w lo mid hi).g l q)) (h' : Sep T R n ((three w lo mid hi).g l' q')) :
    ThreeGates.amended (cnt l q) = ThreeGates.amended (cnt l' q') := by
  apply Classical.byContradiction
  intro x
  have far : ∀ {g g' : Int}, 1 ≤ g → g + e ≤ g' → Sep T R n g → Sep T R n g' → False :=
    fun a b c d => c.far e1 sh p ne ne' a b d
  unfold three at h h'
  rcases amended_allowed (cnt l q) with a | a | a <;> rcases amended_allowed (cnt l' q') with b | b | b <;>
    simp [a, b] at h h' x
  · exact far l1 h1 h h'
  · exact far l1 (by omega) h h'
  · exact far l1 h1 h' h
  · exact far (by omega) h2 h h'
  · exact far l1 (by omega) h' h
  · exact far (by omega) h2 h' h

/-- The current line is not the back end of the next one. -/
theorem Step.ne_rev (st : Step T Γ z s n) (low : T.agree z (T.e s.line) (L T Γ s.line)) : s.line ≠ T.rev n := by
  intro e
  have b := st.leave.born
  by_cases bh : behind T Γ z s
  · have := st.back.1 bh
    rw [← e] at this; exact this (T.refl _ _)
  · -- z leaves before the gate and follows `n`, which separates before the seventh lap of its back end
    have ea := T.early s.line
    have bb : T.b s.line = T.b n := by rw [e, T.b_rev]
    obtain ⟨c, hc, a, off⟩ := st.leave.beyond
    have l1 := d_le_L (T := T) (Γ := Γ) s.line
    have lc : L T Γ s.line < c := Int.lt_of_not_ge fun g => off (down low g)
    have := (T.birth n _).mp (by rw [← e]; exact swap (down a (Int.le_of_lt lc)) low)
    unfold Tree.cut at l1; omega

end Gates
