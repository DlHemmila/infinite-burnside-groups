import InfiniteBurnside.Odd.Gates.FiveD

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The same count when the first line is partly hidden, with variable numbers -/

namespace Gates
open Clock

theorem gate_one {A : Three} {l : List Int} {p : Int} (h : cnt l p = 0) : A.law.g l p = A.hi := by
  simp [Three.law, three, h, ThreeGates.start]
theorem gate_two {A : Three} {l : List Int} {p : Int} (h : cnt l p = 1) : A.law.g l p = A.lo := by
  simp [Three.law, three, h, ThreeGates.next]

/-- The count without the first comparison. The counter starts at 0 or 1 behind the first line. -/
theorem core_skip (q : Nat) (q0 : 0 < q) (P : Nat → Prop) (c : Nat → Nat) (e : Nat) (e1 : e ≤ 1)
    (one : c 1 = e) (big : P q)
    (per : ∀ i, 1 ≤ i → i < q → (P (i + q) ↔ P i))
    (up : ∀ i, 1 ≤ i → i < 2 * q → P i → c (i + 1) = c i + 1)
    (stay : ∀ i, 1 ≤ i → i < 2 * q → ¬ P i → c (i + 1) = c i)
    (eq : ∀ i, 1 ≤ i → i < q → P i → ThreeGates.amended (c i) = ThreeGates.amended (c (i + q))) :
    c q = e := by
  have ge : ∀ i, 1 ≤ i → i ≤ q → e ≤ c i := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ h
      by_cases i0 : i = 0
      · subst i0; rw [Nat.zero_add, one]; exact Nat.le_refl _
      have r := ih (by omega) (by omega)
      by_cases p : P i
      · rw [up i (by omega) (by omega) p]; omega
      · rw [stay i (by omega) (by omega) p]; exact r
  have gq := ge q q0 (Nat.le_refl _)
  have first : c (1 + q) = c q + 1 := by rw [Nat.add_comm]; exact up q (by omega) (by omega) big
  have move : ∀ i, 1 ≤ i → i ≤ q → c (i + q) = c i + (c q + 1 - e) := by
    intro i
    induction i with
    | zero => intro h; omega
    | succ i ih =>
      intro _ h
      by_cases i0 : i = 0
      · subst i0; rw [Nat.zero_add, first, one]; omega
      have r := ih (by omega) (by omega)
      have e : i + 1 + q = i + q + 1 := by omega
      rw [e]
      by_cases p : P i
      · rw [up i (by omega) (by omega) p, up (i + q) (by omega) (by omega) ((per i (by omega) (by omega)).mpr p)]; omega
      · rw [stay i (by omega) (by omega) p, stay (i + q) (by omega) (by omega) (fun x => p ((per i (by omega) (by omega)).mp x))]; omega
  have hit : ∀ m, 1 ≤ m → m ≤ q → ∀ j, e ≤ j → j < c m → ∃ i, 1 ≤ i ∧ i < m ∧ P i ∧ c i = j := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hm j ej h
      by_cases m0 : m = 0
      · subst m0; rw [Nat.zero_add, one] at h; omega
      by_cases p : P m
      · have u := up m (by omega) (by omega) p
        by_cases e : c m = j
        · exact ⟨m, by omega, by omega, p, e⟩
        · obtain ⟨i, a, b, r⟩ := ih (by omega) (by omega) j ej (by omega)
          exact ⟨i, a, by omega, r⟩
      · have u := stay m (by omega) (by omega) p
        obtain ⟨i, a, b, r⟩ := ih (by omega) (by omega) j ej (by omega)
        exact ⟨i, a, by omega, r⟩
  have pairs : ∀ j, e ≤ j → j < c q → ThreeGates.amended j = ThreeGates.amended (j + (c q + 1 - e)) := by
    intro j ej hj
    obtain ⟨i, a, b, p, x⟩ := hit q (by omega) (Nat.le_refl _) j ej hj
    have := eq i a b p
    rwa [move i a (by omega), x] at this
  apply Classical.byContradiction
  intro ne
  by_cases e0 : e = 0
  · subst e0
    exact ThreeGates.skipped (c q + 1) (by omega) fun j hj => pairs j (Nat.zero_le _) (by omega)
  · have : e = 1 := by omega
    subst this
    refine ThreeGates.erased (c q) (by omega) fun j h1 hj => ?_
    have := pairs j h1 hj
    rwa [show c q + 1 - 1 = c q by omega] at this

variable {N Z : Type} {T : Tree N Z} {A : Three} [q3 : Good3 T A] (W : Lag T A.law)
  {z u y : Z} {R n n' K l J J₁ J₂ : N} {s : State N} {c t m B E v o : Int} {φ : Int → Int} {h : N → N}
  {k : Nat} {f : Nat → State N}

/-- A maximum over an initial segment. -/
theorem top (P : Nat → Int) : ∀ m, 0 < m → ∃ i, i < m ∧ ∀ j, j < m → P j ≤ P i := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    by_cases m0 : m = 0
    · subst m0
      refine ⟨0, by omega, fun j hj => ?_⟩
      have e : j = 0 := by omega
      rw [e]; exact Int.le_refl _
    obtain ⟨i, a, b⟩ := ih (by omega)
    by_cases c : P m ≤ P i
    · refine ⟨i, by omega, fun j hj => ?_⟩
      by_cases e : j = m
      · rw [e]; exact c
      · exact b j (by omega)
    · refine ⟨m, by omega, fun j hj => ?_⟩
      by_cases e : j = m
      · rw [e]; exact Int.le_refl _
      · have := b j (by omega); omega

/-- `J₂` is the line one lap of the later line before `J₁`. Its run can be seen from a different
first lap on, at most `A.w` laps earlier or later. No other line which the target follows starts before
the end of lap `A.w`. -/
structure Veiled (T : Tree N Z) (A : Three) (z : Z) (B E v : Int) (h : N → N) (J₂ J₁ : N) : Prop where
  ne : J₁ ≠ J₂
  p : T.p J₂ = T.p J₁
  phase : ∃ δ : Int, -A.w ≤ δ ∧ δ ≤ A.w ∧ T.a J₂ + v = T.a J₁ + δ * T.p J₁
  lo : T.a J₂ ≤ B
  low : T.a J₁ ≤ B + v
  hi : B + v ≤ T.cut J₁ A.w
  vis : ∀ j, A.lo ≤ j → T.agree z (T.e J₁) (T.cut J₁ j) → T.agree z (T.e J₂) (T.cut J₁ j - v)
  only : ∀ R, T.agree z (T.e R) (L T A.law R) → L T A.law R ≤ E → R ≠ J₂ → B < T.σ R
  back : ∀ m, Good T A.law z B E v m → T.agree (T.e (T.rev m)) (T.e J₂) (T.cut J₂ A.hi) →
    T.agree (T.e (T.rev (h m))) (T.e J₁) (T.cut J₂ A.hi + v)

theorem Veiled.cut (H : Veiled T A z B E v h J₂ J₁) (j : Int) : T.cut J₁ (j - A.w) ≤ T.cut J₂ j + v ∧
    T.cut J₂ j + v ≤ T.cut J₁ (j + A.w) := by
  obtain ⟨δ, a, b, e⟩ := H.phase
  have p := T.p_pos J₁
  have x := Int.mul_le_mul_of_nonneg_right a (Int.le_of_lt p)
  have y := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt p)
  unfold Tree.cut
  rw [H.p, Int.add_mul, Int.sub_mul]
  rw [Int.neg_mul] at x
  omega

include W in
/-- Corresponding steps have the same gate. -/
theorem Chain.pair (sh : Sharp T A.e) (tw : Twin T A z B E v h) (C : Chain T A.law z k f)
    {i j : Nat} (hi : i < k) (hj : j < k) (gi : Good T A.law z B E v (f i).line)
    (gi' : Good T A.law z B E v (f (i + 1)).line) (e : h (f i).line = (f j).line)
    (e' : h (f (i + 1)).line = (f (j + 1)).line) {r : Int} (ri : T.p (f i).line = r) (rj : T.p (f j).line = r)
    (le : T.p (f (j + 1)).line ≤ r) :
    ThreeGates.amended (cnt (f i).past r) = ThreeGates.amended (cnt (f j).past r) := by
  have G := Good3.range T A
  have st := C.step i hi
  have low := C.on (i := i) (by omega)
  have lt := C.mono (i := i) (j := i + 1) (by omega) (by omega)
  have w := W.low (f i).line (f (i + 1)).line (fun e => st.leave.ne e.symm)
    (swap low (down st.on (Int.le_of_lt lt)))
  have a := st.sep G
  rw [ri] at a
  have a := tw _ _ gi gi' w _ (Good3.ge T A _ _) a
  rw [e, e'] at a
  have st' := C.step j hj
  have b := st'.sep G
  rw [rj] at b
  exact a.same sh (by rw [rj]; exact le) (fun e => st'.leave.ne e.symm) (st'.ne_rev (C.on (by omega))) b

include W in
/-- The translation carries the lines from `e` on to the lines behind `i₁`. -/
theorem Chain.track (S : Shift T A.law z B E v h) (C : Chain T A.law z k f)
    {e i₁ i₂ : Nat} (he : e ≤ i₁) (lt : i₁ < i₂) (h2 : i₂ ≤ k)
    (good : ∀ i, e ≤ i → i ≤ i₁ → Good T A.law z B E v (f i).line)
    (last : L T A.law (f i₂).line = L T A.law (f i₁).line + v) (fit : L T A.law (f i₂).line ≤ E)
    (back : ∀ K, T.agree z (T.e K) (L T A.law K) → L T A.law (f i₁).line < L T A.law K → L T A.law K ≤ E →
      ∃ n₀, h n₀ = K ∧ Good T A.law z B E v n₀ ∧ ∀ x, x < e → (f x).line ≠ n₀)
    (base : L T A.law (f i₁).line < L T A.law (h (f e).line)) :
    ∀ j, e + j ≤ i₁ → h (f (e + j)).line = (f (i₁ + 1 + j)).line ∧ i₁ + 1 + j ≤ i₂ := by
  have leL : ∀ {i j : Nat}, i ≤ j → j ≤ k → L T A.law (f i).line ≤ L T A.law (f j).line := by
    intro i j a b
    by_cases e : i = j
    · rw [e]; exact Int.le_refl _
    · exact Int.le_of_lt (C.mono (by omega) b)
  -- a translated line follows directly if nothing lies between
  have key : ∀ i t, e ≤ i → i ≤ i₁ → i₁ ≤ t → t ≤ i₂ → L T A.law (f t).line < L T A.law (h (f i).line) →
      (∀ x, x ≤ i₁ → e ≤ x → L T A.law (f x).line < L T A.law (f i).line → L T A.law (h (f x).line) ≤ L T A.law (f t).line) →
      h (f i).line = (f (t + 1)).line ∧ t + 1 ≤ i₂ := by
    intro i t a b c c' lo low
    have gm := good i a b
    have lm : L T A.law (h (f i).line) = L T A.law (f i).line + v := S.lo gm
    have am := (S.move _ gm).2.2.2
    have u := leL (i := i) (j := i₁) b (by omega)
    obtain ⟨y, hy, ey⟩ := C.initial W (K := h (f i).line) (by rw [lm]; exact am) i₂ h2 (by omega)
    have ly : t < y := C.lt_of (by omega) (by rw [ey]; exact lo)
    have : y = t + 1 := by
      apply Classical.byContradiction
      intro ne
      have r1 := C.mono (i := t + 1) (j := y) (by omega) (by omega)
      have r2 := C.mono (i := t) (j := t + 1) (by omega) (by omega)
      have r3 := leL (i := i₁) (j := t) c (by omega)
      rw [ey, lm] at r1
      have r5 := leL (i := t + 1) (j := i₂) (by omega) h2
      obtain ⟨n₀, e', g, none⟩ := back (f (t + 1)).line (C.on (by omega)) (by omega) (by omega)
      have r4 : L T A.law (f (t + 1)).line = L T A.law n₀ + v := by rw [← e']; exact S.lo g
      obtain ⟨x, _, ex⟩ := C.initial W g.2.1 i (by omega) (by show L T A.law n₀ ≤ _; omega)
      have xe : e ≤ x := Nat.le_of_not_lt fun lt => none x lt ex
      have := low x (by omega) xe (by rw [ex]; omega)
      rw [ex, e'] at this
      omega
    rw [← this]
    exact ⟨ey.symm, hy⟩
  intro j
  induction j with
  | zero =>
    intro _
    refine key e i₁ (Nat.le_refl _) he (Nat.le_refl _) (by omega) base ?_
    intro x _ xe lt'
    have := leL (i := e) (j := x) xe (by omega)
    omega
  | succ j ih =>
    intro hj
    obtain ⟨x1, x2⟩ := ih (by omega)
    have lj : L T A.law (f (i₁ + 1 + j)).line = L T A.law (f (e + j)).line + v := by rw [← x1]; exact S.lo (good _ (by omega) (by omega))
    have lm : L T A.law (h (f (e + (j + 1))).line) = L T A.law (f (e + (j + 1))).line + v := S.lo (good _ (by omega) (by omega))
    have up := C.mono (i := e + j) (j := e + (j + 1)) (by omega) (by omega)
    refine key (e + (j + 1)) (i₁ + 1 + j) (by omega) hj (by omega) x2 (by omega) ?_
    intro x xi xe lt'
    have lx : x < e + (j + 1) := C.lt_of (by omega) lt'
    have := leL (i := x) (j := e + j) (by omega) (by omega)
    have : L T A.law (h (f x).line) = L T A.law (f x).line + v := S.lo (good x xe xi)
    omega

include W in
/-- **No chain passes the same row twice, even if the first line of the row is partly hidden.** -/
theorem Chain.veiled (sh : Sharp T A.e) (S : Shift T A.law z B E v h) (tw : Twin T A z B E v h)
    (C : Chain T A.law z k f) (vp : 0 < v) (H : Veiled T A z B E v h J₂ J₁)
    (g1 : Good T A.law z B E v J₁) {i₂ : Nat} (h2 : i₂ ≤ k) (e2 : h J₁ = (f i₂).line)
    (fit : L T A.law (f i₂).line ≤ E) : False := by
  have G := Good3.range T A
  have mJ : L T A.law (f i₂).line = L T A.law J₁ + v := by rw [← e2]; exact S.lo g1
  have q1 := q3.nn
  have q2 := q3.e1
  have q4 := q3.low
  have q5 := q3.m
  have q6 := q3.h
  have q7 := T.d_pos
  have L19 : ∀ n, L T A.law n = T.cut n A.lo := fun _ => rfl
  have H31 : ∀ n, Gates.H T A.law n = T.cut n A.hi := fun _ => rfl
  have on1 : T.agree z (T.e J₁) (L T A.law J₁) := g1.2.1
  obtain ⟨i₁, le12, ei₁⟩ := C.initial W on1 i₂ h2 (by omega)
  have leL : ∀ {i j : Nat}, i ≤ j → j ≤ k → L T A.law (f i).line ≤ L T A.law (f j).line := by
    intro i j a b
    by_cases e : i = j
    · rw [e]; exact Int.le_refl _
    · exact Int.le_of_lt (C.mono (by omega) b)
  have lt12 : i₁ < i₂ := C.lt_of (by omega) (by rw [ei₁, mJ]; omega)
  have fit' : ∀ i, i ≤ i₁ → L T A.law (f i).line + v ≤ E := by
    intro i hi
    have := leL (i := i) (j := i₁) hi (by omega)
    rw [ei₁] at this; omega
  have start2 := T.start J₂
  have aB := H.lo
  -- lines behind `J₁` have a preimage in the window
  have pre : ∀ K, T.agree z (T.e K) (L T A.law K) → L T A.law (f i₁).line < L T A.law K → L T A.law K ≤ E →
      ∃ n₀, h n₀ = K ∧ Good T A.law z B E v n₀ ∧ J₂ ≠ n₀ := by
    intro K on lt le
    rw [ei₁] at lt
    have s : T.cut J₁ A.w < T.σ K := by
      apply Int.lt_of_not_ge
      intro x
      refine T.only J₁ K (L T A.law J₁) A.w (fun e => by rw [e] at lt; omega) (swap on1 (down on (Int.le_of_lt lt)))
        q1 x ?_
      exact T.cut_mono _ (by show A.w + T.d ≤ A.lo; omega)
    have := H.hi
    obtain ⟨n₀, e, g⟩ := S.back K (by omega) on le
    refine ⟨n₀, e, g, fun x => ?_⟩
    have := g.1
    rw [← x] at this; omega
  -- a translated line of the window comes after `J₁`
  have base : ∀ K, Good T A.law z B E v K → L T A.law (f i₁).line < L T A.law (h K) := by
    intro K g0
    apply Int.lt_of_not_ge
    intro le
    have m := S.move _ g0
    have lr : L T A.law (h K) = L T A.law K + v := S.lo g0
    have on : T.agree z (T.e (h K)) (L T A.law (h K)) := by rw [lr]; exact m.2.2.2
    have s : T.a J₁ < T.σ (h K) := by have := g0.1; have := H.low; omega
    have s1 := T.start J₁
    rw [ei₁] at le
    refine T.only (h K) J₁ (L T A.law (h K)) 0 (fun e => by rw [e] at s; omega)
      (swap on (down on1 le)) (Int.le_refl _) ?_ ?_
    · have := T.start (h K); omega
    · rw [Int.zero_add]; exact d_le_L _
  by_cases see : T.agree z (T.e J₂) (L T A.law J₂)
  · -- the hidden line is seen to the lowest gate, so it is the first line of the chain
    have L2 : L T A.law J₂ < L T A.law (f i₂).line := by
      -- otherwise `J` and `J₂` would share the first laps
      apply Int.lt_of_not_ge
      intro le
      have on2 := C.on (i := i₂) h2
      have sJ : B < T.σ (f i₂).line := H.only _ on2 fit (fun e => by
        have r : T.σ (f i₂).line = T.σ J₁ + v := by rw [← e2]; exact (S.move _ g1).1
        have := g1.1
        rw [e] at r; omega)
      refine T.only (f i₂).line J₂ (L T A.law (f i₂).line) 0 (fun e => by rw [e] at sJ; omega)
        (swap on2 (down see le)) (Int.le_refl _) ?_ ?_
      · have := T.start (f i₂).line; omega
      · rw [Int.zero_add]; exact d_le_L _
    obtain ⟨x, _, ex⟩ := C.initial W see i₂ h2 (Int.le_of_lt L2)
    have front : ∀ i, i ≤ k → L T A.law (f i).line ≤ E → (f i).line ≠ J₂ → x < i := by
      intro i hi le ne
      have on := C.on hi
      have s := H.only _ on le ne
      apply Nat.lt_of_not_ge
      intro g
      have l := leL (i := i) (j := x) g (by omega)
      rw [ex] at l
      refine T.only (f i).line J₂ (L T A.law (f i).line) 0 ne (swap on (down see l)) (Int.le_refl _) ?_ ?_
      · have := T.start (f i).line; omega
      · rw [Int.zero_add]; exact d_le_L _
    have x0 : x = 0 := by
      apply Classical.byContradiction
      intro ne
      have l := C.mono (i := 0) (j := x) (by omega) (by omega)
      have := front 0 (by omega) (by rw [ex] at l; omega) (fun e => by rw [e, ex] at l; omega)
      omega
    subst x0
    have q0 : 0 < i₁ := front i₁ (by omega) (by have := fit' i₁ (Nat.le_refl _); omega) (by rw [ei₁]; exact H.ne)
    have good : ∀ i, 1 ≤ i → i ≤ i₁ → Good T A.law z B E v (f i).line := by
      intro i a b
      have ne : (f i).line ≠ J₂ := by
        intro e
        have := C.mono (i := 0) (j := i) (by omega) (by omega)
        rw [e, ex] at this; omega
      exact ⟨H.only _ (C.on (by omega)) (by have := fit' i b; omega) ne, C.on (by omega), fit' i b⟩
    have base := base (f 1).line (good 1 (by omega) (by omega))
    have track := C.track W S (e := 1) q0 lt12 h2 good (by rw [mJ, ei₁]) fit
      (fun K a b c => by
        obtain ⟨n₀, e, g, ne⟩ := pre K a b c
        exact ⟨n₀, e, g, fun x hx => by obtain rfl : x = 0 := by omega
                                        rw [ex]; exact ne⟩) base
    obtain ⟨q, rfl⟩ : ∃ q, i₁ = q := ⟨_, rfl⟩
    have tr : ∀ i, 1 ≤ i → i ≤ i₁ → h (f i).line = (f (i + i₁)).line ∧ i + i₁ ≤ i₂ := by
      intro i a b
      have := track (i - 1) (by omega)
      rwa [show 1 + (i - 1) = i by omega, show i₁ + 1 + (i - 1) = i + i₁ by omega] at this
    have fin := (tr i₁ q0 (Nat.le_refl _)).2
    have pp : ∀ i, i ≤ i₁ → T.p (f (i + i₁)).line = T.p (f i).line := by
      intro i hi
      by_cases i0 : i = 0
      · subst i0; rw [Nat.zero_add, ei₁, ex, H.p]
      · rw [← (tr i (by omega) hi).1]; exact (S.move _ (good i (by omega) hi)).2.2.1
    obtain ⟨m, mq, max⟩ := top (fun i => T.p (f i).line) i₁ q0
    have max2 : ∀ i, i ≤ 2 * i₁ → T.p (f i).line ≤ T.p (f m).line := by
      intro i hi
      by_cases a : i < i₁
      · exact max i a
      by_cases b : i < 2 * i₁
      · have := pp (i - i₁) (by omega)
        rw [show i - i₁ + i₁ = i by omega] at this
        rw [this]; exact max _ (by omega)
      · have e1 := pp i₁ (Nat.le_refl _)
        have e0 := pp 0 (by omega)
        rw [show i₁ + i₁ = i by omega] at e1
        rw [Nat.zero_add] at e0
        rw [e1, e0]; exact max 0 q0
    have past : ∀ i, i < 2 * i₁ → (f (i + 1)).past = T.p (f i).line :: (f i).past := by
      intro i hi; rw [C.next i (by omega)]; rfl
    have up : ∀ i, i < 2 * i₁ → T.p (f i).line = T.p (f m).line →
        cnt (f (i + 1)).past (T.p (f m).line) = cnt (f i).past (T.p (f m).line) + 1 := by
      intro i hi e
      rw [past i hi, cnt_step (max2 i (by omega)), if_pos e]
    have stay : ∀ i, i < 2 * i₁ → ¬ T.p (f i).line = T.p (f m).line →
        cnt (f (i + 1)).past (T.p (f m).line) = cnt (f i).past (T.p (f m).line) := by
      intro i hi e
      rw [past i hi, cnt_step (max2 i (by omega)), if_neg e]; rfl
    have per : ∀ i, i < i₁ → (T.p (f (i + i₁)).line = T.p (f m).line ↔ T.p (f i).line = T.p (f m).line) := by
      intro i hi; rw [pp i (by omega)]
    have eq : ∀ i, 1 ≤ i → i < i₁ → T.p (f i).line = T.p (f m).line →
        ThreeGates.amended (cnt (f i).past (T.p (f m).line)) =
          ThreeGates.amended (cnt (f (i + i₁)).past (T.p (f m).line)) := by
      intro i a hi e
      refine C.pair W sh tw (i := i) (j := i + i₁) (by omega) (by omega) (good i a (by omega))
        (good (i + 1) (by omega) (by omega)) (tr i a (by omega)).1 ?_ e (by rw [pp i (by omega)]; exact e)
        (max2 _ (by omega))
      rw [(tr (i + 1) (by omega) (by omega)).1, show i + 1 + i₁ = i + i₁ + 1 by omega]
    have p0 : (f 0).past = [] := by rw [C.first]; rfl
    by_cases big : T.p (f 0).line = T.p (f m).line
    · -- the first gate is the highest one and the next one the lowest
      have c1 : cnt (f 1).past (T.p (f m).line) = 1 := by
        have := up 0 (by omega) big
        rw [p0] at this; exact this
      have one := core_skip i₁ q0 (fun i => T.p (f i).line = T.p (f m).line)
        (fun i => cnt (f i).past (T.p (f m).line)) 1 (Nat.le_refl _) c1
        (by have := (per 0 q0).mpr big; rwa [Nat.zero_add] at this) (fun i _ b => per i b)
        (fun i _ b e => up i b e) (fun i _ b e => stay i b e) eq
      have ri : T.p (f i₁).line = T.p (f m).line := by
        have := (per 0 q0).mpr big; rwa [Nat.zero_add] at this
      have one : cnt (f i₁).past (T.p (f m).line) = 1 := one
      have st := C.step 0 (by omega)
      have st' := C.step i₁ (by omega)
      have g0 : gate T A.law (f 0) = T.cut J₂ A.hi := by
        unfold gate; rw [p0, three_first, ex]; rfl
      have g1' : gate T A.law (f i₁) = L T A.law (f i₁).line := by
        unfold gate; rw [ri, gate_two one]; rfl
      have b0 := st.back.2 (by
        unfold behind; rw [g0, ← H31, ← ex]; exact st.free)
      rw [g0, ex] at b0
      have b1 := H.back _ (good 1 (Nat.le_refl _) q0) b0
      rw [(tr 1 (Nat.le_refl _) q0).1, show 1 + i₁ = i₁ + 1 by omega, ← ei₁] at b1
      have c31 : L T A.law (f i₁).line ≤ T.cut J₂ A.hi + v := by
        rw [ei₁]; exact Int.le_trans (T.cut_mono J₁ (by show A.lo ≤ A.hi - A.w; have := q3.high; omega)) (H.cut A.hi).1
      exact st'.back.1 (by unfold behind; rw [g1']; exact C.on (by omega)) (down b1 c31)
    · refine core i₁ (fun i => T.p (f i).line = T.p (f m).line) (fun i => cnt (f i).past (T.p (f m).line))
        ⟨m, mq, rfl⟩ per (fun i hi e => up i hi e) (fun i hi e => stay i hi e) ?_
      intro i hi e
      refine eq i ?_ hi e
      apply Nat.pos_of_ne_zero
      intro i0; subst i0; exact big e
  · -- the hidden line is not seen to the lowest gate
    have ne2 : ∀ i, i ≤ k → (f i).line ≠ J₂ := fun i hi e => see (by rw [← e]; exact C.on hi)
    have good : ∀ i, 0 ≤ i → i ≤ i₁ → Good T A.law z B E v (f i).line := fun i _ b =>
      ⟨H.only _ (C.on (by omega)) (by have := fit' i b; omega) (ne2 i (by omega)), C.on (by omega), fit' i b⟩
    have base := base (f 0).line (good 0 (Nat.le_refl _) (by omega))
    have track := C.track W S (e := 0) (by omega) lt12 h2 good (by rw [mJ, ei₁]) fit
      (fun K a b c => by
        obtain ⟨n₀, e, g, ne⟩ := pre K a b c
        exact ⟨n₀, e, g, fun x hx => by omega⟩) base
    obtain ⟨q, hq⟩ : ∃ q, q = i₁ + 1 := ⟨_, rfl⟩
    have tr : ∀ i, i ≤ i₁ → h (f i).line = (f (i + q)).line ∧ i + q ≤ i₂ := by
      intro i a
      have := track i (by omega)
      rwa [Nat.zero_add, show i₁ + 1 + i = i + q by omega] at this
    have fin := (tr i₁ (Nat.le_refl _)).2
    have pp : ∀ i, i ≤ i₁ → T.p (f (i + q)).line = T.p (f i).line := by
      intro i hi
      rw [← (tr i hi).1]; exact (S.move _ (good i (by omega) hi)).2.2.1
    obtain ⟨m, mq, max⟩ := top (fun i => T.p (f i).line) q (by omega)
    have max2 : ∀ i, i < 2 * q → T.p (f i).line ≤ T.p (f m).line := by
      intro i hi
      by_cases a : i < q
      · exact max i a
      · have := pp (i - q) (by omega)
        rw [show i - q + q = i by omega] at this
        rw [this]; exact max _ (by omega)
    have past : ∀ i, i + 1 < 2 * q → (f (i + 1)).past = T.p (f i).line :: (f i).past := by
      intro i hi; rw [C.next i (by omega)]; rfl
    have p0 : (f 0).past = [] := by rw [C.first]; rfl
    have up : ∀ i, 1 ≤ i → i < 2 * q → T.p (f (i - 1)).line = T.p (f m).line →
        cnt (f i).past (T.p (f m).line) = cnt (f (i - 1)).past (T.p (f m).line) + 1 := by
      intro i a b e
      have := past (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      rw [this, cnt_step (max2 (i - 1) (by omega)), if_pos e]
    have stay : ∀ i, 1 ≤ i → i < 2 * q → ¬ T.p (f (i - 1)).line = T.p (f m).line →
        cnt (f i).past (T.p (f m).line) = cnt (f (i - 1)).past (T.p (f m).line) := by
      intro i a b e
      have := past (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      rw [this, cnt_step (max2 (i - 1) (by omega)), if_neg e]; rfl
    have eq : ∀ i, 1 ≤ i → i < q → T.p (f (i - 1)).line = T.p (f m).line →
        ThreeGates.amended (cnt (f (i - 1)).past (T.p (f m).line)) =
          ThreeGates.amended (cnt (f (i + q - 1)).past (T.p (f m).line)) := by
      intro i a b e
      rw [show i + q - 1 = i - 1 + q by omega]
      refine C.pair W sh tw (i := i - 1) (j := i - 1 + q) (by omega) (by omega) (good _ (by omega) (by omega))
        (good _ (by omega) (by omega)) (tr _ (by omega)).1 ?_ e (by rw [pp _ (by omega)]; exact e) (max2 _ (by omega))
      rw [(tr (i - 1 + 1) (by omega)).1, show i - 1 + 1 + q = i - 1 + q + 1 by omega]
    have per : ∀ i, 1 ≤ i → i < q → (T.p (f (i + q - 1)).line = T.p (f m).line ↔ T.p (f (i - 1)).line = T.p (f m).line) := by
      intro i a b
      rw [show i + q - 1 = i - 1 + q by omega, pp (i - 1) (by omega)]
    by_cases big : T.p J₁ = T.p (f m).line
    · -- the first gate on `J₁` is the highest one
      have zero := core_skip q (by omega) (fun i => T.p (f (i - 1)).line = T.p (f m).line)
        (fun i => cnt (f (i - 1)).past (T.p (f m).line)) 0 (by decide) (by show cnt (f 0).past _ = 0; rw [p0]; rfl)
        (by show T.p (f (q - 1)).line = _; rw [show q - 1 = i₁ by omega, ei₁]; exact big) per
        (fun i a b e => up i a b e) (fun i a b e => stay i a b e) eq
      have zero : cnt (f i₁).past (T.p (f m).line) = 0 := by
        have : q - 1 = i₁ := by omega
        rw [← this]; exact zero
      have st := C.step i₁ (by omega)
      have hn := (tr 0 (by omega)).1
      rw [Nat.zero_add, hq] at hn
      have g31 : gate T A.law (f i₁) = T.cut J₁ A.hi := by
        unfold gate; rw [ei₁, big, gate_one zero]
      have b0 := st.back.2 (by unfold behind; rw [g31, ← H31, ← ei₁]; exact st.free)
      rw [g31, ei₁] at b0
      have pn : T.p (f (i₁ + 1)).line ≤ T.p J₁ := by rw [big]; exact max2 _ (by omega)
      have far : T.cut J₁ (A.hi - A.e) < T.b (f (i₁ + 1)).line := by
        apply Int.lt_of_not_ge
        intro le
        have x := T.symm _ _ _ b0
        have s := sh J₁ (T.rev (f (i₁ + 1)).line) _ (A.hi - A.e) x (by omega) (by rw [T.b_rev]; exact le) (T.cut_mono _ (by omega))
        refine T.one J₁ (T.rev (f (i₁ + 1)).line) _ (A.hi - A.e + A.e - 1) ?_ (by rw [T.p_rev]; exact pn) x (by omega) (Int.le_of_lt s)
          (T.cut_mono _ (by omega))
        rw [← ei₁]; exact st.ne_rev (C.on (by omega))
      have z1 : T.agree z (T.e J₁) (T.cut J₁ (A.hi - A.e)) := by
        have := st.leave.born; rw [ei₁] at this; exact down this (Int.le_of_lt far)
      have c13 := Int.le_trans (H.cut (T.d + A.e)).2 (T.cut_mono J₁ (show T.d + A.e + A.w ≤ A.hi - A.e by omega))
      have z2 : T.agree z (T.e J₂) (T.cut J₂ (T.d + A.e)) := down (H.vis (A.hi - A.e) (by omega) z1) (by omega)
      have lk : L T A.law (f (i₁ + 1)).line = L T A.law (f 0).line + v := by rw [← hn]; exact S.lo (good 0 (by omega) (by omega))
      have en := T.early (f (i₁ + 1)).line
      have dn := d_le_L (T := T) (Γ := A.law) (f (i₁ + 1)).line
      have on0 := C.on (i := 0) (by omega)
      have ag : T.agree (T.e J₂) (T.e (f 0).line) (T.cut J₂ (T.d + A.e)) := swap z2 (down on0 (by
        have : T.cut (f (i₁ + 1)).line T.d = T.a (f (i₁ + 1)).line + T.d * T.p (f (i₁ + 1)).line := rfl
        omega))
      have r := C.root.root
      have dd := C.root.dep
      have o := T.off J₂
      have c7 : T.cut J₂ T.d ≤ T.cut J₂ (T.d + A.e) := T.cut_mono _ (by omega)
      have o' : T.a J₂ + T.d * T.p J₂ = T.cut J₂ T.d := rfl
      have d2 := T.dep _ _ _ (T.symm _ _ _ z2) (by omega)
      unfold Root at r
      have s := sh J₂ (f 0).line _ T.d ag (by omega) (by omega) (Int.le_refl _)
      refine T.one J₂ (f 0).line _ (T.d + A.e - 1) (fun e => ne2 0 (by omega) e.symm) ?_ ag (by omega) (Int.le_of_lt s) (T.cut_mono _ (by omega))
      rw [H.p, big]; exact max2 0 (by omega)
    · refine core q (fun i => 1 ≤ i ∧ T.p (f (i - 1)).line = T.p (f m).line)
        (fun i => cnt (f (i - 1)).past (T.p (f m).line)) ?_ ?_ ?_ ?_ ?_
      · refine ⟨m + 1, ?_, by omega, rfl⟩
        have : m ≠ i₁ := fun e => big (by rw [e, ei₁])
        omega
      · intro i hi
        by_cases i0 : i = 0
        · subst i0
          refine ⟨fun x => ?_, fun x => by omega⟩
          have y := x.2
          rw [show 0 + q - 1 = i₁ by omega, ei₁] at y
          exact absurd y big
        · constructor
          · intro x; exact ⟨by omega, (per i (by omega) hi).mp x.2⟩
          · intro x; exact ⟨by omega, (per i (by omega) hi).mpr x.2⟩
      · intro i hi e; exact up i e.1 hi e.2
      · intro i hi e
        by_cases i0 : i = 0
        · subst i0; rfl
        · exact stay i (by omega) hi (fun x => e ⟨by omega, x⟩)
      · intro i hi e; exact eq i e.1 hi e.2

/-- A target that agrees with another one to the lowest gate of the last line of its chain has the same chain. -/
theorem Chain.congr {Γ : Law} [Fits T Γ] (C : Chain T Γ z k f) (a : T.agree z u t) (le : L T Γ (f k).line ≤ t) : Chain T Γ u k f := by
  have on : ∀ {i}, i ≤ k → T.agree u (T.e (f i).line) (L T Γ (f i).line) := Step.congr' C a le
  have leL : ∀ {i}, i ≤ k → L T Γ (f i).line ≤ t := by
    intro i hi
    by_cases e : i = k
    · rw [e]; exact le
    · have := C.mono (i := i) (j := k) (by omega) (Nat.le_refl _); omega
  have no : ∀ {i}, i < k → ¬ T.agree z (T.e (f i).line) t := by
    intro i hi x
    have := leL (i := i + 1) (by omega)
    have := d_le_L (T := T) (Γ := Γ) (f (i + 1)).line
    exact (C.step i hi).leave.seven (C.on (by omega)) (down x (by omega))
  refine ⟨⟨C.root.root, on (Nat.zero_le _)⟩, C.first, ?_, ?_⟩
  · intro i hi
    exact (C.step i hi).congr (no hi) a (C.on (by omega)) (leL (by omega))
  · intro i hi
    have := C.next i hi
    rw [this]
    unfold adv
    rw [side_eq (same_exit (no hi) a _)]

include W in
/-- **Different readings reach a line up to whose lowest gate the two targets agree.** -/
theorem reach (a : T.agree z u (L T A.law J)) (on : T.agree z (T.e J) (L T A.law J)) (ne : value T A.law φ z ≠ value T A.law φ u)
    (K : N) (onK : T.agree z (T.e K) (L T A.law K)) (lt : L T A.law K < L T A.law J) :
    ∃ k f, Chain T A.law z k f ∧ (f k).line = J := by
  have o := T.off J
  have dJ := d_le_L (T := T) (Γ := A.law) J
  have D := T.dep _ _ _ (T.symm _ _ _ on) (Int.lt_of_lt_of_le o dJ)
  have goal : ∀ {x k f}, ((x = z) ∨ (x = u)) → Chain T A.law x k f → (f k).line = J → ∃ k f, Chain T A.law z k f ∧ (f k).line = J := by
    intro x k f h C e
    rcases h with rfl | rfl
    · exact ⟨k, f, C, e⟩
    · exact ⟨k, f, C.congr (T.symm _ _ _ a) (by rw [e]; exact Int.le_refl _), e⟩
  rcases value_fork W a (by unfold Tree.cut at dJ; omega) ne with ⟨n, r, h, dn⟩ | ⟨x, y, xy, r⟩
  · exfalso
    have ok := T.off K
    have dK := d_le_L (T := T) (Γ := A.law) K
    have DK := T.dep _ _ _ (T.symm _ _ _ onK) (Int.lt_of_lt_of_le ok dK)
    unfold Root at r
    by_cases e : K = n
    · subst e
      exact Int.lt_irrefl _ (by
        have := T.same (swap on h) dJ (Int.le_trans dK (Int.le_of_lt lt))
        rw [this] at lt; exact lt)
    · have := W.low K n e (swap onK (down h (Int.le_of_lt lt)))
      unfold Tree.cut at this; omega
  have hx : (x = z) ∨ (x = u) := by
    rcases xy with ⟨h, _⟩ | ⟨h, _⟩
    · exact .inl h
    · exact .inr h
  have onx : T.agree x (T.e J) (L T A.law J) := by
    rcases hx with rfl | rfl
    · exact on
    · exact swap a on
  rcases r with ⟨k, f, C, _, le, h⟩ | ⟨k, f, n, C, le, off, h, far, st⟩
  · exact goal hx C (T.same (swap h onx) (Int.le_trans (d_le_L _) le) dJ)
  · exfalso
    have ne' : J ≠ n := fun e => by rw [e] at far; omega
    have w := W.low J n ne' (swap onx h)
    have b : T.agree x (T.e (f k).line) (T.b n) := by
      rcases st with st | st
      · exact st.leave.born
      · have b := st.leave.born
        have xy' : T.agree x y (L T A.law J) := by
          rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact a
          · exact T.symm _ _ _ a
        have : T.b n ≤ L T A.law J := Int.le_of_not_gt fun g => off (T.trans _ _ _ _ xy' (down b (Int.le_of_lt g)))
        exact T.trans _ _ _ _ (down xy' this) b
    have low := C.on (i := k) (Nat.le_refl _)
    have dk := d_le_L (T := T) (Γ := A.law) (f k).line
    have : (f k).line = J := by
      by_cases x1 : T.cut J T.d ≤ L T A.law (f k).line
      · exact T.same (swap low (down onx le)) dk x1
      · exact T.same (swap (down b w) (down onx dJ)) (by omega) (Int.le_refl _)
    rw [this] at off
    exact off onx

include W in
/-- **`e + d` laps are enough at a line whose period is not exceeded since the line `K`.** -/
theorem reach_few (sh : Sharp T A.e) (a : T.agree z u (T.cut J (A.e + T.d))) (on : T.agree z (T.e J) (L T A.law J))
    (ne : value T A.law φ z ≠ value T A.law φ u) (onK : T.agree z (T.e K) (L T A.law K)) (lt : L T A.law K < T.cut J (A.e + T.d))
    (big : ∀ R, T.agree z (T.e R) (L T A.law R) → L T A.law K ≤ L T A.law R → L T A.law R ≤ T.cut J (A.e + T.d) → T.p R ≤ T.p J) : ∃ k f, Chain T A.law z k f ∧ (f k).line = J := by
  have q2 := q3.e1
  have q7 := T.d_pos
  have L19 : L T A.law J = T.cut J A.lo := rfl
  have l13s : T.cut J (A.e + T.d) < L T A.law J := by
    have := Int.mul_lt_mul_of_pos_right (show A.e + T.d < A.lo from q3.few) (T.p_pos J)
    rw [L19]; unfold Tree.cut; omega
  have l13 := Int.le_of_lt l13s
  have o := T.off J
  have dJ : T.cut J T.d ≤ T.cut J (A.e + T.d) := T.cut_mono _ (by omega)
  have on13 := down on l13
  have D := T.dep _ _ _ (T.symm _ _ _ on13) (Int.lt_of_lt_of_le o dJ)
  rcases value_fork W a (by unfold Tree.cut at dJ ⊢; omega) ne with ⟨n, r, h, dn⟩ | ⟨x, y, xy, r⟩
  · exfalso
    have ok := T.off K
    have dK := d_le_L (T := T) (Γ := A.law) K
    have DK := T.dep _ _ _ (T.symm _ _ _ onK) (Int.lt_of_lt_of_le ok dK)
    unfold Root at r
    by_cases e : K = n
    · subst e
      have e := T.same (swap h on13) (by omega) dJ
      rw [e] at lt; omega
    · have := W.low K n e (swap onK (down h (Int.le_of_lt lt)))
      unfold Tree.cut at this; omega
  have ax : T.agree z x (T.cut J (A.e + T.d)) := by
    rcases xy with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact T.refl _ _
    · exact a
  have xy' : T.agree x y (T.cut J (A.e + T.d)) := by
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a
    · exact T.symm _ _ _ a
  have onx : T.agree x (T.e J) (T.cut J (A.e + T.d)) := swap ax on13
  have onKx : T.agree x (T.e K) (L T A.law K) := swap (down ax (Int.le_of_lt lt)) onK
  rcases r with ⟨k, f, C, _, le, h⟩ | ⟨k, f, n, C, le, off, h, far, st⟩
  · exfalso
    have := T.same (swap h onx) (Int.le_trans (d_le_L _) le) dJ
    rw [this] at le
    have := Int.mul_lt_mul_of_pos_right (show A.e + T.d < A.lo from q3.few) (T.p_pos J)
    rw [L19] at le
    unfold Tree.cut at le; omega
  · have nK : K ≠ n := fun e => by rw [e] at lt; omega
    have w := W.low K n nK (swap onKx (down h (Int.le_of_lt lt)))
    have b : T.agree x (T.e (f k).line) (T.b n) := by
      rcases st with st | st
      · exact st.leave.born
      · have b := st.leave.born
        have : T.b n ≤ T.cut J (A.e + T.d) := Int.le_of_not_gt fun g => off (T.trans _ _ _ _ xy' (down b (Int.le_of_lt g)))
        exact T.trans _ _ _ _ (down xy' this) b
    have low := C.on (i := k) (Nat.le_refl _)
    have dk := d_le_L (T := T) (Γ := A.law) (f k).line
    have dK := d_le_L (T := T) (Γ := A.law) K
    have LK : L T A.law K ≤ L T A.law (f k).line := by
      apply Int.le_of_not_gt
      intro lt'
      have : (f k).line = K := by
        by_cases x1 : T.cut K T.d ≤ L T A.law (f k).line
        · exact T.same (swap low (down onKx (Int.le_of_lt lt'))) dk x1
        · exact T.same (swap (down b w) (down onKx dK)) (by omega) (Int.le_refl _)
      rw [this] at lt'; omega
    have zR : T.agree z (T.e (f k).line) (L T A.law (f k).line) := T.trans _ _ _ _ (down ax le) low
    have pR := big _ zR LK le
    have RJ : J ≠ (f k).line := fun e => by rw [← e] at le; omega
    have sR : T.σ (f k).line ≤ T.a J := by
      apply Int.le_of_not_gt
      intro x1
      refine T.only (f k).line J (L T A.law (f k).line) 0 (Ne.symm RJ) (swap low (down onx le)) (Int.le_refl _) ?_ ?_
      · have := T.start (f k).line; have := T.start J; omega
      · rw [Int.zero_add]; exact d_le_L _
    have soon : T.b n < T.cut J 1 := by
      apply Int.lt_of_not_ge
      intro x1
      have c1 : T.cut J 1 ≤ T.cut J (A.e + T.d) := T.cut_mono _ (by omega)
      refine T.one J (f k).line (T.cut J 1) 0 RJ pR (swap (down onx c1) (down b x1)) (Int.le_refl _)
        (by rw [Int.zero_mul, Int.add_zero]; exact sR) ?_
      rw [Int.zero_add]; exact Int.le_refl _
    have ag := swap onx h
    have s6 := sh J n _ 1 ag (by decide) (Int.le_of_lt soon) (T.cut_mono _ (by omega))
    have e : n = J := by
      apply Classical.byContradiction
      intro ne'
      refine T.only J n _ A.e (Ne.symm ne') ag (by omega) (by rw [show (1 : Int) + A.e - 1 = A.e by omega] at s6; exact Int.le_of_lt s6) ?_
      exact Int.le_refl _
    subst e
    -- one of the two targets has a chain which goes on to `J`
    have fin : ∀ {w g}, T.agree z w (T.cut n (A.e + T.d)) → Chain T A.law w k g → Step T A.law w (g k) n →
        ∃ k f, Chain T A.law z k f ∧ (f k).line = n := by
      intro w g aw C st
      obtain ⟨f', C', _, e⟩ := C.extend st
      refine ⟨k + 1, f', C'.congr (T.trans _ _ _ _ st.on (T.symm _ _ _ on)) (by rw [e]; exact Int.le_refl _), e⟩
    rcases st with st | st
    · exact fin ax C st
    · exact fin (T.trans _ _ _ _ ax xy') (C.congr xy' le) st

end Gates
