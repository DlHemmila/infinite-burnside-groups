import InfiniteBurnside.Odd.Gates.CountD

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Five copies of a later lap fix the reading, with variable numbers -/

namespace Gates
open Clock
variable {N Z : Type}

/-- The path to `z` shows the laps of `n` up to the lowest gate, for runs that start after `B`, and it still shows
them one lap `v` later. -/
def Good (T : Tree N Z) (Γ : Law) (z : Z) (B E v : Int) (n : N) : Prop :=
  B < T.σ n ∧ T.agree z (T.e n) (L T Γ n) ∧ L T Γ n + v ≤ E

/-- Translation by one lap `v` of a later line, on the lines which the path to `z`
shows between `B` and `E`. -/
structure Shift (T : Tree N Z) (Γ : Law) (z : Z) (B E v : Int) (h : N → N) : Prop where
  move : ∀ n, Good T Γ z B E v n → T.σ (h n) = T.σ n + v ∧ T.a (h n) = T.a n + v ∧
    T.p (h n) = T.p n ∧ T.agree z (T.e (h n)) (L T Γ n + v)
  back : ∀ n, B + v < T.σ n → T.agree z (T.e n) (L T Γ n) → L T Γ n ≤ E →
    ∃ n₀, h n₀ = n ∧ Good T Γ z B E v n₀
  twin : ∀ n m, Good T Γ z B E v n → Good T Γ z B E v m → T.cut n T.d ≤ T.b m →
    (T.agree (T.e (T.rev m)) (T.e n) (H T Γ n) ↔
      T.agree (T.e (T.rev (h m))) (T.e (h n)) (H T Γ n + v))

/-- Five laps of a later line on the path to `z`. They start at `o`, and the path from `X⁻`
shows them from `B` on. If they are read from `X⁻`, then `B = o`. If they are read from
the other end of `X`, the first laps can be hidden behind the turn of the two paths. -/
structure Five (T : Tree N Z) (Γ : Law) (z : Z) (o v B : Int) : Prop where
  pos : 0 < v
  dep : T.D z < o + 3 * v
  from_o : o ≤ B
  /-- none of the last three laps lies on one line -/
  lap₂ : ∀ n, T.agree z (T.e n) (o + 3 * v) → ¬ T.σ n ≤ o + 2 * v
  lap₃ : ∀ n, T.agree z (T.e n) (o + 4 * v) → ¬ T.σ n ≤ o + 3 * v
  lap₄ : ∀ n, T.agree z (T.e n) (o + 5 * v) → ¬ T.σ n ≤ o + 4 * v
  /-- lap four is not between a birth and the start of the run -/
  mark : ∀ n, T.agree z (T.e n) (o + 5 * v) → T.b n ≤ o + 3 * v → ¬ o + 4 * v ≤ T.σ n
  /-- a run with `d + w` laps that starts after two laps is visible one lap earlier -/
  seen : ∀ n, o + 2 * v < T.σ n → T.agree z (T.e n) (L T Γ n) → L T Γ n ≤ o + 5 * v →
    B + v < T.σ n

section
variable {T : Tree N Z} {Γ : Law} {z u : Z} {B E o v : Int} {h : N → N}

theorem Shift.lo {z : Z} {B E v : Int} {h : N → N} (S : Shift T Γ z B E v h) {n : N}
    (c : Good T Γ z B E v n) : L T Γ (h n) = L T Γ n + v := by
  obtain ⟨_, ha, hp, _⟩ := S.move n c
  show T.cut (h n) Γ.lo = T.cut n Γ.lo + v
  unfold Tree.cut
  rw [ha, hp]; omega

theorem Good.congr (a : T.agree z u E) (vp : 0 ≤ v) {n : N} (c : Good T Γ z B E v n) :
    Good T Γ u B E v n := by
  obtain ⟨c1, c2, c3⟩ := c
  exact ⟨c1, T.trans _ _ _ _ (T.symm _ _ _ (T.mono _ _ _ _ a (by omega))) c2, c3⟩

theorem Shift.congr (a : T.agree z u E) (vp : 0 ≤ v) (S : Shift T Γ z B E v h) :
    Shift T Γ u B E v h := by
  have a' := T.symm _ _ _ a
  refine ⟨?_, ?_, ?_⟩
  · intro n c
    obtain ⟨m1, m2, m3, m4⟩ := S.move n (c.congr a' vp)
    exact ⟨m1, m2, m3, T.trans _ _ _ _ (T.mono _ _ _ _ a' c.2.2) m4⟩
  · intro n h1 h2 h3
    obtain ⟨n₀, e, c⟩ := S.back n h1 (T.trans _ _ _ _ (T.mono _ _ _ _ a h3) h2) h3
    exact ⟨n₀, e, c.congr a vp⟩
  · intro n m cn cm b
    exact S.twin n m (cn.congr a' vp) (cm.congr a' vp) b

theorem Five.congr (F : Five T Γ z o v B) (_ : B ≤ o + 2 * v) (a : T.agree z u (o + 5 * v)) :
    Five T Γ u o v B := by
  have vp := F.pos
  have dp := F.dep
  have back : ∀ {x : Z} {c : Int}, c ≤ o + 5 * v → T.agree u x c → T.agree z x c :=
    fun hc hu => T.trans _ _ _ _ (T.mono _ _ _ _ a hc) hu
  have eD : T.D u = T.D z := T.dep _ _ _ a (by omega)
  refine ⟨vp, by rw [eD]; exact dp, F.from_o, fun n r => F.lap₂ n (back (by omega) r),
    fun n r => F.lap₃ n (back (by omega) r), fun n r => F.lap₄ n (back (by omega) r),
    fun n r => F.mark n (back (by omega) r), fun n h1 h2 h3 => F.seen n h1 (back h3 h2) h3⟩

end

/-- The three gates with the distance `e` between them. -/
structure Three where
  w : Int
  lo : Int
  mid : Int
  hi : Int
  e : Int

/-- The law of the three gates. -/
abbrev Three.law (A : Three) : Law := three A.w A.lo A.mid A.hi

/-- What the numbers have to satisfy, with `d = T.d`. -/
class Good3 (T : Tree N Z) (A : Three) : Prop where
  nn : 0 ≤ A.w
  e1 : 1 ≤ A.e
  low : T.d + A.w ≤ A.lo
  m : A.lo + A.e ≤ A.mid
  h : A.mid + A.e ≤ A.hi
  high : A.lo + A.w ≤ A.hi
  few : A.e + T.d < A.lo

instance Good3.fits {T : Tree N Z} {A : Three} [q : Good3 T A] : Fits T A.law := ⟨q.nn, q.low, q.high⟩

theorem Good3.range (T : Tree N Z) (A : Three) [q : Good3 T A] : Range T A.law :=
  three_range T (by have := q.m; have := q.e1; omega) (by have := q.h; have := q.e1; omega)

theorem Good3.ge (T : Tree N Z) (A : Three) [q : Good3 T A] (l : List Int) (p : Int) : T.d ≤ A.law.g l p := by
  have h : A.lo ≤ A.law.g l p := (Good3.range T A l p).1
  have := q.nn; have := q.low; omega

theorem Sep.same {T : Tree N Z} {A : Three} [q : Good3 T A] (sh : Sharp T A.e) {R n : N} (p : T.p n ≤ T.p R) (ne : R ≠ n)
    (ne' : R ≠ T.rev n) {l l' : List Int} {r r' : Int} (h : Sep T R n (A.law.g l r)) (h' : Sep T R n (A.law.g l' r')) :
    ThreeGates.amended (cnt l r) = ThreeGates.amended (cnt l' r') :=
  Sep.unique q.e1 sh (by have := q.nn; have := q.low; have := T.d_pos; omega) q.m q.h p ne ne' h h'

variable {T : Tree N Z} {A : Three} [Good3 T A] (W : Lag T A.law)
  {z u y : Z} {R n n' K l : N} {s : State N} {c t m B E v o : Int} {φ : Int → Int} {h : N → N}

/-- The translation keeps the gates that separate two consecutive lines. -/
def Twin (T : Tree N Z) (A : Three) (z : Z) (B E v : Int) (h : N → N) : Prop :=
  ∀ n m, Good T A.law z B E v n → Good T A.law z B E v m → T.cut n T.d ≤ T.b m →
    ∀ g, T.d ≤ g → Sep T n m g → Sep T (h n) (h m) g

variable {k : Nat} {f : Nat → State N}

theorem Chain.sigma (C : Chain T A.law z k f) {i j : Nat} (h : i < j) (hj : j ≤ k) :
    T.σ (f i).line < T.σ (f j).line := by
  have a := C.on (i := i) (by omega)
  have b := C.on hj
  have lt := C.mono h hj
  have st := T.start (f i).line
  have ne : (f i).line ≠ (f j).line := fun e => by rw [e] at lt; omega
  apply Int.lt_of_not_ge
  intro le
  refine T.only (f i).line (f j).line (L T A.law (f i).line) 0 ne (swap a (down b (Int.le_of_lt lt)))
    (Int.le_refl _) (by omega) ?_
  rw [Int.zero_add]; exact d_le_L _

include W in
/-- **No chain passes the same row of lines twice.** -/
theorem Chain.rounds (sh : Sharp T A.e) (S : Shift T A.law z B E v h) (tw : Twin T A z B E v h)
    (C : Chain T A.law z k f) (vp : 0 < v) {i₀ i₁ i₂ : Nat} (h2 : i₂ ≤ k)
    (g0 : Good T A.law z B E v (f i₀).line) (g1 : Good T A.law z B E v (f i₁).line)
    (e1 : h (f i₀).line = (f i₁).line) (e2 : h (f i₁).line = (f i₂).line) (fit : L T A.law (f i₂).line ≤ E)
    (h1 : i₁ ≤ k) (h0 : i₀ ≤ k) : False := by
  have m0 : L T A.law (f i₁).line = L T A.law (f i₀).line + v := by rw [← e1]; exact S.lo g0
  have m1 : L T A.law (f i₂).line = L T A.law (f i₁).line + v := by rw [← e2]; exact S.lo g1
  have s0 : T.σ (f i₁).line = T.σ (f i₀).line + v := by rw [← e1]; exact (S.move _ g0).1
  have l01 := C.lt_of h0 (j := i₁) (by omega)
  have l12 := C.lt_of h1 (j := i₂) (by omega)
  have B0 := g0.1
  obtain ⟨q, hq⟩ : ∃ q, i₁ = i₀ + q := ⟨i₁ - i₀, by omega⟩
  subst hq
  have leL : ∀ {i j : Nat}, i ≤ j → j ≤ k → L T A.law (f i).line ≤ L T A.law (f j).line := by
    intro i j a b
    by_cases e : i = j
    · rw [e]; exact Int.le_refl _
    · exact Int.le_of_lt (C.mono (by omega) b)
  have good : ∀ j, j ≤ q → Good T A.law z B E v (f (i₀ + j)).line := by
    intro j hj
    refine ⟨?_, C.on (by omega), ?_⟩
    · by_cases e : j = 0
      · subst e; exact B0
      · have := C.sigma (i := i₀) (j := i₀ + j) (by omega) (by omega); omega
    · have a := leL (i := i₀ + j) (j := i₀ + q) (by omega) h1
      show L T A.law _ + v ≤ E
      omega
  have track : ∀ j, j ≤ q → h (f (i₀ + j)).line = (f (i₀ + q + j)).line ∧ i₀ + q + j ≤ i₂ := by
    intro j
    induction j with
    | zero => intro _; exact ⟨e1, by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨x1, x2⟩ := ih (by omega)
      have gj := good j (by omega)
      have gm := good (j + 1) hj
      have lj : L T A.law (f (i₀ + q + j)).line = L T A.law (f (i₀ + j)).line + v := by rw [← x1]; exact S.lo gj
      have lm : L T A.law (h (f (i₀ + (j + 1))).line) = L T A.law (f (i₀ + (j + 1))).line + v := S.lo gm
      have am := (S.move _ gm).2.2.2
      have up := C.mono (i := i₀ + j) (j := i₀ + (j + 1)) (by omega) (by omega)
      have a := leL (i := i₀ + (j + 1)) (j := i₀ + q) (by omega) h1
      obtain ⟨y, hy, ey⟩ := C.initial W (K := h (f (i₀ + (j + 1))).line)
        (by rw [lm]; exact am) i₂ h2 (by omega)
      have ly : i₀ + q + j < y := C.lt_of (by omega) (by rw [ey, lm, lj]; omega)
      have : y = i₀ + q + (j + 1) := by
        apply Classical.byContradiction
        intro ne
        have r1 := C.mono (i := i₀ + q + (j + 1)) (j := y) (by omega) (by omega)
        have r2 := C.mono (i := i₀ + q + j) (j := i₀ + q + (j + 1)) (by omega) (by omega)
        have r3 := C.sigma (i := i₀ + q) (j := i₀ + q + (j + 1)) (by omega) (by omega)
        rw [ey, lm] at r1
        obtain ⟨n₀, e, c⟩ := S.back (f (i₀ + q + (j + 1))).line (by omega) (C.on (by omega))
          (by show L T A.law _ ≤ E; have := leL (i := i₀ + q + (j + 1)) (j := i₂) (by omega) h2; omega)
        have r4 : L T A.law (f (i₀ + q + (j + 1))).line = L T A.law n₀ + v := by rw [← e]; exact S.lo c
        obtain ⟨x, _, ex⟩ := C.initial W c.2.1 (i₀ + (j + 1)) (by omega) (by show L T A.law n₀ ≤ _; omega)
        have b1 := C.lt_of (i := i₀ + j) (j := x) (by omega) (by rw [ex]; omega)
        have b2 := C.lt_of (i := x) (j := i₀ + (j + 1)) (by omega) (by rw [ex]; omega)
        omega
      rw [← this]
      exact ⟨ey.symm, hy⟩
  have last := (track q (Nat.le_refl _)).2
  -- periods
  let P : Nat → Int := fun i => T.p (f (i₀ + i)).line
  have pp : ∀ i, i ≤ q → P (i + q) = P i := by
    intro i hi
    have := (track i hi).1
    show T.p (f (i₀ + (i + q))).line = T.p (f (i₀ + i)).line
    rw [show i₀ + (i + q) = i₀ + q + i by omega, ← this]
    exact (S.move _ (good i hi)).2.2.1
  have top : ∀ m, 0 < m → ∃ i, i < m ∧ ∀ j, j < m → P j ≤ P i := by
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
  obtain ⟨i, iq, max⟩ := top q (by omega)
  have max2 : ∀ j, j < 2 * q → P j ≤ P i := by
    intro j hj
    by_cases x : j < q
    · exact max j x
    · have := pp (j - q) (by omega)
      rw [show j - q + q = j by omega] at this
      rw [this]; exact max _ (by omega)
  have past : ∀ j, j < 2 * q → (f (i₀ + (j + 1))).past = P j :: (f (i₀ + j)).past := by
    intro j hj
    have := C.next (i₀ + j) (by omega)
    rw [show i₀ + (j + 1) = i₀ + j + 1 by omega, this]; rfl
  have G := Good3.range T A
  have sep : ∀ j, j < 2 * q → P j = P i →
      Sep T (f (i₀ + j)).line (f (i₀ + j + 1)).line (A.law.g (f (i₀ + j)).past (P i)) := by
    intro j hj e
    have := (C.step (i₀ + j) (by omega)).sep G
    rw [show T.p (f (i₀ + j)).line = P i from e] at this
    exact this
  refine core q (fun j => P j = P i) (fun j => cnt (f (i₀ + j)).past (P i)) ⟨i, iq, rfl⟩ ?_ ?_ ?_ ?_
  · intro j hj; show P (j + q) = P i ↔ P j = P i; rw [pp j (by omega)]
  · intro j hj e
    show cnt (f (i₀ + (j + 1))).past (P i) = _
    rw [past j hj, cnt_step (max2 j hj), if_pos e]
  · intro j hj e
    show cnt (f (i₀ + (j + 1))).past (P i) = _
    rw [past j hj, cnt_step (max2 j hj), if_neg e]; rfl
  · intro j hj e
    show ThreeGates.amended (cnt (f (i₀ + j)).past (P i)) = ThreeGates.amended (cnt (f (i₀ + (j + q))).past (P i))
    have st := C.step (i₀ + j) (by omega)
    have low := C.on (i := i₀ + j) (by omega)
    have lt := C.mono (i := i₀ + j) (j := i₀ + j + 1) (by omega) (by omega)
    have w := W.low (f (i₀ + j)).line (f (i₀ + j + 1)).line (fun e => st.leave.ne e.symm)
      (swap low (down st.on (Int.le_of_lt lt)))
    have gd := Good3.ge T A (f (i₀ + j)).past (P i)
    have a := tw _ _ (good j (by omega)) (good (j + 1) (by omega)) w _ gd (sep j (by omega) e)
    rw [(track j (by omega)).1] at a
    have x := (track (j + 1) (by omega)).1
    rw [x, show i₀ + q + (j + 1) = i₀ + (j + q) + 1 by omega, show i₀ + q + j = i₀ + (j + q) by omega] at a
    have e' : P (j + q) = P i := by rw [pp j (by omega)]; exact e
    have b := sep (j + q) (by omega) e'
    have st' := C.step (i₀ + (j + q)) (by omega)
    refine a.same sh ?_ (fun e => st'.leave.ne e.symm) (st'.ne_rev (C.on (by omega))) b
    show T.p (f (i₀ + (j + q) + 1)).line ≤ P (j + q)
    rw [e']
    by_cases x : j + q + 1 < 2 * q
    · exact max2 (j + q + 1) x
    · have : j + q + 1 = 1 * q + q := by omega
      show P (j + q + 1) ≤ P i
      rw [this, Nat.one_mul, pp q (Nat.le_refl _)]
      have := pp 0 (by omega)
      rw [Nat.zero_add] at this
      rw [this]; exact max 0 (by omega)

theorem Twin.congr (a : T.agree z u E) (vp : 0 ≤ v) (t : Twin T A z B E v h) : Twin T A u B E v h :=
  fun n m gn gm b g hg s => t n m (gn.congr (T.symm _ _ _ a) vp) (gm.congr (T.symm _ _ _ a) vp) b g hg s

include W in
/-- **Two targets that show the same five laps of a later line are read alike.** -/
theorem five_value (sh : Sharp T A.e) (F : Five T A.law z o v B) (hB : B ≤ o + 2 * v)
    (S : Shift T A.law z B (o + 5 * v) v h) (tw : Twin T A z B (o + 5 * v) v h)
    (a : T.agree z u (o + 5 * v)) : value T A.law φ z = value T A.law φ u := by
  apply Classical.byContradiction
  intro ne
  have vp := F.pos
  have oB := F.from_o
  rcases value_fork W a (by have := F.dep; omega) ne with ⟨n, r, on, D⟩ | ⟨x, y, xy, r⟩
  · have m := F.mark n on (by have := F.dep; unfold Root at r; omega)
    exact F.lap₄ n on (Int.le_of_lt (Int.lt_of_not_ge m))
  -- both targets have the window
  have FX : Five T A.law x o v B ∧ Shift T A.law x B (o + 5 * v) v h ∧ Twin T A x B (o + 5 * v) v h ∧
      T.agree x y (o + 5 * v) := by
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨F, S, tw, a⟩
    · exact ⟨F.congr hB a, S.congr a (Int.le_of_lt vp), tw.congr a (Int.le_of_lt vp), T.symm _ _ _ a⟩
  clear F S tw a ne xy
  obtain ⟨F, S, tw, a⟩ := FX
  have two : ∀ {k f i}, Chain T A.law x k f → i ≤ k → L T A.law (f i).line ≤ o + 5 * v →
      o + 3 * v < T.σ (f i).line → False := by
    intro k f i C ik fit s3
    obtain ⟨n₁, e1, g1⟩ := S.back (f i).line (by omega) (C.on ik) fit
    have l1 : L T A.law (f i).line = L T A.law n₁ + v := by rw [← e1]; exact S.lo g1
    have s1 : T.σ (f i).line = T.σ n₁ + v := by rw [← e1]; exact (S.move _ g1).1
    obtain ⟨n₂, e2, g2⟩ := S.back n₁ (F.seen n₁ (by omega) g1.2.1 (by show L T A.law n₁ ≤ _; omega)) g1.2.1
      (by show L T A.law n₁ ≤ _; omega)
    have l2 : L T A.law n₁ = L T A.law n₂ + v := by rw [← e2]; exact S.lo g2
    obtain ⟨j₁, a1, b1⟩ := C.initial W g1.2.1 i ik (by show L T A.law n₁ ≤ _; omega)
    obtain ⟨j₂, a2, b2⟩ := C.initial W g2.2.1 i ik (by show L T A.law n₂ ≤ _; omega)
    exact C.rounds W sh S tw vp (i₀ := j₂) (i₁ := j₁) (i₂ := i) ik (by rw [b2]; exact g2)
      (by rw [b1]; exact g1) (by rw [b2, b1]; exact e2) (by rw [b1]; exact e1) fit (by omega) (by omega)
  rcases r with ⟨k, f, C, k0, fit, on⟩ | ⟨k, f, n, C, fit, off, on, far, st⟩
  · exact two C (Nat.le_refl _) fit (by have := F.lap₄ _ on; omega)
  have s4 := F.lap₄ n on
  have b3 : o + 3 * v < T.b n := Int.lt_of_not_ge fun le => by have := F.mark n on le; omega
  have low := C.on (i := k) (Nat.le_refl _)
  have bn : T.agree x (T.e (f k).line) (T.b n) := by
    rcases st with st | st
    · exact st.leave.born
    · have b := st.leave.born
      have : T.b n ≤ o + 5 * v := by
        apply Int.le_of_not_gt
        intro g
        exact off (T.trans _ _ _ _ a (down b (by omega)))
      exact T.trans _ _ _ _ (down a this) b
  have s2 := F.lap₂ (f k).line (down bn (by omega))
  have sB := F.seen (f k).line (by omega) low fit
  have L4 : o + 4 * v < L T A.law (f k).line := by
    apply Int.lt_of_not_ge
    intro le
    have g : Good T A.law x B (o + 5 * v) v (f k).line := ⟨by omega, low, by show L T A.law _ + v ≤ _; omega⟩
    have m := S.move _ g
    have lh : L T A.law (h (f k).line) = L T A.law (f k).line + v := S.lo g
    have oh : T.agree x (T.e (h (f k).line)) (L T A.law (h (f k).line)) := by rw [lh]; exact m.2.2.2
    have w := W.low (h (f k).line) n (fun e => by rw [e] at lh; omega)
      (swap oh (down on (by show L T A.law (h (f k).line) ≤ _; omega)))
    have x1 := down bn w
    have dh := d_le_L (T := T) (Γ := A.law) (h (f k).line)
    have dk := d_le_L (T := T) (Γ := A.law) (f k).line
    have : h (f k).line = (f k).line := by
      by_cases y : T.cut (h (f k).line) T.d ≤ L T A.law (f k).line
      · exact T.same (swap (down oh (by omega)) low) y dk
      · exact T.same (swap (down oh dh) x1) (Int.le_refl _) (by omega)
    rw [this] at lh; omega
  exact two C (Nat.le_refl _) fit (by have := F.lap₃ _ (down low (Int.le_of_lt L4)); omega)

end Gates
