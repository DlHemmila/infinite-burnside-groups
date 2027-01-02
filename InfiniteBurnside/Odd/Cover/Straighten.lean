import InfiniteBurnside.Odd.Frame.TwoLaws.Unique

/-!
# Straightening a pair whose wrong lines are only a little too far

`o` is a fixed point and `z` a moving one. A line is wrong (`Viol`) if it sees more than half a turn between them, and here every wrong line sees at most `lam`
more (`Light`). One turn at a wrong line then leaves more than `a` at it, and it does not change the other gaps. So the wrong lines are corrected one by one.

Let `F` be the first wrong line and `E` the last one. `F` stays in place, and `E` is carried along to a line `G`. When all lines are corrected, `z` has become the
point `b` that is tight for `o`, and (`straighten`)
* the gap at `F` has changed its sign, and the gap at `G` has the opposite sign of the one at `E`. Both are still more than `a`.
* `F = G`, or `F` still comes before `G` on the way from `o` to `b`.

Only the two laws of the projections are used.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Sharp
variable {α : Type} {P : Proj α} {o z b U V F E X Y : α} {k : Int}

/-- Every wrong line sees at most `lam` more than half a turn. -/
def Proj.Light (P : Proj α) (o z : α) : Prop := ∀ V, P.Viol o z V → P.d V o z ≤ P.H + P.lam

theorem Proj.Viol.trans (no : ¬ P.line o) (x : P.Viol o z X) (y : P.Viol o z Y) (v : P.Viol o z V) (XV : X ≠ V) (XY : X ≠ Y) (YV : Y ≠ V)
    (h : P.Lt o z X Y) (h' : P.Lt o z Y V) : P.Lt o z X V := by
  have size := P.sizes
  have big := y.2.2
  have s1 := P.S X Y V x.1 y.1 XY XV.symm YV.symm (by arith)
  have s2 := P.S V Y X v.1 y.1 YV.symm XV XY (by arith)
  constructor
  · rw [← s1]; exact h.1
  · rw [← s2]; exact h'.2

/-- There is a last wrong line. -/
theorem Proj.exists_last (no : ¬ P.line o) (v : P.Viol o z V) : ∃ E, P.Viol o z E ∧ ∀ U, P.Viol o z U → U ≠ E → P.Lt o z U E := by
  classical
  obtain ⟨xs, fin⟩ := Rot.finite (P := P) o z no
  suffices h : ∀ l : List α, ∃ E, P.Viol o z E ∧ ∀ U, P.Viol o z U → U ∈ l → U ≠ E → P.Lt o z U E by
    obtain ⟨E, e, h⟩ := h xs
    exact ⟨E, e, fun U u => h U u (fin U u)⟩
  intro l
  induction l with
  | nil => exact ⟨V, v, fun U _ m => by cases m⟩
  | cons W l ih =>
    obtain ⟨E, e, h⟩ := ih
    by_cases w : P.Viol o z W ∧ W ≠ E ∧ P.Lt o z E W
    · obtain ⟨w, ne, lt⟩ := w
      refine ⟨W, w, fun U u m n => ?_⟩
      rcases List.mem_cons.mp m with m | m
      · exact (n m).elim
      by_cases ue : U = E
      · rw [ue]; exact lt
      · exact u.trans no e w n ue ne.symm (h U u m ue) lt
    · refine ⟨E, e, fun U u m n => ?_⟩
      rcases List.mem_cons.mp m with m | m
      · subst m
        rcases u.cmp no e n with c | c
        · exact c
        · exact (w ⟨u, n, c⟩).elim
      · exact h U u m n

/-- There is a first wrong line. -/
theorem Proj.exists_first (no : ¬ P.line o) (v : P.Viol o z V) : ∃ F, P.Viol o z F ∧ ∀ U, P.Viol o z U → U ≠ F → P.Lt o z F U := by
  classical
  obtain ⟨xs, fin⟩ := Rot.finite (P := P) o z no
  suffices h : ∀ l : List α, ∃ F, P.Viol o z F ∧ ∀ U, P.Viol o z U → U ∈ l → U ≠ F → P.Lt o z F U by
    obtain ⟨E, e, h⟩ := h xs
    exact ⟨E, e, fun U u => h U u (fin U u)⟩
  intro l
  induction l with
  | nil => exact ⟨V, v, fun U _ m => by cases m⟩
  | cons W l ih =>
    obtain ⟨E, e, h⟩ := ih
    by_cases w : P.Viol o z W ∧ W ≠ E ∧ P.Lt o z W E
    · obtain ⟨w, ne, lt⟩ := w
      refine ⟨W, w, fun U u m n => ?_⟩
      rcases List.mem_cons.mp m with m | m
      · exact (n m).elim
      by_cases ue : U = E
      · rw [ue]; exact lt
      · exact w.trans no e u (Ne.symm n) ne (Ne.symm ue) lt (h U u m ue)
    · refine ⟨E, e, fun U u m n => ?_⟩
      rcases List.mem_cons.mp m with m | m
      · subst m
        rcases u.cmp no e n with c | c
        · exact (w ⟨u, n, c⟩).elim
        · exact c
      · exact h U u m n

namespace Rot
variable (R : Rot P)

/-- A product of turns about lines. -/
inductive Carry : (α → α) → Prop where
  | one : Carry id
  | step (M : α) (k : Int) {f : α → α} : P.line M → Carry f → Carry (fun x => R.rot M k (f x))

theorem Carry.after {f : α → α} (c : R.Carry f) (M : α) (k : Int) (l : P.line M) : R.Carry (fun x => f (R.rot M k x)) := by
  induction c with
  | one => exact .step M k l .one
  | step N j l' _ ih => exact .step N j l' ih

/-- The wrong line `U` is corrected. -/
structure Turned (o z U : α) (k : Int) : Prop where
  viol : P.Viol o z U
  big : P.a < P.d U o (R.rot U k z)
  small : P.d U o (R.rot U k z) < P.H

theorem Light.turn (no : ¬ P.line o) (v : P.Viol o z U) (l : P.Light o z) : ∃ k, R.Turned o z U k := by
  obtain ⟨k, h1, h2⟩ := R.light no v (l U v)
  exact ⟨k, v, h1, h2⟩

variable {R}

/-- The corrected gap has the opposite sign. -/
theorem Turned.flip (t : R.Turned o z U k) (l : P.Light o z) :
    (P.p U o < P.p U z ∧ P.p U (R.rot U k z) + P.a < P.p U o) ∨ (P.p U z < P.p U o ∧ P.p U o + P.a < P.p U (R.rot U k z)) := by
  have size := P.sizes
  have sh := R.shift U k z t.viol.1 t.viol.2.1.symm
  have far := t.viol.2.2
  have near := l U t.viol
  have b := t.big
  have s := t.small
  by_cases c0 : k = 0
  · subst c0; rw [Int.zero_mul] at sh; arith
  by_cases c1 : 1 ≤ k
  · have m := Int.mul_le_mul_of_nonneg_right c1 (show 0 ≤ 2 * P.H by omega)
    rw [Int.one_mul] at m
    arith
  · have m := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ 2 * P.H by omega)
    rw [Int.neg_mul, Int.one_mul] at m
    arith

/-- A later wrong line is carried along, and its signed gap with it. -/
theorem Turned.later (no : ¬ P.line o) (t : R.Turned o z U k) (v : P.Viol o z V) (ne : U ≠ V) (lt : P.Lt o z U V) :
    P.Viol o (R.rot U k z) (R.rot U k V) ∧ R.rot U k V ≠ U ∧
      P.p (R.rot U k V) o - P.p (R.rot U k V) (R.rot U k z) = P.p V o - P.p V z ∧
      P.p U (R.rot U k V) = P.p U (R.rot U k z) ∧ P.p (R.rot U k V) U = P.p (R.rot U k V) o := by
  have size := P.sizes
  have lU := t.viol.1
  have lV := v.1
  have b := t.big
  have far := v.2.2
  have lV' : P.line (R.rot U k V) := (R.line_iff U k V lU).mpr lV
  have n' : R.rot U k V ≠ U := R.rot_ne lU ne.symm
  have zU := t.viol.2.1.symm
  have sh1 := R.shift U k V lU ne.symm
  have sh2 := R.shift U k z lU zU
  have e1 : P.p U (R.rot U k V) = P.p U (R.rot U k z) := by rw [sh1, sh2, lt.1]
  have e2 := P.S (R.rot U k V) U o lV' lU n' (P.line_ne no lV') (P.line_ne no lU) (by rw [e1]; arith)
  obtain ⟨c, hc⟩ := R.equi U k V lU lV
  have h1 := hc U ne
  have h2 := hc z v.2.1.symm
  rw [R.fix U k lU] at h1
  have e3 := lt.2
  have gap : P.p (R.rot U k V) o - P.p (R.rot U k V) (R.rot U k z) = P.p V o - P.p V z := by omega
  exact ⟨⟨lV', fun e => v.2.1 (R.inj lU e), by arith⟩, n', gap, e1, e2⟩

/-- An earlier wrong line stays, and its prices do not change. -/
theorem Turned.earlier (no : ¬ P.line o) (t : R.Turned o z U k) (lV : P.line V) (ne : V ≠ U) (Vz : V ≠ R.rot U k z) (h1 : P.p V U = P.p V z)
    (h2 : P.p U V = P.p U o) : P.p V (R.rot U k z) = P.p V z := by
  have b := t.big
  have s := P.S V U (R.rot U k z) lV t.viol.1 ne Vz.symm (R.rot_ne t.viol.1 t.viol.2.1.symm) (by rw [h2]; arith)
  rw [← s, h1]

/-- Every wrong line after the turn comes from another one before it. -/
theorem Turned.old (no : ¬ P.line o) (t : R.Turned o z U k) (v : P.Viol o (R.rot U k z) V) :
    ∃ W, P.Viol o z W ∧ W ≠ U ∧ R.move o U k W = V ∧ P.d V o (R.rot U k z) = P.d W o z :=
  R.exact_old no t.viol t.big t.small v

theorem Turned.light (no : ¬ P.line o) (t : R.Turned o z U k) (l : P.Light o z) : P.Light o (R.rot U k z) := by
  intro V v
  obtain ⟨W, w, _, _, e⟩ := t.old no v
  rw [e]; exact l W w

theorem move_before (h : P.p U V = P.p U o) : R.move o U k V = V := by unfold move; rw [if_pos h]
theorem Turned.move_after (t : R.Turned o z U k) (h : P.p U V = P.p U z) : R.move o U k V = R.rot U k V := by
  have := t.viol.2.2; have := P.sizes
  unfold move; rw [if_neg (by rw [h]; arith)]

/-- **The last wrong line stays the last one.** -/
theorem Turned.last (no : ¬ P.line o) (nz : ¬ P.line z) (t : R.Turned o z U k) (e : P.Viol o z E) (UE : U ≠ E)
    (last : ∀ W, P.Viol o z W → W ≠ E → P.Lt o z W E) :
    ∀ V, P.Viol o (R.rot U k z) V → V ≠ R.rot U k E → P.Lt o (R.rot U k z) V (R.rot U k E) := by
  intro V v ne
  have size := P.sizes
  have b := t.big
  have lU := t.viol.1
  obtain ⟨W, w, WU, m, _⟩ := t.old no v
  obtain ⟨e', eU, gap, r1, r2⟩ := t.later no e UE (last U t.viol UE)
  have nz' : ¬ P.line (R.rot U k z) := fun l => nz ((R.line_iff U k z lU).mp l)
  rcases w.cmp no t.viol WU with c | c
  · rw [move_before c.2] at m
    subst m
    have s1 := P.S W U (R.rot U k E) w.1 lU WU ne.symm eU (by rw [c.2, r1]; arith)
    have s2 := P.S W U (R.rot U k z) w.1 lU WU v.2.1.symm (R.rot_ne lU t.viol.2.1.symm) (by rw [c.2]; arith)
    have s3 := P.S (R.rot U k E) U W e'.1 lU eU ne WU (by rw [c.2, r1]; arith)
    exact ⟨by rw [← s1, s2], by rw [← s3, r2]⟩
  · rw [t.move_after c.1] at m
    subst m
    have WE : W ≠ E := fun h => ne (by rw [h])
    have lt := last W w WE
    obtain ⟨c1, h1⟩ := R.equi U k W lU w.1
    obtain ⟨c2, h2⟩ := R.equi U k E lU e.1
    have a1 := h1 E WE.symm
    have a2 := h1 z w.2.1.symm
    have a3 := h2 W WE
    have a4 := h2 U UE
    rw [R.fix U k lU] at a4
    have l1 := lt.1
    have l2 := lt.2
    have l3 := (last U t.viol UE).2
    exact ⟨by omega, by omega⟩

/-- A corrected line `F`, which comes before every wrong line. -/
structure Settled (P : Proj α) (o z F : α) : Prop where
  line : P.line F
  big : P.a < P.d F o z
  before : ∀ V, P.Viol o z V → F ≠ V ∧ P.Lt o z F V

theorem Settled.turn (no : ¬ P.line o) (nz : ¬ P.line z) (s : Settled P o z F) (t : R.Turned o z U k) :
    Settled P o (R.rot U k z) F ∧ P.p F (R.rot U k z) = P.p F z := by
  have b := t.big
  have lU := t.viol.1
  have nz' : ¬ P.line (R.rot U k z) := fun l => nz ((R.line_iff U k z lU).mp l)
  obtain ⟨FU, lt⟩ := s.before U t.viol
  have Fz : F ≠ R.rot U k z := fun e => nz' (e ▸ s.line)
  have same := t.earlier no s.line FU Fz lt.1 lt.2
  refine ⟨⟨s.line, by have := s.big; arith, fun V v => ?_⟩, same⟩
  obtain ⟨W, w, WU, m, _⟩ := t.old no v
  rcases w.cmp no t.viol WU with c | c
  · rw [move_before c.2] at m
    subst m
    obtain ⟨FW, h⟩ := s.before W w
    exact ⟨FW, by rw [same]; exact h.1, h.2⟩
  · rw [t.move_after c.1] at m
    obtain ⟨v', VU, _, r1, r2⟩ := t.later no w WU.symm c
    rw [m] at v' VU r1 r2
    have FV : F ≠ V := by
      rintro rfl
      have := lt.2
      have := P.sizes
      arith
    have s1 := P.S F U V s.line lU FU FV.symm VU (by rw [lt.2, r1]; arith)
    have s2 := P.S V U F v.1 lU VU FV FU (by rw [lt.2, r1]; arith)
    exact ⟨FV, by rw [← s1, lt.1, same], by rw [← s2, r2]⟩

/-- The signs at the last line `G`, compared with `E` before. -/
def Flipped (P : Proj α) (o z b E G : α) : Prop :=
  (P.p E o < P.p E z ∧ P.p G b + P.a < P.p G o) ∨ (P.p E z < P.p E o ∧ P.p G o + P.a < P.p G b)

/-- After the last turn. -/
theorem Turned.finish (no : ¬ P.line o) (nz : ¬ P.line z) (t : R.Turned o z E k) (only : ∀ V, P.Viol o z V → V = E)
    (orb : R.Orbit z b) (tight : P.Tight o b) : R.rot E k z = b := by
  have lE := t.viol.1
  have orb' : R.Orbit (R.rot E k z) b := .step E (-k) lE (by rw [R.back' lE]; exact orb)
  have nz' : ¬ P.line (R.rot E k z) := fun l => nz ((R.line_iff E k z lE).mp l)
  have t' : P.Tight o (R.rot E k z) := by
    intro X lX ne
    have tie := R.no_tie lX (P.line_ne no lX) ne.symm
    apply Classical.byContradiction
    intro big
    obtain ⟨W, w, ne', _⟩ := t.old no (V := X) ⟨lX, ne, by omega⟩
    exact ne' (only W w)
  obtain ⟨_, _, _, uniq⟩ := R.representative no nz'
  exact (uniq _ (.refl _) t').trans (uniq _ orb' tight).symm

/-- All remaining wrong lines are corrected, behind a settled line. -/
theorem settle (no : ¬ P.line o) (n : Nat) : ∀ (z E : α) (N : List α), ¬ P.line z → (∀ V, P.Viol o z V → V ∈ N) → N.length ≤ n → P.Light o z →
    P.Viol o z E → (∀ W, P.Viol o z W → W ≠ E → P.Lt o z W E) → R.Orbit z b → P.Tight o b → Settled P o z F →
    ∃ f, R.Carry f ∧ f z = b ∧ P.p F b = P.p F z ∧ F ≠ f E ∧ P.line (f E) ∧ P.Lt o b F (f E) ∧ Flipped P o z b E (f E) := by
  classical
  induction n with
  | zero =>
    intro z E N _ cov len _ e _ _ _ _
    have := List.length_pos_of_mem (cov E e); omega
  | succ n ih =>
    intro z E N nz cov len light e last orb tight st
    by_cases more : ∃ U, P.Viol o z U ∧ U ≠ E
    · obtain ⟨U, u, UE⟩ := more
      obtain ⟨k, t⟩ := Light.turn R no u light
      have lU := u.1
      obtain ⟨e', _, gap, _, _⟩ := t.later no e UE (last U u UE)
      obtain ⟨st', same⟩ := st.turn no nz t
      have orb' : R.Orbit (R.rot U k z) b := .step U (-k) lU (by rw [R.back' lU]; exact orb)
      have len' : ((N.erase U).map (R.move o U k)).length ≤ n := by
        rw [List.length_map]; have := length_erase_lt (cov U u); omega
      obtain ⟨f, c, fz, pF, ne, lG, lt, fl⟩ := ih (R.rot U k z) (R.rot U k E) ((N.erase U).map (R.move o U k))
        (fun l => nz ((R.line_iff U k z lU).mp l))
        (fun V v => by
          obtain ⟨W, w, WU, m, _⟩ := t.old no v
          exact List.mem_map.mpr ⟨W, (List.mem_erase_of_ne WU).mpr (cov W w), m⟩)
        len' (t.light no light) e' (t.last no nz e UE last) orb' tight st'
      refine ⟨_, c.after R U k lU, fz, pF.trans same, ne, lG, lt, ?_⟩
      unfold Flipped at fl ⊢
      omega
    · have only : ∀ V, P.Viol o z V → V = E := fun V v => Classical.byContradiction fun h => more ⟨V, v, h⟩
      obtain ⟨k, t⟩ := Light.turn R no e light
      have fin := t.finish no nz only orb tight
      obtain ⟨_, same⟩ := st.turn no nz t
      obtain ⟨FE, lt⟩ := st.before E e
      have fl := t.flip light
      refine ⟨_, .step E k e.1 .one, fin, by rw [← fin]; exact same, ?_, ?_, ?_, ?_⟩
      · show F ≠ R.rot E k E; rw [R.fix E k e.1]; exact FE
      · show P.line (R.rot E k E); rw [R.fix E k e.1]; exact e.1
      · show P.Lt o b F (R.rot E k E)
        rw [R.fix E k e.1, ← fin]
        exact ⟨by rw [same]; exact lt.1, lt.2⟩
      · show Flipped P o z b E (R.rot E k E)
        rw [R.fix E k e.1, ← fin]
        exact fl

/-- **Straightening.** -/
theorem straighten (no : ¬ P.line o) (nz : ¬ P.line z) (light : P.Light o z) (orb : R.Orbit z b) (tight : P.Tight o b) (ne : z ≠ b) :
    ∃ F E f, R.Carry f ∧ f z = b ∧ P.Viol o z F ∧ P.Viol o z E ∧ P.line (f E) ∧ Flipped P o z b F F ∧ Flipped P o z b E (f E) ∧
      (F = f E ∨ (F ≠ f E ∧ P.Lt o b F (f E))) := by
  classical
  have some : ∃ V, P.Viol o z V := by
    apply Classical.byContradiction
    intro none
    have t : P.Tight o z := by
      intro X lX h
      have tie := R.no_tie lX (P.line_ne no lX) h.symm
      apply Classical.byContradiction
      intro big
      exact none ⟨X, lX, h, by omega⟩
    obtain ⟨_, _, _, uniq⟩ := R.representative no nz
    exact ne ((uniq _ (.refl _) t).trans (uniq _ orb tight).symm)
  obtain ⟨V, v⟩ := some
  obtain ⟨F, hF, first⟩ := P.exists_first no v
  obtain ⟨E, hE, last⟩ := P.exists_last no v
  obtain ⟨k, t⟩ := Light.turn R no hF light
  have lF := hF.1
  have fl := t.flip light
  by_cases FE : F = E
  · subst FE
    have only : ∀ V, P.Viol o z V → V = F := by
      intro V v
      apply Classical.byContradiction
      intro h
      have a1 := first V v h
      have a2 := last V v h
      have := v.2.2; have := P.sizes
      have e1 := a1.2; have e2 := a2.1
      arith
    have fin := t.finish no nz only orb tight
    refine ⟨F, F, _, .step F k lF .one, fin, hF, hF, ?_, ?_, ?_, .inl (R.fix F k lF).symm⟩
    · show P.line (R.rot F k F); rw [R.fix F k lF]; exact lF
    · rw [← fin]; exact fl
    · show Flipped P o z b F (R.rot F k F)
      rw [R.fix F k lF, ← fin]; exact fl
  · obtain ⟨xs, fin⟩ := finite (P := P) o (R.rot F k z) no
    have nz' : ¬ P.line (R.rot F k z) := fun l => nz ((R.line_iff F k z lF).mp l)
    obtain ⟨e', _, gap, _, _⟩ := t.later no hE FE (first E hE (Ne.symm FE))
    have orb' : R.Orbit (R.rot F k z) b := .step F (-k) lF (by rw [R.back' lF]; exact orb)
    have st : Settled P o (R.rot F k z) F := by
      refine ⟨lF, t.big, fun V v => ?_⟩
      obtain ⟨W, w, WF, m, _⟩ := t.old no v
      have lt := first W w WF
      rw [t.move_after lt.1] at m
      obtain ⟨_, n', _, r1, r2⟩ := t.later no w WF.symm lt
      rw [m] at n' r1 r2
      exact ⟨n'.symm, r1, r2⟩
    obtain ⟨f, c, fz, pF, n1, lG, lt, fl'⟩ := settle (R := R) (F := F) no xs.length (R.rot F k z) (R.rot F k E) xs nz' (fun V v => fin V v) (Nat.le_refl _)
      (t.light no light) e' (t.last no nz hE FE last) orb' tight st
    refine ⟨F, E, _, c.after R F k lF, fz, hF, hE, lG, ?_, ?_, .inr ⟨n1, lt⟩⟩
    · unfold Flipped
      rw [pF]; exact fl
    · unfold Flipped at fl' ⊢
      omega

end Rot
end Sharp
