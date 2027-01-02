import InfiniteBurnside.Odd.Frame.Burnside.Paths.Runs

set_option autoImplicit false

/-!
# Recognizing a line from a long overlap

Current laps are unbordered representatives of primitive circles.
A mark of one current line determines its phase and cannot occur on
a different current line. Every visible later lap contains a current
mark, so a current line cannot carry a whole later lap either.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

namespace Line

variable {O : Old S}

/-- Every stretch of a line lies in a power of its lap. -/
theorem seg_in_pow (ℓ : Line O) (i : Int) (n : Nat) :
    ∃ (k : Nat) (X Y : List A), wpow ℓ.V k = X ++ seg ℓ.lab i n ++ Y := by
  let c : Nat := (-i).toNat
  have hc1 : c ≤ c * ℓ.p := Nat.le_mul_of_pos_right c ℓ.p_pos
  have hcast : ((c * ℓ.p : Nat) : Int) = (c : Int) * ℓ.p := Int.natCast_mul c ℓ.p
  have e1 : seg ℓ.lab (i + (c : Int) * ℓ.p) n = seg ℓ.lab i n := seg_per ℓ.per i c n
  obtain ⟨jn, hjn⟩ : ∃ jn : Nat, (jn : Int) = i + (c : Int) * ℓ.p :=
    ⟨(i + (c : Int) * ℓ.p).toNat, by lomega⟩
  let k : Nat := jn + n
  have hk1 : k ≤ k * ℓ.p := Nat.le_mul_of_pos_right k ℓ.p_pos
  obtain ⟨r, hr⟩ : ∃ r : Nat, k * ℓ.p = jn + (n + r) := ⟨k * ℓ.p - jn - n, by lomega⟩
  have e3 : (0 : Int) + jn = i + (c : Int) * ℓ.p := by lomega
  refine ⟨k, seg ℓ.lab 0 jn, seg ℓ.lab (i + (c : Int) * ℓ.p + n) r, ?_⟩
  unfold V
  rw [← seg_pow ℓ.per, hr, seg_add, seg_add, e3, e1, List.append_assoc]

/-- A mark of the line, as a reading from a phase position. -/
theorem seg_mark (ℓ : Line O) {q : Int} (hq : ℓ.Phase q) :
    seg ℓ.lab q (O.d * ℓ.p) = wpow ℓ.V O.d := by
  have h := ℓ.sg_mark hq
  have e : q + O.d * (ℓ.p : Int) = q + ((O.d * ℓ.p : Nat) : Int) := by lomega
  rw [e, sg_eq_seg] at h
  exact h

end Line

/-- The laps of the rank being filled, with the rank conditions on
them and about the laps of the later ranks. -/
structure Ranks (O : Old S) where
  clean : ∀ P T Q : List A, O.Pref (P ++ T ++ Q) → T = S.winv T → T = []
  /-- the current laps: those of the rank being filled whose mark occurs -/
  Cur : List A → Prop
  cur_lap : ∀ U, Cur U → O.Lap U
  cur_inv : ∀ U, Cur U → Cur (S.winv U)
  /-- a lap has no border -/
  unbordered : ∀ U, O.Lap U → ∀ X Y Y', X ≠ [] → Y ≠ [] → U = X ++ Y → U = Y' ++ X → False
  /-- one lap for each circle and direction -/
  one_phase : ∀ X Y, O.Lap (X ++ Y) → O.Lap (Y ++ X) → X ++ Y = Y ++ X
  /-- a current mark is not on the periodic sequence of a longer current lap -/
  shorter : ∀ U V, Cur U → Cur V → U.length < V.length →
    ∀ k X Y, wpow V k ≠ X ++ wpow U O.d ++ Y
  /-- a lap that is not current, whose mark occurs, has a current mark inside -/
  descend : ∀ U, O.Lap U → ¬ Cur U → ∀ w X Y, O.Pref w → w = X ++ wpow U O.d ++ Y →
    ∃ V P Q, Cur V ∧ U = P ++ wpow V O.d ++ Q

namespace Ranks

variable {O : Old S} (R : Ranks O) {ℓ m : Line O}

include R in
/-- The letters of a line have no period shorter than the lap. -/
theorem least (ℓ : Line O) {r : Nat} (h0 : 0 < r) (hr : r < ℓ.p) :
    ¬ Per ℓ.lab (r : Int) := by
  intro hper
  obtain ⟨d, hd⟩ : ∃ d, ℓ.p = d + r := ⟨ℓ.p - r, by lomega⟩
  have e1 : ℓ.V = seg ℓ.lab 0 d ++ seg ℓ.lab (0 + d) r := by
    unfold Line.V
    rw [hd, seg_add]
  have e2 : ℓ.V = seg ℓ.lab 0 r ++ seg ℓ.lab 0 d := by
    unfold Line.V
    have e3 : ℓ.p = r + d := by lomega
    rw [e3, seg_add]
    have e4 := seg_per hper 0 1 d
    rw [Int.one_mul] at e4
    rw [e4]
  exact R.unbordered ℓ.V ℓ.lapV _ _ _ (seg_ne_nil _ _ (by lomega)) (seg_ne_nil _ _ h0) e1 e2

include R in
/-- Two lines that are the same path have the same period, and their phase
vertices agree because equal primitive sequences determine the phase. -/
theorem letters_phase {s : Int} (h : ∀ i, m.lab i = ℓ.lab (i + s)) : m.p = ℓ.p ∧ ℓ.Phase s := by
  have hp : m.p = ℓ.p := by
    rcases Nat.lt_trichotomy m.p ℓ.p with hlt | heq | hgt
    · exfalso
      apply R.least ℓ m.p_pos hlt
      intro i
      have h1 := h (i - s + m.p)
      have h2 := h (i - s)
      have e1 : i - s + (m.p : Int) + s = i + m.p := by lomega
      have e2 : i - s + s = i := by lomega
      rw [e1] at h1
      rw [e2] at h2
      rw [← h1, ← h2]
      exact m.per (i - s)
    · exact heq
    · exfalso
      apply R.least m ℓ.p_pos hgt
      intro i
      have e1 : i + (ℓ.p : Int) + s = i + s + ℓ.p := by lomega
      rw [h, h, e1]
      exact ℓ.per (i + s)
  refine ⟨hp, ?_⟩
  have hpp := ℓ.p_pos
  obtain ⟨r, k, hr0, hr1, hsk⟩ := window (n := (ℓ.p : Int)) (by lomega) 0 s
  by_cases hz : r = 0
  · exact ⟨k, by lomega⟩
  · exfalso
    obtain ⟨rn, hrn⟩ : ∃ rn : Nat, (rn : Int) = r := ⟨r.toNat, by lomega⟩
    obtain ⟨d, hd⟩ : ∃ d, ℓ.p = rn + d := ⟨ℓ.p - rn, by lomega⟩
    -- the lap of `m` is a rotation of the lap of `ℓ`
    have eℓ : ℓ.V = seg ℓ.lab 0 rn ++ seg ℓ.lab (0 + rn) d := by
      unfold Line.V
      rw [hd, seg_add]
    have em : m.V = seg ℓ.lab (0 + rn) d ++ seg ℓ.lab 0 rn := by
      unfold Line.V
      rw [hp]
      have e1 : seg m.lab 0 ℓ.p = seg ℓ.lab ((0 + rn) + k * ℓ.p) ℓ.p := by
        apply seg_congr
        intro i _
        have h1 := h (0 + i)
        have e2 : (0 : Int) + i + s = (0 + rn) + k * ℓ.p + i := by lomega
        rw [e2] at h1
        exact h1
      have e3 : ℓ.p = d + rn := by lomega
      have e4 := seg_per ℓ.per 0 1 rn
      rw [Int.one_mul] at e4
      have e5 : (0 : Int) + rn + d = 0 + ℓ.p := by lomega
      rw [e1, seg_per ℓ.per]
      conv => lhs; rw [e3, seg_add, e5, e4]
    have hLap1 : O.Lap (seg ℓ.lab 0 rn ++ seg ℓ.lab (0 + rn) d) := by
      rw [← eℓ]
      exact ℓ.lapV
    have hLap2 : O.Lap (seg ℓ.lab (0 + rn) d ++ seg ℓ.lab 0 rn) := by
      rw [← em]
      exact m.lapV
    have hcomm := R.one_phase _ _ hLap1 hLap2
    exact R.unbordered ℓ.V ℓ.lapV _ _ _ (seg_ne_nil _ _ (by lomega))
      (seg_ne_nil _ _ (by lomega)) eℓ (eℓ.trans hcomm)

include R in
theorem shift_phase {s : Int} (h : Line.Shift ℓ m s) : m.p = ℓ.p ∧ ℓ.Phase s :=
  R.letters_phase h.2

include R in
/-- A line is not its own reverse: the lap would be its own inverse. -/
theorem not_shift_rev (ℓ : Line O) (s : Int) : ¬ Line.Shift ℓ ℓ.rev s := by
  intro h
  obtain ⟨hp, u, hu⟩ := R.shift_phase h
  have hV : ℓ.rev.V = ℓ.V := by
    unfold Line.V
    rw [hp]
    apply seg_congr
    intro i _
    rw [h.2, hu, ℓ.per.add_mul]
  rw [ℓ.rev_V] at hV
  exact ℓ.crossV.winv_ne ℓ.lapV hV

/-- A mark of a current line does not lie on a different current line. -/
theorem no_mark_on (hℓ : R.Cur ℓ.V) (hm : R.Cur m.V) (hd : ∀ s, ¬ Line.Shift ℓ m s)
    {q c' : Int} (hq : ℓ.Phase q) : ¬ Line.Runs ℓ m q c' (O.d * ℓ.p) := by
  intro hr
  by_cases hlt : ℓ.p < m.p
  · obtain ⟨k, X, Y, hk⟩ := m.seg_in_pow c' (O.d * ℓ.p)
    rw [← hr.2, ℓ.seg_mark hq] at hk
    refine R.shorter ℓ.V m.V hℓ hm ?_ k X Y hk
    rw [ℓ.length_V, m.length_V]
    exact hlt
  · have hp := ℓ.p_pos
    have hr2 : Line.Runs ℓ m q c' (ℓ.p + m.p) := hr.mono (by lomega)
    exact hd _ hr2.shift

/-- A lap of a later rank does not lie on a current line.  It has a
current mark inside, which is not shorter than the lap of the line, so the
period of the line would be a border of the later lap. -/
theorem later_not_on (hℓ : R.Cur ℓ.V) {U w X Y : List A} (hU : O.Lap U) (hnc : ¬ R.Cur U)
    (hw : O.Pref w) (d : w = X ++ wpow U O.d ++ Y) (c : Int) : seg ℓ.lab c U.length ≠ U := by
  intro hc
  obtain ⟨V, P, Q, hV, hUV⟩ := R.descend U hU hnc w X Y hw d
  obtain ⟨u, hu⟩ : ∃ u, u = U.length := ⟨_, rfl⟩
  rw [← hu] at hc
  have hVne : V ≠ [] := O.lap_ne V (R.cur_lap V hV)
  have hVpos : 0 < V.length := by
    cases V with
    | nil => exact absurd rfl hVne
    | cons x V' => exact Nat.succ_pos _
  have hlenU : u = P.length + O.d * V.length + Q.length := by
    rw [hu, hUV, List.length_append, List.length_append, length_wpow]
  have h2V := O.two_le V.length
  have hge : ℓ.p ≤ V.length := by
    apply Nat.le_of_not_lt
    intro hlt
    obtain ⟨k, X', Y', hk⟩ := ℓ.seg_in_pow c u
    rw [hc, hUV] at hk
    refine R.shorter V ℓ.V hV hℓ (by rw [ℓ.length_V]; exact hlt) k (X' ++ P) (Q ++ Y') ?_
    rw [hk]
    simp only [List.append_assoc]
  have hp := ℓ.p_pos
  obtain ⟨e, he⟩ : ∃ e, u = e + ℓ.p := ⟨u - ℓ.p, by lomega⟩
  have e1 : U = seg ℓ.lab c e ++ seg ℓ.lab (c + e) ℓ.p := by
    rw [← hc, he, seg_add]
  have e2 : U = seg ℓ.lab c ℓ.p ++ seg ℓ.lab c e := by
    have e3 : u = ℓ.p + e := by lomega
    have e4 := seg_per ℓ.per c 1 e
    rw [Int.one_mul] at e4
    rw [← hc, e3, seg_add, e4]
  exact R.unbordered U hU _ _ _ (seg_ne_nil _ _ (by lomega)) (seg_ne_nil _ _ hp) e1 e2

/-- A stretch of a current line holds no whole lap of a later rank. -/
theorem stretch_no_later (hℓ : R.Cur ℓ.V) {U w X Y : List A} (hU : O.Lap U)
    (hnc : ¬ R.Cur U) (hw : O.Pref w) (d : w = X ++ wpow U O.d ++ Y) (a b : Int) :
    ∀ P Q, sg ℓ.lab a b ≠ P ++ wpow U 1 ++ Q := by
  intro P Q hPQ
  have e1 : wpow U 1 = U := by
    rw [wpow_succ, wpow_zero, List.append_nil]
  rw [e1] at hPQ
  unfold sg at hPQ
  have hl := congrArg List.length hPQ
  rw [length_seg, List.length_append, List.length_append] at hl
  have e2 : (b - a).toNat = P.length + (U.length + Q.length) := by lomega
  rw [e2, seg_add, seg_add, List.append_assoc] at hPQ
  obtain ⟨_, h1⟩ := List.append_inj hPQ (length_seg _ _ _)
  obtain ⟨h2, _⟩ := List.append_inj h1 (length_seg _ _ _)
  exact R.later_not_on hℓ hU hnc hw d _ h2

/-- The departures of a current line
toward the two ends of a different current line are less than `2 d` laps
apart: no phase position `q` has the one departure before it and the other
`2 d` laps after it. -/
theorem one (deep : Deep O.pref O.d ℓ.V) (hℓ : R.Cur ℓ.V) (hm : R.Cur m.V) (hd : Line.Differ ℓ m)
    {e₁ e₂ q : Int} {R₁ R₂ : List A} {j₁ j₂ : Nat}
    (ha : ∀ j, j₁ ≤ j →
      ℓ.IsRay (m.back j) e₁ (R₁ ++ wpow (S.winv m.V) (j - j₁) ++ S.winv m.W))
    (hb : ∀ j, j₂ ≤ j →
      ℓ.IsRay (m.rev.back j) e₂
        (R₂ ++ wpow (S.winv m.rev.V) (j - j₂) ++ S.winv m.rev.W))
    (hq : ℓ.Phase q) :
    ¬ (e₁ ≤ q ∧ q + O.e * ℓ.p + O.d * ℓ.p ≤ e₂) ∧ ¬ (e₂ ≤ q ∧ q + O.e * ℓ.p + O.d * ℓ.p ≤ e₁) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c', hr⟩ := Line.run_between (k := O.d) (by unfold Old.d; omega) deep ha hb hq h1 h2
    exact R.no_mark_on hℓ hm hd.1 (hq.add O.e) hr
  · rintro ⟨h1, h2⟩
    have ha' : ∀ j, j₁ ≤ j → ℓ.IsRay (m.rev.rev.back j) e₁
        (R₁ ++ wpow (S.winv m.rev.rev.V) (j - j₁) ++ S.winv m.rev.rev.W) := by
      rw [m.rev_rev]
      exact ha
    obtain ⟨c', hr⟩ := Line.run_between (k := O.d) (by unfold Old.d; omega) deep hb ha' hq h1 h2
    have hm' : R.Cur m.rev.V := by
      rw [m.rev_V]
      exact R.cur_inv _ hm
    exact R.no_mark_on hℓ hm' hd.2 (hq.add O.e) hr

end Ranks

end Paths

/-!
# Counting whole laps

`kap` weights the phase boundary of a lap. The estimate `laps_of_cost`
recovers whole laps inside an interval. The bound `one_cost` applies
it to the departures toward the two ends of another current line.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

theorem dm1_mul_add (d x p : Int) : (d - 1) * (x + p) = (d - 1) * x + (d * p - p) := by
  rw [Int.mul_add, Int.sub_mul d 1 p, Int.one_mul]

namespace Line

variable {O : Old S} (ℓ : Line O)

/-- The index of the first phase position at or after `i`. -/
def up (i : Int) : Int := -((-i) / (ℓ.p : Int))

theorem up_spec (i : Int) : i ≤ ℓ.up i * ℓ.p ∧ ℓ.up i * ℓ.p < i + ℓ.p := by
  have hp : (0 : Int) < ℓ.p := by
    have := ℓ.p_pos
    lomega
  have hr0 : 0 ≤ (-i) % (ℓ.p : Int) := Int.emod_nonneg _ (by lomega)
  have hr1 : (-i) % (ℓ.p : Int) < ℓ.p := Int.emod_lt_of_pos _ hp
  have h1 := Int.emod_add_mul_ediv (-i) (ℓ.p : Int)
  have h2 : (ℓ.p : Int) * ((-i) / (ℓ.p : Int)) = (-i) / (ℓ.p : Int) * ℓ.p := Int.mul_comm _ _
  have h3 : ℓ.up i * ℓ.p = -((-i) / (ℓ.p : Int) * ℓ.p) := by
    unfold up
    rw [Int.neg_mul]
  lomega

theorem phase_up (i : Int) : ℓ.Phase (ℓ.up i * ℓ.p) := ⟨ℓ.up i, rfl⟩

/-- It is the first one. -/
theorem up_le {i u : Int} (h : i ≤ u * ℓ.p) : ℓ.up i * ℓ.p ≤ u * ℓ.p := by
  have hp : (0 : Int) ≤ ℓ.p := by lomega
  have h1 := (ℓ.up_spec i).2
  have h2 : ℓ.up i * ℓ.p < (u + 1) * ℓ.p := by
    rw [Int.add_mul, Int.one_mul]
    lomega
  have h3 := Int.lt_of_mul_lt_mul_right h2 hp
  exact Int.mul_le_mul_of_nonneg_right (by lomega) hp

theorem Phase.pred {ℓ : Line O} {q : Int} (hq : ℓ.Phase q) : ℓ.Phase (q + O.e * ℓ.p - ℓ.p) := by
  have h := hq.add ((O.e : Int) - 1)
  rwa [Int.sub_mul, Int.one_mul, ← Int.add_sub_assoc] at h

theorem up_le_phase {i q : Int} (hq : ℓ.Phase q) (h : i ≤ q) : ℓ.up i * ℓ.p ≤ q := by
  obtain ⟨u, rfl⟩ := hq
  exact ℓ.up_le h

/-- The cost of the stretch from `0` to `i` in units of `1/(d p)`: one unit for
each letter and `(d - 1) p` more for the first letter of each lap. -/
def kap (d : Nat) (i : Int) : Int := i + ((d : Int) - 1) * (ℓ.up i * ℓ.p)

/-- A stretch of cost at least `k + δ` holds `k` whole laps: the first
phase position of the stretch is followed by `k` laps inside it. -/
theorem laps_of_cost {d : Nat} (hd : 0 < d) {lo hi k : Int}
    (h : k * ((d : Int) * ℓ.p) + ℓ.p ≤ ℓ.kap d hi - ℓ.kap d lo) :
    ∃ q, ℓ.Phase q ∧ lo ≤ q ∧ q + k * ℓ.p ≤ hi := by
  have s1 := ℓ.up_spec lo
  refine ⟨ℓ.up lo * ℓ.p, ℓ.phase_up lo, s1.1, ?_⟩
  by_cases hc : ℓ.up lo * ℓ.p + k * ℓ.p ≤ hi
  · exact hc
  · exfalso
    have a1 : ℓ.up hi * ℓ.p ≤ (ℓ.up lo + k) * ℓ.p := by
      apply ℓ.up_le
      rw [Int.add_mul]
      lomega
    rw [Int.add_mul] at a1
    have a2 := Int.mul_le_mul_of_nonneg_left a1 (by lomega : (0 : Int) ≤ (d : Int) - 1)
    rw [dm1_mul_add, Int.mul_left_comm (d : Int) k (ℓ.p : Int)] at a2
    unfold kap at h
    lomega

variable {ℓ}

variable {m : Line O}

end Line

namespace Ranks

variable {O : Old S} (R : Ranks O) {ℓ m : Line O}

/-- The departures of a current line
toward the two ends of a different current line are less than `2 d + δ` apart,
which is less than `2t`. -/
theorem one_cost (deep : Deep O.pref O.d ℓ.V) {d : Nat} (hd : 0 < d) (hℓ : R.Cur ℓ.V) (hm : R.Cur m.V)
    (hdiff : Line.Differ ℓ m) {e₁ e₂ : Int} {R₁ R₂ : List A} {j₁ j₂ : Nat}
    (ha : ∀ j, j₁ ≤ j →
      ℓ.IsRay (m.back j) e₁ (R₁ ++ wpow (S.winv m.V) (j - j₁) ++ S.winv m.W))
    (hb : ∀ j, j₂ ≤ j →
      ℓ.IsRay (m.rev.back j) e₂
        (R₂ ++ wpow (S.winv m.rev.V) (j - j₂) ++ S.winv m.rev.W)) :
    ℓ.kap d e₂ - ℓ.kap d e₁ < ((O.e : Int) + O.d) * ((d : Int) * ℓ.p) + ℓ.p ∧
      ℓ.kap d e₁ - ℓ.kap d e₂ < ((O.e : Int) + O.d) * ((d : Int) * ℓ.p) + ℓ.p := by
  constructor
  · by_cases hc : ℓ.kap d e₂ - ℓ.kap d e₁ < ((O.e : Int) + O.d) * ((d : Int) * ℓ.p) + ℓ.p
    · exact hc
    · exfalso
      obtain ⟨q, hq, h1, h2⟩ :=
        ℓ.laps_of_cost hd (lo := e₁) (hi := e₂) (k := (O.e : Int) + O.d) (by lomega)
      rw [Int.add_mul, ← Int.add_assoc] at h2
      exact (R.one deep hℓ hm hdiff ha hb hq).1 ⟨h1, h2⟩
  · by_cases hc : ℓ.kap d e₁ - ℓ.kap d e₂ < ((O.e : Int) + O.d) * ((d : Int) * ℓ.p) + ℓ.p
    · exact hc
    · exfalso
      obtain ⟨q, hq, h1, h2⟩ :=
        ℓ.laps_of_cost hd (lo := e₂) (hi := e₁) (k := (O.e : Int) + O.d) (by lomega)
      rw [Int.add_mul, ← Int.add_assoc] at h2
      exact (R.one deep hℓ hm hdiff ha hb hq).2 ⟨h1, h2⟩

end Ranks

end Paths
