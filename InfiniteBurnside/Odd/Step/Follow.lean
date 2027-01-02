import InfiniteBurnside.Odd.Gates.FiveD
import InfiniteBurnside.Odd.Frame.GatePair
import InfiniteBurnside.Odd.Frame.RootCoordinate

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# (E1): what a different first line forces

Section E1 of docs/long-runs.md, for the abstract tree. `l` is the line V, and the observer shows less than one lap of it (`none`), which holds if V has at least the
period of the observer. `z` follows `l` for `d + e` laps (eleven for six laps).

`reading`: either the price of `z` is its own departure, or `l` itself raises it, or another root line `R` does, and then `Followed` holds, which is (E1b), with
the two alternatives (E1a) as `gates`. It holds for every reading with the laws of `NoClock.Coordinate` and the two gates.

`root_near` is step 1 of the text.
-/

namespace Gates.Seen
open Clock
variable {N Z : Type} {T : Tree N Z} {A : Three} {z : Z} {R l m : N}

/-- Three more inequalities, for this module only. -/
class Good4 (T : Tree N Z) (A : Three) : Prop extends Good3 T A where
  two : T.d + 2 * A.e + A.w ≤ A.hi
  dd : 2 * T.d ≤ A.lo
  de : T.d ≤ 2 * A.e

/-- Two lines share no `d` laps. -/
theorem part {n : N} (ne : l ≠ n) {c : Int} (a : T.agree (T.e l) (T.e n) c) (i : Int) (i0 : 0 ≤ i) (c7 : T.cut l (i + T.d) ≤ c) :
    T.cut l i < T.σ n := by
  apply Int.lt_of_not_ge
  intro le
  exact T.only l n c i ne a i0 le c7

/-- **A successor leaves `R` behind `d + 2 e` laps** (16), by the waiting time, since its other end follows `R` to the highest gate. -/
theorem behind_kept [q : Good4 T A] (W : Lag T A.law) {m : N} (lo1 : T.cut R A.lo ≤ T.b m)
    (back : T.agree (T.e (T.rev m)) (T.e R) (T.cut R A.hi)) : T.cut R (T.d + 2 * A.e) ≤ T.b m := by
  have q0 := q.nn
  have q1 := q.e1
  have q2 := q.two
  have q3 := q.dd
  have q7 := T.d_pos
  have same : R ≠ T.rev m := by
    intro same
    have b : T.b R = T.b m := by rw [same, T.b_rev]
    have er : T.b R < T.cut R T.d := T.early R
    have := T.cut_mono R (show T.d ≤ A.lo by omega)
    omega
  have h := W.wait R (T.rev m) (T.d + 2 * A.e) same (by omega)
    (down (T.symm _ _ _ back) (T.cut_mono R (show T.d + 2 * A.e + A.w ≤ A.hi by omega)))
  rwa [T.b_rev] at h

section
variable [q : Good4 T A] (ne : R ≠ l) (on : T.agree z (T.e l) (T.cut l (T.d + A.e))) (early : T.cut R (T.d + 2 * A.e) ≤ T.cut l (T.d + A.e))
  (zR : T.agree z (T.e R) (T.cut R (T.d + 2 * A.e)))
include q ne on early zR

/-- The run on `l` begins behind `2 e` laps of `R`. -/
theorem after_low : T.cut R (2 * A.e) < T.σ l :=
  part ne (swap zR (down on early)) (2 * A.e) (by have := q.de; have := T.d_pos; omega) (T.cut_mono R (by omega))

/-- The target leaves `R` before it has shown `d` laps of `l`. -/
theorem leaves {c : Int} (a : T.agree z (T.e R) c) (b : T.agree z (T.e l) c) : c < T.cut l T.d := by
  apply Int.lt_of_not_ge
  intro le
  have h1 := after_low ne on early zR
  have h2 := part (Ne.symm ne) (swap b a) 0 (Int.le_refl _) (by rw [Int.zero_add]; exact le)
  have h3 := T.start R
  have h4 := T.cut_mono R (show (0 : Int) ≤ 2 * A.e by have := q.de; have := T.d_pos; omega)
  have h5 := T.start l
  have e0 : T.cut R 0 = T.a R := by unfold Tree.cut; omega
  have e1 : T.cut l 0 = T.a l := by unfold Tree.cut; omega
  omega

/-- **Both ends of `l` have followed `R` for `d + e` laps.** -/
theorem both_follow (W : Lag T A.law) (sh : Sharp T A.e) (gates : TwoGates T A.law R z) : T.cut R (T.d + A.e) < T.b l := by
  have q1 := q.e1
  have q2 := q.two
  have q3 := q.dd
  have q4 := q.de
  have q5 := q.m
  have q6 := q.h
  have q7 := T.d_pos
  have q8 := q.few
  apply Int.lt_of_not_ge
  intro birth
  have h12 := after_low ne on early zR
  have h18 : T.σ l < T.cut R (T.d + A.e + A.e - 1) :=
    sh R l _ (T.d + A.e) (swap zR (down on early)) (by omega) birth (T.cut_mono R (by omega))
  have sR := T.start R
  have sl := T.start l
  have R0 : T.cut R 0 = T.a R := by unfold Tree.cut; omega
  have l0 : T.cut l 0 = T.a l := by unfold Tree.cut; omega
  have mono : ∀ {i j : Int}, i ≤ j → T.cut R i ≤ T.cut R j := fun h => T.cut_mono R h
  have m0 := mono (show (0 : Int) ≤ 2 * A.e by omega)
  -- a lap of `R` lies on `l`, so `l` has the larger period
  have per : T.p R < T.p l := by
    apply Int.lt_of_not_ge
    intro le
    exact T.one R l _ (T.d + A.e + A.e - 1) ne le (swap zR (down on early)) (by omega) (Int.le_of_lt h18) (T.cut_mono R (by omega))
  have lap : ∀ {c : Int}, T.agree z (T.e R) c → T.agree z (T.e l) c → c < T.cut l 1 := by
    intro c a b
    apply Int.lt_of_not_ge
    intro le
    exact T.one l R c 0 (Ne.symm ne) (Int.le_of_lt per) (swap b a) (Int.le_refl _) (by omega) (by unfold Tree.cut at le; omega)
  have m13 := T.cut_mono l (show (1 : Int) ≤ T.d + A.e by omega)
  rcases gates with high | ⟨m, mR, lo1, hi1, back, sees⟩
  · have high : T.agree z (T.e R) (T.cut R A.hi) := high
    rcases Int.le_total (T.cut l (T.d + A.e)) (T.cut R A.hi) with h | h
    · have := lap (down high h) on; omega
    · have := part ne (swap high (down on h)) (A.hi - T.d) (by omega) (T.cut_mono R (by omega))
      have := mono (show T.d + A.e + A.e - 1 ≤ A.hi - T.d by omega)
      omega
  · have lo1 : T.cut R A.lo ≤ T.b m := lo1
    have hi1 : T.b m < T.cut R A.hi := hi1
    have sees : T.agree z (T.e m) (T.cut m A.lo) := sees
    have em : T.b m < T.cut m T.d := T.early m
    have m7 := T.cut_mono m (show T.d ≤ A.lo by omega)
    have m712 := T.cut_mono m (show T.d ≤ A.lo - T.d by omega)
    have mb : T.agree (T.e m) (T.e R) (T.b m) :=
      T.trans _ _ _ _ ((T.birth m _).mpr (Int.le_refl _)) (down back (Int.le_of_lt hi1))
    have zb : T.agree z (T.e R) (T.b m) := T.trans _ _ _ _ (down sees (by omega)) mb
    have few := mono (show T.d + A.e ≤ A.lo by omega)
    have ml : m ≠ l := by
      intro e
      have := T.p_pos R
      have x := Int.mul_lt_mul_of_pos_right (show T.d + A.e < A.lo by omega) this
      rw [e] at lo1
      unfold Tree.cut at lo1 birth
      omega
    have born : T.b m < T.cut l 1 := by
      rcases Int.le_total (T.b m) (T.cut l (T.d + A.e)) with h | h
      · exact lap zb (down on h)
      · have := lap (down zb h) on; omega
    rcases Int.le_total (T.cut l (T.d + A.e)) (T.cut m A.lo) with h | h
    · have a := swap on (down sees h)
      have s6 := sh l m _ 1 a (by decide) (Int.le_of_lt born) (T.cut_mono l (by omega))
      have x := part (Ne.symm ml) a A.e (by omega) (T.cut_mono l (by omega))
      rw [show (1 : Int) + A.e - 1 = A.e by omega] at s6
      omega
    · have a := swap sees (down on h)
      have h1 := part ml a (A.lo - T.d) (by omega) (T.cut_mono m (by omega))
      have h2 := mono (show T.d + A.e + A.e - 1 ≤ T.d + 2 * A.e by omega)
      have h3 := behind_kept W lo1 back
      omega

end

/-- **Step 1.** If the observer shows less than one lap of `l`, then a root line other than `l` runs for `d + 2 e` laps within these `d + e` laps. -/
theorem root_near [q : Good4 T A] (sh : Sharp T A.e) (none : T.D (T.e l) < T.cut l 1) (root : Root T R) (ne : R ≠ l)
    (on : T.agree z (T.e l) (T.cut l (T.d + A.e))) (zR : T.agree z (T.e R) (T.cut R (T.d + 2 * A.e))) : T.cut R (T.d + 2 * A.e) ≤ T.cut l (T.d + A.e) := by
  have q1 := q.e1
  have q7 := T.d_pos
  apply Int.le_of_not_gt
  intro lt
  have a := swap on (down zR (Int.le_of_lt lt))
  have o := T.off R
  have g := T.cut_mono R (show T.d ≤ T.d + 2 * A.e by omega)
  have g' := T.cut_mono l (show (1 : Int) ≤ T.d + A.e by omega)
  have e1 := T.dep _ _ _ (T.symm _ _ _ zR) (Int.lt_of_lt_of_le o g)
  have e2 := T.dep _ _ _ (T.symm _ _ _ on) (Int.lt_of_lt_of_le none g')
  have s := sh l R _ 1 a (Int.le_refl _) (by unfold Root at root; omega) (T.cut_mono l (by omega))
  have x := part (Ne.symm ne) a A.e (by omega) (T.cut_mono l (by omega))
  rw [show (1 : Int) + A.e - 1 = A.e by omega] at s
  omega

/-- In both alternatives `z` follows `R` to the lowest gate. -/
theorem low_of [q : Good4 T A] (g : TwoGates T A.law R z) : T.agree z (T.e R) (T.cut R A.lo) := by
  have q1 := q.e1
  have q3 := q.dd
  have q5 := q.m
  have q6 := q.h
  have q7 := T.d_pos
  have up := T.cut_mono R (show A.lo ≤ A.hi by omega)
  rcases g with h | ⟨m, _, lo, _, back, sees⟩
  · exact down h up
  · have lo : T.cut R A.lo ≤ T.b m := lo
    have back : T.agree (T.e (T.rev m)) (T.e R) (T.cut R A.hi) := back
    have sees : T.agree z (T.e m) (T.cut m A.lo) := sees
    have em : T.b m < T.cut m T.d := T.early m
    have m7 := T.cut_mono m (show T.d ≤ A.lo by omega)
    exact T.trans _ _ _ _ (down sees (by omega)) (T.trans _ _ _ _ (down (common (T := T) m) lo) (down back up))

/-- **Even `d + 2 e` laps**, which is one lap more than the lowest gate of 15 for six laps. In the direct case `z` follows `R` to the highest gate. And a successor leaves `R`
behind this lap, by the waiting time. -/
theorem kept_of [q : Good4 T A] (W : Lag T A.law) (g : TwoGates T A.law R z) : T.agree z (T.e R) (T.cut R (T.d + 2 * A.e)) := by
  have q0 := q.nn
  have q1 := q.e1
  have q2 := q.two
  have q3 := q.dd
  have q7 := T.d_pos
  have up := T.cut_mono R (show T.d + 2 * A.e ≤ A.hi by omega)
  rcases g with h | ⟨m, _, lo1, hi, back, sees⟩
  · exact down h up
  · have back : T.agree (T.e (T.rev m)) (T.e R) (T.cut R A.hi) := back
    have hi : T.b m < T.cut R A.hi := hi
    have sees : T.agree z (T.e m) (T.cut m A.lo) := sees
    have em : T.b m < T.cut m T.d := T.early m
    have m7 := T.cut_mono m (show T.d ≤ A.lo by omega)
    have past := behind_kept W lo1 back
    exact T.trans _ _ _ _ (down sees (by omega)) (T.trans _ _ _ _ (down (common (T := T) m) past) (down back up))

/-- **(E1b)**, and (E1a) as `gates`. The numbers in brackets are those for six laps with the gates 15, 20, 25. -/
structure Followed (T : Tree N Z) (A : Three) (z : Z) (R l : N) : Prop where
  root : Root T R
  ne : R ≠ l
  ne_rev : R ≠ T.rev l
  /-- direct, or with a successor -/
  gates : TwoGates T A.law R z
  /-- `z` follows `R` for `d + 2 e` laps (16) -/
  on : T.agree z (T.e R) (T.cut R (T.d + 2 * A.e))
  /-- `R[16] ≤ V[11]` -/
  early : T.cut R (T.d + 2 * A.e) ≤ T.cut l (T.d + A.e)
  /-- `l` begins behind `R[10]` -/
  after : T.cut R (2 * A.e) < T.σ l
  /-- a common cut of `z`, `R` and `l` lies before `V[6]` -/
  leaves : ∀ c, T.agree z (T.e R) c → T.agree z (T.e l) c → c < T.cut l T.d
  /-- the two ends of `l` part behind `R[11]` -/
  split : T.cut R (T.d + A.e) < T.b l
  /-- the end of `l` which `z` follows, follows `R` for 16 laps -/
  front : T.agree (T.e l) (T.e R) (T.cut R (T.d + 2 * A.e))
  /-- the other end follows `R` for 11 laps -/
  back : T.agree (T.e (T.rev l)) (T.e R) (T.cut R (T.d + A.e))

/-- **The claim of E1.** -/
theorem followed [q : Good4 T A] (W : Lag T A.law) (sh : Sharp T A.e) (none : T.D (T.e l) < T.cut l 1) (on : T.agree z (T.e l) (T.cut l (T.d + A.e)))
    (root : Root T R) (ne : R ≠ l) (gates : TwoGates T A.law R z) : Followed T A z R l := by
  have q1 := q.e1
  have q7 := T.d_pos
  have zR := kept_of W gates
  have early := root_near sh none root ne on zR
  have split := both_follow ne on early zR W sh gates
  have front := swap (down on early) zR
  have le := T.cut_mono R (show T.d + A.e ≤ T.d + 2 * A.e by omega)
  refine ⟨root, ne, ?_, gates, zR, early, after_low ne on early zR, fun c => leaves ne on early zR, split, front, ?_⟩
  · intro e
    have b : T.b R = T.b l := by rw [e, T.b_rev]
    have er : T.b R < T.cut R T.d := T.early R
    have := T.cut_mono R (show T.d ≤ T.d + A.e by omega)
    omega
  · exact swap (down (common (T := T) l) (Int.le_of_lt split)) (down front le)

/-- **E1 with the price.** A target that follows `l` for `d + e` laps has its own departure as price, or `l` raises it, or a line `R` with `Followed`. -/
theorem reading [q : Good4 T A] (W : Lag T A.law) (sh : Sharp T A.e) {φ : Int → Int} {val : Z → Int} (K : NoClock.Coordinate T A.lo A.hi φ val)
    (gate : val z ≠ φ (T.D z) → ∃ n, NoClock.Root T n ∧ NoClock.TwoGates T A.lo A.hi n z)
    (none : T.D (T.e l) < T.cut l 1) (on : T.agree z (T.e l) (T.cut l (T.d + A.e))) :
    val z = φ (T.D z) ∨ (Root T l ∧ val z = max (φ (T.D (T.e l))) (φ (T.D (T.e (T.rev l))))) ∨
      ∃ R, val z = max (φ (T.D (T.e R))) (φ (T.D (T.e (T.rev R)))) ∧ Followed T A z R l := by
  by_cases h : val z = φ (T.D z)
  · exact .inl h
  right
  obtain ⟨n, root, gates⟩ := gate h
  rcases K.trace z with e | ⟨R, r, a, _, e⟩
  · exact absurd e h
  have same : R = n := Starts.unique (Γ := A.law) W ⟨r, a⟩ ⟨root, low_of gates⟩
  subst same
  rw [K.root R r] at e
  by_cases x : R = l
  · subst x; exact .inl ⟨r, e⟩
  · exact .inr ⟨R, e, followed W sh none on r x gates⟩

end Gates.Seen
