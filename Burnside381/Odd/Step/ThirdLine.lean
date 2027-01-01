import Burnside381.Odd.Step.FollowReal
import Burnside381.Odd.Frame.Error10

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# Long runs, E2 to E4: the use of (E1)

* `Follows.up`, `Follows.down` (G3): if the departure of `t` on `Y` is at least `k + 4` laps from the sight of `X` on `Y`, then `t` follows `Y` for `k` counted laps, seen from `X`.
  For `k = 11` this is 15, without slack.
* `Follows.third`: if `t` follows a direction of `Y` for `d + e` laps and is neither read raw nor at the price of `Y`, then another line `r` raises it, and (E1b) holds.
* `Follows.above`: this is the case if the price of `t` on `X` is above the one of `Y`. So (E2) says: without a third line `p_X(t) ≤ P_X(Y)`.
* `short_arm`: (E4b), if there is no third line. That there is none is the exclusion in E2. It needs part B and is not in this file.
-/

namespace Paths.Scene.Measure
open Clock LapD
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X Y : Observer C} {t : Point C} {k : Nat}

/-- The two directions of `Y`, as lines of the tree of `X`. -/
def dirUp (ne : Y ≠ X) : C.Dir X.1 := ⟨C.ln Y.1, Y.1, Y.2, distinct ne, .inl rfl⟩
def dirDown (ne : Y ≠ X) : C.Dir X.1 := (dirUp ne).rev

/-- `n` is one of the two directions of `Y`. -/
theorem way_dir {n : C.Dir X.1} (ne : Y ≠ X) (w : C.Way Y.1 n.1) : n = dirUp ne ∨ n = dirDown ne :=
  w.imp (fun e => Subtype.ext e) (fun e => Subtype.ext e)

theorem Follows.up [Narrow O] (hk : O.d ≤ k) (ne : Y ≠ X) (far : sight Y X + 4 + k ≤ raw Y t) : Follows X t (dirUp ne) k := by
  obtain ⟨q, v⟩ := positive3 hk ne (line_dep ne) (point_dep Y t) far
  exact Policy.shown_cut X.2 (dirUp ne) hk (q := q) ⟨0, fun _ _ => v⟩

theorem Follows.down [Narrow O] (hk : O.d ≤ k) (ne : Y ≠ X) (far : raw Y t + 4 + k ≤ sight Y X) : Follows X t (dirDown ne) k := by
  obtain ⟨q, v⟩ := negative3 hk (line_dep ne) (point_dep Y t) far
  exact Policy.shown_cut X.2 (dirDown ne) hk (q := q) ⟨0, fun _ _ => v⟩

theorem Follows.of_apart [Narrow O] (hk : O.d ≤ k) (ne : Y ≠ X) (far : (k : Int) + 4 ≤ dst (sight Y X) (raw Y t)) :
    ∃ n : C.Dir X.1, C.Way Y.1 n.1 ∧ Follows X t n k := by
  unfold dst at far
  by_cases g : sight Y X + 4 + k ≤ raw Y t
  · exact ⟨_, .inl rfl, .up hk ne g⟩
  · exact ⟨_, .inr rfl, .down hk ne (by omega)⟩

theorem Follows.mono {n : C.Dir X.1} {i j : Int} (on : Follows X t n j) (le : i ≤ j) : Follows X t n i :=
  (tree X.2).mono _ _ _ _ on ((tree X.2).cut_mono n le)

/-- A point which follows `n` for a mark leaves the observer like the end of `n`. -/
theorem Follows.raw_eq {n : C.Dir X.1} (on : Follows X t n O.d) : raw X t = exit X n := by
  have e := (tree X.2).dep _ _ _ ((tree X.2).symm _ _ _ on) ((tree X.2).off n)
  rw [address.dep] at e
  show (C.ln X.1).up (atPoint X t) = (C.ln X.1).up ((tree X.2).D ((tree X.2).e n))
  rw [e]; rfl

variable [Ungapped O]

/-- Both exits toward `Y` are at most the price of `Y`. -/
theorem exit_le [Narrow O] (K : Policy C) (ne : Y ≠ X) {n : C.Dir X.1} (w : C.Way Y.1 n.1) : exit X n ≤ K.lap X.1 Y.1 :=
  (budget10 K (distinct ne) (w.at_end C Y.2) (n.e.dep X.2).choose_spec).1

/-- If `Y` separates on the observer, its price is the larger one of the two exits. -/
theorem lap_root (K : Policy C) (ne : Y ≠ X) {n : C.Dir X.1} (w : C.Way Y.1 n.1) (r : NoClock.Root (tree X.2) n) :
    K.lap X.1 Y.1 = max (exit X n) (exit X n.rev) := by
  have e : K.cash X.1 Y.1 = K.val X.2 n.e := K.eval X.2 (distinct ne) (w.at_end C Y.2)
  have v := (K.good X.2).root n r
  unfold Policy.lap
  rw [e]
  have v' : K.val X.2 n.e = max ((C.ln X.1).kap 200 ((tree X.2).D n.e)) ((C.ln X.1).kap 200 ((tree X.2).D n.rev.e)) := v
  rw [v', lap_max]; rfl

/-- **(E2), up to the third line.** -/
theorem Follows.third (six : 6 ≤ O.d) (ne : Y ≠ X) {n : C.Dir X.1} (w : C.Way Y.1 n.1) (per : (C.ln X.1).p ≤ (C.ln Y.1).p) (on : Follows X t n (O.d + O.e)) :
    (Policy.safePolicy C six).lap X.1 t.1 = raw X t ∨ (Policy.safePolicy C six).lap X.1 t.1 = (Policy.safePolicy C six).lap X.1 Y.1 ∨
    ∃ r : C.Dir X.1, ¬ C.Way Y.1 r.1 ∧ (Policy.safePolicy C six).lap X.1 t.1 = max (exit X r) (exit X r.rev) ∧
      Gates.Seen.Followed (tree X.2) (gatesOf O.d (Policy.safePolicy C six).low (Policy.safePolicy C six).top) (address X t) r n := by
  have pn : n.1.p = (C.ln Y.1).p := by rcases w with e | e <;> rw [e] <;> rfl
  rcases Follows.price six (by rw [pn]; exact per) on with h | ⟨r, h⟩ | ⟨r, h, f⟩
  · exact .inl h
  · exact .inr (.inl (by rw [h, lap_root _ ne w r]))
  · refine .inr (.inr ⟨r, fun v => ?_, h, f⟩)
    have back : n = dirUp ne → n.rev = dirDown ne := fun e => by rw [e]; rfl
    have front : n = dirDown ne → n.rev = dirUp ne := fun e => by rw [e]; exact Dir.rev_rev _
    have f2 : r ≠ n.rev := f.ne_rev
    rcases way_dir ne v with x | x <;> rcases way_dir ne w with y | y
    · exact f.ne (x.trans y.symm)
    · exact f2 (x.trans (front y).symm)
    · exact f2 (x.trans (back y).symm)
    · exact f.ne (x.trans y.symm)

/-- **A price above the one of `Y` comes from a third line.** -/
theorem Follows.above [Narrow O] (six : 6 ≤ O.d) (ne : Y ≠ X) {n : C.Dir X.1} (w : C.Way Y.1 n.1) (per : (C.ln X.1).p ≤ (C.ln Y.1).p)
    (on : Follows X t n (O.d + O.e)) (high : (Policy.safePolicy C six).lap X.1 Y.1 < (Policy.safePolicy C six).lap X.1 t.1) :
    ∃ r : C.Dir X.1, ¬ C.Way Y.1 r.1 ∧ (Policy.safePolicy C six).lap X.1 t.1 = max (exit X r) (exit X r.rev) ∧
      Gates.Seen.Followed (tree X.2) (gatesOf O.d (Policy.safePolicy C six).low (Policy.safePolicy C six).top) (address X t) r n := by
  have le := exit_le (Policy.safePolicy C six) ne w
  have rw' := (on.mono (show (O.d : Int) ≤ O.d + O.e by omega)).raw_eq
  rcases on.third six ne w per with h | h | h
  · omega
  · omega
  · exact h

/-- **A third line**: seen from `X`, the point `t` follows `Y` for `d + e` laps, but another line `r` raises it. Then (E1b) holds for `r` and the direction `n` of `Y`. -/
def ThirdLine (six : 6 ≤ O.d) (X Y : Observer C) (t : Point C) : Prop :=
  ∃ n r : C.Dir X.1, C.Way Y.1 n.1 ∧ Follows X t n (O.d + O.e) ∧ ¬ C.Way Y.1 r.1 ∧
    (Policy.safePolicy C six).lap X.1 t.1 = max (exit X r) (exit X r.rev) ∧
    Gates.Seen.Followed (tree X.2) (gatesOf O.d (Policy.safePolicy C six).low (Policy.safePolicy C six).top) (address X t) r n

/-- **(E4b)** If the price of `t` on `X` is above the one of `Y` and there is no third line, then `t` is at most `d + e + 3` departures (14) from the sight. -/
theorem short_arm [Narrow O] (six : 6 ≤ O.d) (ne : Y ≠ X) (per : (C.ln X.1).p ≤ (C.ln Y.1).p)
    (high : (Policy.safePolicy C six).lap X.1 Y.1 < (Policy.safePolicy C six).lap X.1 t.1) (no : ¬ ThirdLine six X Y t) :
    dst (sight Y X) (raw Y t) ≤ O.d + O.e + 3 := by
  apply Int.not_lt.mp
  intro far
  obtain ⟨n, w, on⟩ := Follows.of_apart (k := O.d + O.e) (t := t) (by omega) ne (by omega)
  have on : Follows X t n (O.d + O.e) := by rw [show ((O.d : Int) + O.e) = ((O.d + O.e : Nat) : Int) by omega]; exact on
  obtain ⟨r, h⟩ := Follows.above six ne w per on high
  exact no ⟨n, r, w, on, h⟩

end Paths.Scene.Measure
