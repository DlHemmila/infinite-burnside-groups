import InfiniteBurnside.Odd.Step.Follow
import InfiniteBurnside.Odd.Gates.ModelD
import InfiniteBurnside.Odd.Frame.Coin

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# (E1) for real paths

* `less_than_lap` (G2): the observer shows less than one whole lap of a line which has at least its period.
* `follow_line`: the price of a point `t` on an observer `X`, if `t` follows a line `n` with at least the period of `X` for `d + e` laps (eleven for six laps).
  Either the price is the departure of `t`, or `n` itself raises it, or another line does, and then `Gates.Seen.Followed` holds, which is (E1b) with (E1a).

Both hold for every `ReadingModel`. The tree is the one of `X`, seen from its back end. That is the end from which the price is read, the deciding source of the text.
There is no version for the opposite end.
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line
variable {ℓ n : Line O}

/-- One lap of `n` inside the part of a path which is on `ℓ` is a common stretch. This is `mark_on` for one lap. -/
theorem lap_on {i : Nat} {q c : Int} {P R₀ Y : List A} (hq : n.Phase q)
    (hP : ℓ.back i * S.ev P = n.vtx q) (hWP : ℓ.W.length ≤ P.length) (hc : ℓ.pos i ≤ c)
    (hw0 : ℓ.W ++ sg ℓ.lab (ℓ.pos i) c ++ R₀ = P ++ n.V ++ Y)
    (hl : (P ++ n.V).length ≤ (ℓ.W ++ sg ℓ.lab (ℓ.pos i) c).length) :
    ∃ c', Runs ℓ n c' q n.p := by
  obtain ⟨M, hM, _⟩ := prefix_cut hw0.symm hl
  rw [List.append_assoc] at hM
  obtain ⟨M₁, hM₁, hM₂⟩ := prefix_cut hM hWP
  obtain ⟨x, hx⟩ : ∃ x : Nat, c = ℓ.pos i + x := ⟨(c - ℓ.pos i).toNat, by omega⟩
  have hlen := congrArg List.length hM₂
  rw [hx, sg_eq_seg, length_seg] at hlen
  simp only [List.length_append, n.length_V] at hlen
  rw [hx, sg_eq_seg, hlen, seg_add, seg_add] at hM₂
  obtain ⟨a1, a2⟩ := List.append_inj hM₂ (length_seg _ _ _)
  obtain ⟨a3, _⟩ := List.append_inj a2 (by rw [length_seg, n.length_V])
  have v : seg n.lab q n.p = n.V := by
    have h := Scene.Vis.seg_power n hq 1
    rwa [Nat.one_mul, wpow_succ, wpow_zero, List.append_nil] at h
  refine ⟨ℓ.pos i + M₁.length, ?_, ?_⟩
  · rw [ℓ.vtx_seg, a1, ← hP, hM₁, S.ev_append]
    unfold back
    group
  · rw [a3, v]

/-- This is `Run.off` for one lap. -/
theorem Run.off_lap (ρ : Run ℓ n) {e : Int} (hD : Dep ℓ n.rev.back e)
    (hno : ∀ c' q, n.Phase q → ¬ Runs ℓ n c' q n.p) : e < ρ.at (ρ.q + n.p) := by
  apply Int.not_le.mp
  intro hle
  obtain ⟨j₀, hD⟩ := hD
  let j := j₀ + ρ.j₁ + (ρ.q + n.p).toNat
  obtain ⟨R, hR⟩ := hD j (by omega)
  obtain ⟨i₀, hr⟩ := hR.reads
  let i := i₀ + ρ.i₁ + (-(ρ.at ρ.q)).toNat
  obtain ⟨l1, f⟩ := hr i (by omega)
  obtain ⟨_, w⟩ := ρ.word i j (by omega) (by omega)
  have hpj := n.pos_le j
  have hpi := ℓ.pos_le i
  have hq := ρ.q_phase
  have hs := ρ.q_ge
  have hs2 : ρ.s ≤ ρ.q + n.p := by omega
  have v : sg n.lab ρ.q (ρ.q + n.p) = n.V := by
    have h := n.sg_phase hq 1 (hi := ρ.q + n.p) (by omega)
    rwa [wpow_succ, wpow_zero, List.append_nil] at h
  have w' : ℓ.far i (n.rev.back j) = (ρ.U i ++ sg n.lab ρ.s ρ.q) ++ n.V ++
      (sg n.lab (ρ.q + n.p) (-(n.pos j)) ++ n.Z) := by
    rw [w, sg_split n.lab hs2 (by omega : ρ.q + n.p ≤ -(n.pos j)), sg_split n.lab hs (by omega : ρ.q ≤ ρ.q + n.p), v]
    simp only [List.append_assoc]
  have l2 := ρ.len_to (i := i) (by omega) hs
  have l3 := ρ.len_to (i := i) (by omega) hs2
  rw [sg_split n.lab hs (by omega : ρ.q ≤ ρ.q + n.p), v, ← List.append_assoc] at l3
  have l4 := length_sg ℓ.lab l1
  obtain ⟨c', hr'⟩ := lap_on hq (ρ.src_at (i := i) (by omega) hs) (by omega) l1
    (f.symm.trans w') (by rw [List.length_append (as := ℓ.W)]; omega)
  exact hno c' _ hq hr'
end Line

namespace Scene
open Clock
variable {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

/-- No whole lap of a line lies on another line with a period that is not greater. -/
theorem Dir.no_lap (hX : C.line X) (n : C.Dir X) (per : (C.ln X).p ≤ n.1.p) {c q : Int} (hq : n.1.Phase q) :
    ¬ Line.Runs (C.ln X) n.1 c q n.1.p := by
  rintro ⟨hv, hl⟩
  have hpn := n.1.p_pos
  have hpx := (C.ln X).p_pos
  have d := n.differ hX
  by_cases he : (C.ln X).p = n.1.p
  · have hs1 := per_shift (C.ln X).per c
    have hs2 := per_shift n.1.per q
    rw [he] at hs1
    have hall := same_period hpn hs1 hs2 (fun x h0 h1 => seg_get hl h0 h1)
    exact d.1 _ (Line.Runs.shift ⟨hv, seg_congr (fun j _ => hall j)⟩)
  · obtain ⟨r, hr⟩ : ∃ r, n.1.p = (C.ln X).p + r := ⟨n.1.p - (C.ln X).p, by omega⟩
    have hV : n.1.V = seg (C.ln X).lab c n.1.p := by
      have h3 := Vis.seg_power n.1 hq 1
      rw [Nat.one_mul, wpow_succ, wpow_zero, List.append_nil] at h3
      rw [← h3, hl]
    have c1 : n.1.V = seg (C.ln X).lab c r ++ seg (C.ln X).lab (c + r) (C.ln X).p := by
      have e : n.1.p = r + (C.ln X).p := by omega
      rw [hV, e, seg_add]
    have c2 : n.1.V = seg (C.ln X).lab c (C.ln X).p ++ seg (C.ln X).lab c r := by
      have h4 := seg_per (C.ln X).per c 1 r
      rw [Int.one_mul] at h4
      rw [hV, hr, seg_add, h4]
    exact R.unbordered n.1.V n.1.lapV _ _ _ (seg_ne_nil _ _ (by omega)) (seg_ne_nil _ _ hpx) c1 c2

/-- **(G2)** The observer leaves a line of at least its own period before the first lap ends. -/
theorem less_than_lap (hX : C.line X) (n : C.Dir X) (per : (C.ln X).p ≤ n.1.p) : (tree hX).D ((tree hX).e n) < (tree hX).cut n 1 := by
  have h := (n.run hX).off_lap (n.e.dep hX).choose_spec (fun c q hq => n.no_lap hX per hq)
  show (n.e.dep hX).choose < (n.run hX).at (n.run hX).q + 1 * (n.1.p : Int)
  unfold Line.Run.at at h ⊢
  omega

end Scene

namespace Scene.Measure
open Clock LapD
variable [model121 : ReadingModel]
variable {R : Ranks O} {α : Type} {C : Scene R α} [Ungapped O]

/-- The gates of the reading, as far as (E1) needs them. -/
def gatesOf (d low top : Nat) : Gates.Three := ⟨((d - 1 : Nat) : Int) + 4, low, low + ((d - 1 : Nat) : Int), top, ((d - 1 : Nat) : Int)⟩

theorem good_of (six : 6 ≤ O.d) {low top : Nat} (l : 2 * O.d + 3 ≤ low) (t : low + 2 * O.e ≤ top) {X : α} (hX : C.line X) :
    Gates.Seen.Good4 (tree hX) (gatesOf O.d low top) := by
  have hd : O.d = O.e + 1 := rfl
  have dt : (tree hX).d = (O.e : Int) + 1 := by show (O.d : Int) = _; omega
  have de : ((O.d - 1 : Nat) : Int) = O.e := by omega
  refine { nn := ?_, e1 := ?_, low := ?_, m := ?_, h := ?_, high := ?_, few := ?_, two := ?_, dd := ?_, de := ?_ } <;>
    simp only [gatesOf, dt, de] <;> omega

/-- **(E1) for the price on an observer.** `z` follows the line `n`, which has at least the period of the observer, for `d + e` laps. -/
theorem follow_line (six : 6 ≤ O.d) {X : α} (hX : C.line X) (n : C.Dir X) (per : (C.ln X).p ≤ n.1.p) {z : C.Dest X}
    (on : (tree hX).agree z ((tree hX).e n) ((tree hX).cut n (O.d + O.e))) :
    (Policy.safePolicy C six).val hX z = (C.ln X).kap 200 ((tree hX).D z) ∨
    (Gates.Root (tree hX) n ∧ (Policy.safePolicy C six).val hX z =
      max ((C.ln X).kap 200 ((tree hX).D n.e)) ((C.ln X).kap 200 ((tree hX).D n.rev.e))) ∨
    ∃ r : C.Dir X, (Policy.safePolicy C six).val hX z = max ((C.ln X).kap 200 ((tree hX).D r.e)) ((C.ln X).kap 200 ((tree hX).D r.rev.e)) ∧
      Gates.Seen.Followed (tree hX) (gatesOf O.d (Policy.safePolicy C six).low (Policy.safePolicy C six).top) z r n := by
  let K := Policy.safePolicy C six
  have hd : O.d = O.e + 1 := rfl
  have de : ((O.d - 1 : Nat) : Int) = O.e := by omega
  have low : 2 * O.d + 3 ≤ K.low := by have := K.low_ge; omega
  haveI := good_of (C := C) six low K.top_ge hX
  have W : Gates.Lag (tree hX) (gatesOf O.d K.low K.top).law := by
    refine ⟨fun m n i ne hi a => ?_⟩
    have a : (tree hX).agree _ _ ((tree hX).cut m (i + (((O.d - 1 : Nat) : Int) + 4))) := a
    rw [de] at a
    exact synchronized9 C X hX m n i ne hi a
  have sh : Gates.Sharp (tree hX) (gatesOf O.d K.low K.top).e := by
    show Gates.Sharp (tree hX) ((O.d - 1 : Nat) : Int)
    rw [de]; exact sharp_at K.low hX
  have on' : (tree hX).agree z ((tree hX).e n) ((tree hX).cut n ((tree hX).d + (gatesOf O.d K.low K.top).e)) := by
    show (tree hX).agree z ((tree hX).e n) ((tree hX).cut n ((O.d : Int) + ((O.d - 1 : Nat) : Int)))
    rw [de]; exact on
  exact Gates.Seen.reading W sh (K.good hX) (model121.gate six hX) (less_than_lap hX n per) on'

/-- The lap of a price `kap 200 i` is the one of `i`. -/
theorem lap_kap (ℓ : Line O) (i : Int) : (ℓ.kap 200 i + ℓ.p) / (200 * (ℓ.p : Int)) = ℓ.up i := by
  have h := ℓ.up_spec i
  have p := ℓ.p_pos
  unfold Line.kap
  rw [Int.ediv_eq_iff_of_pos (by omega), Int.mul_left_comm (ℓ.up i) 200]
  omega

theorem lap_max (ℓ : Line O) (i j : Int) : (max (ℓ.kap 200 i) (ℓ.kap 200 j) + ℓ.p) / (200 * (ℓ.p : Int)) = max (ℓ.up i) (ℓ.up j) := by
  have p := ℓ.p_pos
  have mono : ∀ {x y : Int}, x ≤ y → (x + ℓ.p) / (200 * (ℓ.p : Int)) ≤ (y + ℓ.p) / (200 * (ℓ.p : Int)) :=
    fun h => Int.ediv_le_ediv (by omega) (by omega)
  rcases Int.le_total (ℓ.kap 200 i) (ℓ.kap 200 j) with h | h
  · have m := mono h
    rw [lap_kap, lap_kap] at m
    rw [Int.max_eq_right h, lap_kap, Int.max_eq_right m]
  · have m := mono h
    rw [lap_kap, lap_kap] at m
    rw [Int.max_eq_left h, lap_kap, Int.max_eq_left m]

/-- The place, in laps, where the observer leaves toward the end of `n`. -/
noncomputable def exit (X : Observer C) (n : C.Dir X.1) : Int := (C.ln X.1).up ((tree X.2).D n.e)

/-- The point `t` follows the line `n` for `k` laps, seen from the back end of `X`. -/
def Follows (X : Observer C) (t : Point C) (n : C.Dir X.1) (k : Int) : Prop := (tree X.2).agree (address X t) n.e ((tree X.2).cut n k)

/-- **(E1) in whole laps, for a point.** With six laps and the gates 15, 20, 25: a point which follows `n` through eleven is read at its own departure, or at the
larger exit toward `n`, or at the larger exit toward another line `r`, and then (E1b) holds for `r` and `n`. -/
theorem Follows.price (six : 6 ≤ O.d) {X : Observer C} {t : Point C} {n : C.Dir X.1} (per : (C.ln X.1).p ≤ n.1.p) (on : Follows X t n (O.d + O.e)) :
    (Policy.safePolicy C six).lap X.1 t.1 = raw X t ∨
    (Gates.Root (tree X.2) n ∧ (Policy.safePolicy C six).lap X.1 t.1 = max (exit X n) (exit X n.rev)) ∨
    ∃ r : C.Dir X.1, (Policy.safePolicy C six).lap X.1 t.1 = max (exit X r) (exit X r.rev) ∧
      Gates.Seen.Followed (tree X.2) (gatesOf O.d (Policy.safePolicy C six).low (Policy.safePolicy C six).top) (address X t) r n := by
  rw [address.cost]
  rcases follow_line six X.2 n per on with h | ⟨r, h⟩ | ⟨r, h, f⟩
  · left; rw [h, lap_kap, address.dep]; rfl
  · right; left; exact ⟨r, by rw [h, lap_max]; rfl⟩
  · right; right; exact ⟨r, by rw [h, lap_max]; rfl, f⟩

end Scene.Measure
end Paths
