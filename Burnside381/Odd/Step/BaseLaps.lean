import Burnside381.Odd.Frame.Chain111
import Burnside381.Odd.Step.Pivot
import Burnside381.Odd.Step.TileBridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # Laps on the base and departures, and the cases of a real chain -/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b : Point C}

/-- `k ≥ d` laps of the observer on `a → b`, in its own direction: the departures are at least `k - d` apart. -/
theorem laps_forward (B : Tile O (C.pt a.1) (C.pt b.1)) (e : B.L = C.ln X.1) (k7 : O.d ≤ B.k) :
    raw X a + ((B.k : Int) - O.d) ≤ raw X b := by
  obtain ⟨u, U, ha⟩ := B.L.exists_ray (C.pt a.1)
  obtain ⟨v, V, hr⟩ := B.L.rev.exists_ray (C.pt a.1)
  obtain ⟨w, W, hb⟩ := B.L.exists_ray (C.pt b.1)
  have lo := B.rear_bound B.rear_base (by omega) hr
  have hi := B.front_bound B.front_base (by omega) hb
  have p0 := B.L.p_pos
  obtain ⟨q, hq⟩ := id B.phase
  have near : u < B.q + O.d * B.L.p := Int.lt_of_not_ge fun h =>
    ha.no_overlap hr B.phase (by rw [Int.sub_self, Int.zero_mul] at lo; omega) h
  rw [e] at ha hb near hi hq
  have ea : atPoint X a = u := (point_dep X a).unique ⟨0, fun _ _ => ⟨_, ha⟩⟩
  have eb : atPoint X b = w := (point_dep X b).unique ⟨0, fun _ _ => ⟨_, hb⟩⟩
  unfold raw
  rw [ea, eb]
  have h1 := (Line.up_iff (ℓ := C.ln X.1) (i := u) (y := q + O.d)).mpr (by rw [Int.add_mul]; omega)
  have h2 : q + (B.k : Int) ≤ (C.ln X.1).up w := by
    apply Int.le_of_not_gt
    intro lt
    have := (Line.up_iff (ℓ := C.ln X.1) (i := w) (y := q + B.k - 1)).mp (by omega)
    rw [Int.sub_mul, Int.add_mul, Int.one_mul] at this
    have := (C.ln X.1).p_pos
    omega
  omega

theorem laps_apart (B : Tile O (C.pt a.1) (C.pt b.1)) (way : C.Way X.1 B.L) (k7 : O.d ≤ B.k) :
    (B.k : Int) - O.d ≤ dst (raw X a) (raw X b) := by
  rcases way with e | e
  · have := laps_forward B e k7
    unfold dst; omega
  · have := laps_forward (X := X) B.flip (by show B.L.rev = _; rw [e, Line.rev_rev]) k7
    have k : B.flip.k = B.k := rfl
    rw [k] at this
    unfold dst; omega

/-- **A line with at least `2 d + 4` laps on the base is visible.** -/
theorem not_pinned [Ungapped O] [Narrow O] (K : Policy C) (B : Tile O (C.pt a.1) (C.pt b.1))
    (way : C.Way X.1 B.L) (size : 2 * O.d + 4 ≤ B.k) : ¬ (views111 K).Pinned X a b := by
  intro p
  have h1 := p.close
  have h2 := laps_apart B way (by omega)
  have h1 : dst (raw X a) (raw X b) ≤ O.d + 3 := h1
  omega

open Policy in
/-- The three cases of a real chain of corrections, for every odd `n` with enough room. -/
theorem chain_cases [Ungapped O] [Narrow O] (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n) (odd : n % 2 = 1)
    {a b u z : Point (allScene r₀)}
    (t : (Safe111.coord r₀ d n hn).Tight a.1 b.1)
    (tu : (Safe111.coord r₀ d n hn).Tight a.1 u.1)
    (tz : (Safe111.coord r₀ d n hn).Tight b.1 z.1)
    (c : (Safe111.turns r₀ d n hn odd).Orbit u.1 z.1) :
    let F := views111 (safePolicy (allScene r₀) d)
    u = z ∨ (∃ X, F.Pinned X a b ∧ F.Across a b u z X) ∨ ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ F.Sequence (n / 2) a b u z i :=
  (corridor111 r₀ d n hn odd t (Sharp.Rot.corridor c u.2 a.2 b.2 t tu tz) u.2 z.2).cases (by
    have l := (safePolicy (allScene r₀) d).low_ge
    have t := (safePolicy (allScene r₀) d).top_ge
    have de : O.d = O.e+1 := rfl
    have h := hn.lift
    have c := hn.cap
    rw [safe_top] at *
    constructor <;> omega)

end Paths.Scene.Measure
