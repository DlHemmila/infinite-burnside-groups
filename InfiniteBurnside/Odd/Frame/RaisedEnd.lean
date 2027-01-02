import InfiniteBurnside.Odd.Frame.TranslateLap
import InfiniteBurnside.Odd.Step.FollowReal

/-!
# A raised point does not hide laps from the far end

Let the path `A → B` show `k` laps of `X` and behind them eleven laps (`d + e`) of a line `Z` with at least the period of `X`. The price of `X` on `Z` is
read from the back end of `Z`. In general this end sees five of the `k` laps less. But if the price of `B` on `X` is not its departure, then nothing is lost:

* `back_exit`: by (E1) either `Z` itself raises the price, and then the back end of `Z` leaves `X` later than `B` does. Or another line `R` raises it, and then
  the back end of `Z` follows `R` for eleven laps, so that it leaves `X` where `B` does.
* `far_side`: so the path from the back end of `Z` to `A` shows all `k` laps of `X`, and `A` has on `Z` the price of `X` if `k` is at least the highest gate.

This is used in the transverse test for the powers. No bound on the size of the correction is needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}

/-- The laps shown by a path lie between the two departures. -/
theorem Track.span {L : Line O} {a b : G} {p r e : Int} {k i j : Nat} {U V : List A} (x : Track L p k a b i j) (dk : O.d ≤ k)
    (ha : L.rev.IsRay a r U) (hb : L.IsRay b e V) : -r ≤ p ∧ p + k * L.p ≤ e := by
  constructor
  · obtain ⟨P, _, st⟩ := x.str
    have st := st.mono dk
    obtain ⟨T, f⟩ := st.word
    have bl : L.Block a b p O.d := ⟨P, T, by rw [f, List.append_assoc], Line.end_of st.phase f st.src⟩
    exact ((Line.block_iff ha hb st.phase).mp bl).1
  · obtain ⟨P, _, st⟩ := x.rev.str
    have st := st.mono dk
    obtain ⟨T, f⟩ := st.word
    have bl : L.rev.Block b a (-(p + (k : Int) * L.p)) O.d := ⟨P, T, by rw [f, List.append_assoc], Line.end_of st.phase f st.src⟩
    have h := ((Line.block_iff (ℓ := L.rev) (by rw [Line.rev_rev]; exact hb) ha st.phase).mp bl).1
    omega

variable [Ungapped O] {X Z : Observer C} {a b : Point C}

theorem up_lt {L : Line O} {x y : Int} (h : L.up x < L.up y) : x < y := by
  apply Int.lt_of_not_ge
  intro le
  have h1 := L.up_spec x
  have h2 := L.up_spec y
  have pos := L.p_pos
  have : L.up y ≤ L.up x := by
    apply Int.le_of_not_gt
    intro lt
    have := Int.mul_le_mul_of_nonneg_right (show L.up x + 1 ≤ L.up y by omega) (show (0 : Int) ≤ L.p by omega)
    rw [Int.add_mul] at this
    omega
  omega

/-- The forward direction of the line `Z`, seen from `X`. -/
def forwardDir (ne : X ≠ Z) : C.Dir X.1 := ⟨C.ln Z.1, Z.1, Z.2, (distinct ne).symm, .inl rfl⟩

/-- **The back end of `Z` leaves `X` no earlier than a raised point behind `Z` does.** -/
theorem back_exit (six : 6 ≤ O.d) (ne : X ≠ Z) (per : (C.ln X.1).p ≤ (C.ln Z.1).p) {q : Int}
    (see : Line.Shows (C.ln X.1).back (C.ln Z.1) q (O.d + O.e) (C.pt b.1))
    (raised : (Policy.safePolicy C six).lap X.1 b.1 ≠ raw X b) :
    ∃ e, Dep (C.ln X.1) (C.ln Z.1).back e ∧ atPoint X b ≤ e := by
  let n : C.Dir X.1 := forwardDir ne
  have on : Follows X b n (O.d + O.e) := by
    have h := Policy.shown_cut (s := fun _ => C.pt b.1) X.2 n (a := O.d + O.e) (by omega) (q := q) ⟨0, fun _ _ => see⟩
    rw [Int.natCast_add] at h
    exact h
  have df : Dep (C.ln X.1) (C.ln Z.1).back ((tree X.2).D n.rev.e) := by
    show Dep (C.ln X.1) n.val.back _
    rw [← n.e_rev]; exact (n.rev.e.dep X.2).choose_spec
  refine ⟨_, df, ?_⟩
  have db : (tree X.2).D (address X b) = atPoint X b := address.dep X b
  have early (m : C.Dir X.1) {c : Int} (h : (O.d : Int) ≤ c) : (tree X.2).D m.e < (tree X.2).cut m c :=
    Int.lt_of_lt_of_le ((tree X.2).off m) ((tree X.2).cut_mono m h)
  rcases Follows.price six per on with h | ⟨_, h⟩ | ⟨r, h, f⟩
  · exact (raised h).elim
  · have same : (tree X.2).D (address X b) = (tree X.2).D n.e :=
      (tree X.2).dep _ _ _ ((tree X.2).symm _ _ _ on) (early n (by omega))
    have ex : exit X n = raw X b := by unfold exit raw; rw [← same, db]
    rw [ex] at h
    have gt : raw X b < exit X n.rev := by
      rcases Int.le_total (exit X n.rev) (raw X b) with le | le
      · rw [Int.max_eq_left le] at h; exact (raised h).elim
      · rw [Int.max_eq_right le] at h; omega
    exact Int.le_of_lt (up_lt gt)
  · have h1 : (tree X.2).D (address X b) = (tree X.2).D r.e := by
      refine (tree X.2).dep _ _ _ ((tree X.2).symm _ _ _ f.on) (early r ?_)
      show (O.d : Int) ≤ (O.d : Int) + 2 * ((O.d - 1 : Nat) : Int); omega
    have h2 : (tree X.2).D n.rev.e = (tree X.2).D r.e := by
      refine (tree X.2).dep _ _ _ ((tree X.2).symm _ _ _ f.back) (early r ?_)
      show (O.d : Int) ≤ (O.d : Int) + ((O.d - 1 : Nat) : Int); omega
    rw [← db, h1, h2]; exact Int.le_refl _

/-- **The far side.** -/
theorem far_side (six : 6 ≤ O.d) (ne : X ≠ Z) (per : (C.ln X.1).p ≤ (C.ln Z.1).p) {p q : Int} {k i j : Nat}
    (x : Track (C.ln X.1) p k (C.pt a.1) (C.pt b.1) i j) (top : (Policy.safePolicy C six).top ≤ k)
    (see : Line.Shows (C.ln X.1).back (C.ln Z.1) q (O.d + O.e) (C.pt b.1))
    (raised : (Policy.safePolicy C six).lap X.1 b.1 ≠ raw X b) :
    (Policy.safePolicy C six).grid Z.1 X.1 = (Policy.safePolicy C six).grid Z.1 a.1 := by
  have l := (Policy.safePolicy C six).low_ge
  have t := (Policy.safePolicy C six).top_ge
  have dt : O.d ≤ (Policy.safePolicy C six).top := by omega
  obtain ⟨e, ⟨j₀, he⟩, le⟩ := back_exit six ne per see raised
  obtain ⟨r, U, ha⟩ := (C.ln X.1).rev.exists_ray (C.pt a.1)
  obtain ⟨j₁, hb⟩ := point_dep X b
  obtain ⟨V, hb⟩ := hb j₁ (Nat.le_refl _)
  obtain ⟨lo, hi⟩ := x.span (by omega) ha hb
  obtain ⟨_, _, st⟩ := x.str
  have short : ((Policy.safePolicy C six).top : Int) * (C.ln X.1).p ≤ k * (C.ln X.1).p :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have vis : C.Displays Z.1 X.1 (Policy.safePolicy C six).top (fun _ => C.pt a.1) := by
    refine ⟨(C.ln X.1).rev, -(p + ((Policy.safePolicy C six).top : Int) * (C.ln X.1).p), .inr rfl, 0, fun _ _ => ?_⟩
    refine ⟨(C.ln X.1).rev_phase (st.phase.add _), j₀, fun m hm => ?_⟩
    obtain ⟨W, hw⟩ := he m hm
    exact (Line.bridge ha hw st.phase lo (by omega) dt).flip st.phase
  unfold Policy.grid Policy.lap
  rw [(Policy.safePolicy C six).freeze Z.2 X.2 (distinct ne).symm (point_ne a Z) (.inl ⟨a.2, rfl⟩) vis]

/-- **The near side.** -/
theorem near_side (six : 6 ≤ O.d) (ne : X ≠ Z) {q : Int}
    (see : Line.Shows (C.ln X.1).back (C.ln Z.1) q (Policy.safePolicy C six).top (C.pt b.1)) :
    (Policy.safePolicy C six).grid X.1 Z.1 = (Policy.safePolicy C six).grid X.1 b.1 := by
  have vis : C.Displays X.1 Z.1 (Policy.safePolicy C six).top (fun _ => C.pt b.1) := ⟨_, q, .inl rfl, 0, fun _ _ => see⟩
  unfold Policy.grid Policy.lap
  rw [(Policy.safePolicy C six).freeze X.2 Z.2 (distinct ne) (point_ne b X) (.inl ⟨b.2, rfl⟩) vis]

end Paths.Scene.Measure
