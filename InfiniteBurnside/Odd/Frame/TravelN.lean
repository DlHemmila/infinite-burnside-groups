import InfiniteBurnside.Odd.Frame.AnchorN
import InfiniteBurnside.Odd.Frame.LiftRowN

/-! # Along the powers of an element

Let `t` move no line by half a turn or more, and let its powers run to an end in both
directions (`StableToward`). Then there are points `x` and `y` such that `x` and `tʲ y` are
short for each other for all large `j` (`long_tight`). -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
namespace Paths.Scene.Measure.SpinN
open Tight (dst)
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) (hn : Room O.d n) [Paths.Scene.Ungapped O] [Paths.Scene.Measure.Narrow O]
local notation "P" => coord r₀ markSize n hn
def StableToward (t : G) (p : Obj R → Int) : Prop :=
  ∀ X, IsLine X → ∀ b : G, ∃ k : Nat, ∀ i, k ≤ i →
    (P).p X (.point (gpow t i * b)) = p X

theorem small_inv {t : G} (s : SmallAt r₀ markSize n hn t) : SmallAt r₀ markSize n hn t⁻¹ := by
  intro X l ne
  rw [inv_inv] at ne ⊢
  rw [show (P).d X (act t X) (act t⁻¹ X) = (P).d X (act t⁻¹ X) (act t X) by
        unfold Sharp.Proj.d dst; omega]
  apply s X l
  intro e
  have h := congrArg (act t) e
  rw [act_mul, mul_inv, act_one] at h
  exact ne h.symm

theorem d_move_pt (t : G) {X : Obj R} (lx : IsLine X) (a b : G) :
    (P).d (act t X) (.point (t * a)) (.point (t * b)) = (P).d X (.point a) (.point b) :=
  dist r₀ markSize n hn t (a := .point a) (b := .point b) lx
    (fun e => by rw [← e] at lx; exact lx) (fun e => by rw [← e] at lx; exact lx)

noncomputable def readAt (X : Obj R) (t z : G) (i : Int) : Int := (P).p X (.point (walk t i * z))

theorem motion_step (t : G) {X : Obj R} (lx : IsLine X) (a b : G) (k i : Int) :
    dst (readAt r₀ markSize n hn (act (walk t k) X) t a (k + i))
        (readAt r₀ markSize n hn (act (walk t k) X) t b k) =
      dst (readAt r₀ markSize n hn X t a i) ((P).p X (.point b)) := by
  unfold readAt
  rw [walk_add, mul_assoc]
  exact d_move_pt r₀ markSize n hn _ lx _ _

local notation "read" => readAt r₀ markSize n hn
variable {p q : Obj R → Int} {t x y : G}

def NearEnd (p : Obj R → Int) (x : G) : Prop :=
  ∀ X, IsLine X → dst ((P).p X (.point x)) (p X) < (P).H

theorem end_point (odd : n % 2 = 1) (s : SmallAt r₀ markSize n hn t)
    (fp : StableToward r₀ markSize n hn t p) : ∃ x : G, NearEnd r₀ markSize n hn p x :=
  endpoint121 r₀ markSize n hn odd p t (fun i => gpow t i * 1)
    (by intro i; exact mul_assoc t (gpow t i) 1) (fun X l => fp X l 1) s

/-- Any integer translate of an anchor is an anchor at the same end. -/
theorem near_shift (fp : StableToward r₀ markSize n hn t p) (nx : NearEnd r₀ markSize n hn p x)
    (i : Int) : NearEnd r₀ markSize n hn p (walk t i * x) := by
  intro X lx
  let Y := act (walk t (-i)) X
  have ly : IsLine Y := (act_line_iff _ _).mpr lx
  have e : act (walk t i) Y = X := by
    unfold Y
    rw [act_mul, ← walk_add, Int.add_right_neg, show walk t 0 = 1 by rfl, act_one]
  obtain ⟨b, hb⟩ := fp Y ly 1
  obtain ⟨a, ha⟩ := fp X lx 1
  obtain ⟨k, j, ej, kb, ja⟩ : ∃ k j : Nat, i + ↑k = (j : Int) ∧ b ≤ k ∧ a ≤ j :=
    ⟨b + a + (-i).toNat, b + a + i.toNat, by omega, by omega, by omega⟩
  have eq := motion_step r₀ markSize n hn t ly 1 x i k
  rw [e, ej] at eq
  unfold readAt at eq
  rw [walk_nat, walk_nat, ha j ja, hb k kb] at eq
  have h := nx Y ly
  unfold dst at eq h ⊢
  omega

theorem local_window (fp : StableToward r₀ markSize n hn t p)
    (bq : StableToward r₀ markSize n hn t⁻¹ q) (nx : NearEnd r₀ markSize n hn p x)
    (ny : NearEnd r₀ markSize n hn q y) (X : Obj R) (lx : IsLine X) :
    ∃ k : Nat, ∀ i j : Int, k ≤ j - i → dst (read X t x i) (read X t y j) < (P).H := by
  obtain ⟨a, ha⟩ := fp X lx y
  obtain ⟨b, hb⟩ := bq X lx x
  refine ⟨a + b, ?_⟩
  intro i j hij
  unfold readAt
  by_cases e : (a : Int) ≤ j
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, j = ↑m := ⟨j.toNat, by omega⟩
    rw [walk_nat, ha m (by omega)]
    exact near_shift r₀ markSize n hn fp nx i X lx
  obtain ⟨m, rfl⟩ : ∃ m : Nat, i = -(m : Int) := ⟨(-i).toNat, by omega⟩
  rw [walk_minus, hb m (by omega)]
  have h := near_shift r₀ markSize n hn bq ny (-j) X lx
  rw [walk_reverse] at h
  unfold dst at h ⊢
  omega

theorem list_window (fp : StableToward r₀ markSize n hn t p)
    (bq : StableToward r₀ markSize n hn t⁻¹ q) (nx : NearEnd r₀ markSize n hn p x)
    (ny : NearEnd r₀ markSize n hn q y) (L : List (Obj R)) :
    ∃ k : Nat, ∀ X ∈ L, IsLine X → ∀ i j : Int, k ≤ j - i →
      dst (read X t x i) (read X t y j) < (P).H := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons X L ih =>
    obtain ⟨a, ha⟩ := ih
    by_cases lx : IsLine X
    · obtain ⟨b, hb⟩ := local_window r₀ markSize n hn fp bq nx ny X lx
      refine ⟨a + b, ?_⟩
      intro Y h ly i j hij
      rcases List.mem_cons.mp h with e | f
      · subst Y; exact hb i j (by omega)
      · exact ha Y f ly i j (by omega)
    · refine ⟨a, ?_⟩
      intro Y h ly
      rcases List.mem_cons.mp h with e | f
      · subst Y; exact False.elim (lx ly)
      · exact ha Y f ly

private theorem shift_read (t a b : G) {X : Obj R} (lx : IsLine X) (i j : Int) :
    dst (read (act (walk t i) X) t a i) (read (act (walk t i) X) t b (i + j)) =
    (P).d X (.point a) (.point (walk t j * b)) := by
  unfold readAt
  rw [walk_add, mul_assoc]
  exact d_move_pt r₀ markSize n hn _ lx _ _

omit [Ungapped O] [Narrow O] in
private theorem unshift_one {X : Obj R} (lx : IsLine X) (j : Int)
    (h : OneOn (allScene r₀) X (walk t j * y) (t * (walk t j * y))) :
    OneOn (allScene r₀) (act (walk t (-j)) X) y (t*y) := by
  have r := OneOn.move (walk t (-j)) lx h
  rw [← mul_assoc t, ← walk_succ, ← mul_assoc, ← mul_assoc, ← walk_add, ← walk_add,
      Int.add_left_neg, ← Int.add_assoc, Int.add_left_neg, Int.zero_add,
      show walk t 0 = 1 by rfl, one_mul, show walk t 1 = t by
        change t * 1 = t; exact mul_one t] at r
  exact r

/-- Replace the diameter estimate by the finite support of a single lap
on either first increment. -/
theorem large_window (framed : Framed O) (s : SmallAt r₀ markSize n hn t)
    (fp : StableToward r₀ markSize n hn t p)
    (bq : StableToward r₀ markSize n hn t⁻¹ q) (nx : NearEnd r₀ markSize n hn p x)
    (ny : NearEnd r₀ markSize n hn q y) :
    ∃ k : Nat, ∀ j : Nat, k ≤ j → RealN.Close r₀ markSize n hn x (gpow t j * y) := by
  obtain ⟨L, l⟩ := finite_one (allScene r₀) x (t*x)
  obtain ⟨M, m⟩ := finite_one (allScene r₀) y (t*y)
  obtain ⟨k, h⟩ := list_window r₀ markSize n hn fp bq nx ny (L ++ M)
  refine ⟨k, ?_⟩
  intro j hj X lx _
  change IsLine X at lx
  rw [← walk_nat]
  by_cases seen : ∃ i : Int, act (walk t i) X ∈ L ++ M
  · obtain ⟨i, e⟩ := seen
    have z := h _ e ((act_line_iff _ _).mpr lx) i (i + j) (by omega)
    rw [shift_read r₀ markSize n hn t x y lx] at z
    exact z
  obtain ⟨a, ha⟩ := fp X lx x
  obtain ⟨b, hb⟩ := fp X lx y
  by_cases fix : X = act t X
  · have all : ∀ i : Nat, act (walk t i) X = X := by
      intro i
      induction i with
      | zero => rw [walk_nat, gpow, act_one]
      | succ i ih => rw [Int.natCast_succ, walk_succ, ← act_mul, ih, ← fix]
    rw [← shift_read r₀ markSize n hn t x y lx (↑(a + b)) j, all]
    unfold readAt
    rw [← Int.natCast_add, walk_nat, walk_nat, ha _ (by omega), hb _ (by omega)]
    have v : (P).H = 10050 * n := rfl
    have := hn.size
    unfold dst
    omega
  apply Int.lt_of_not_ge
  intro far
  obtain hh|hh|hh|hh := exceptional r₀ markSize n hn framed s lx fix far
  · exact seen ⟨0, by rw [show walk t 0 = 1 by rfl, act_one]; exact List.mem_append_left _ (l X lx hh)⟩
  · exact seen ⟨-↑j, List.mem_append_right _
      (m _ ((act_line_iff _ _).mpr lx) (unshift_one r₀ lx j hh))⟩
  · exact seen ⟨1, by rw [show walk t 1 = t from mul_one t]
                      exact List.mem_append_left _ (l _ ((act_line_iff _ _).mpr lx) hh)⟩
  · have lz := (act_line_iff t X).mpr lx
    have v := unshift_one r₀ lz j hh
    have hit := m _ ((act_line_iff _ _).mpr lz) v
    rw [act_mul, show walk t (-↑j) * t = walk t (-↑j + 1) by
      rw [walk_add, show walk t 1 = t from mul_one t]] at hit
    exact seen ⟨-↑j + 1, List.mem_append_right _ hit⟩

theorem long_tight (framed : Framed O) (odd : n % 2 = 1) (s : SmallAt r₀ markSize n hn t)
    (fp : StableToward r₀ markSize n hn t p) (bq : StableToward r₀ markSize n hn t⁻¹ q) :
    ∃ x y : G, ∃ k : Nat, ∀ j : Nat, k ≤ j → RealN.Close r₀ markSize n hn x (gpow t j * y) := by
  obtain ⟨x, hx⟩ := end_point r₀ markSize n hn odd s fp
  obtain ⟨y, hy⟩ := end_point r₀ markSize n hn odd (small_inv r₀ markSize n hn s) bq
  exact ⟨x, y, large_window r₀ markSize n hn framed s fp bq hx hy⟩

end Paths.Scene.Measure.SpinN
