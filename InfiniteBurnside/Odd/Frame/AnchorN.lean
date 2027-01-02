import InfiniteBurnside.Odd.Frame.TranslateLapN
import InfiniteBurnside.Odd.Frame.Ideal121

/-! # Points near a line or an end

Each object has a short point (`anchor_tight`), for a line also far away along it
(`anchor_slide`). If the points `gⁱ b` run to an end and `g` turns each line by less than
half a turn, there is a point near this end (`endpoint121`). -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
namespace Paths.Scene.Measure.SpinN
open Tight (dst)
open Sharp Sharp.Ideal Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) (hn : Room O.d n) [Paths.Scene.Ungapped O] [Paths.Scene.Measure.Narrow O]
local notation "P" => coord r₀ markSize n hn

theorem anchor_move {X : Obj R} (g : G)
    (a : G) (h : (P).Tight (.point a) X) :
    (P).Tight (.point (g * a)) (act g X) := by
  intro Y ly ne
  obtain ⟨Z, rfl⟩ := (act_moves r₀ g).surj Y
  have lz := (act_line_iff g Z).mp ly
  have zx : Z ≠ X := fun e => ne (congrArg (act g) e)
  have e := dist r₀ markSize n hn g lz (a := .point a)
    (fun he => by rw [← he] at lz; exact lz) zx.symm
  exact Int.lt_of_le_of_lt (Int.le_of_eq e) (h _ lz zx)

theorem anchor_orbit {X Y : Obj R} (odd : n % 2 = 1)
    (o : Sharp.Rot.Orbit (turns r₀ markSize n hn odd) X Y) : ∃ g, Y = act g X := by
  induction o with
  | refl x => exact ⟨1, (act_one x).symm⟩
  | step Z m lZ _ ih =>
    obtain ⟨g, h⟩ := ih
    exact ⟨g * tau Z (m * n), h.trans (act_mul g _ _)⟩

theorem anchor_tight (odd : n % 2 = 1) (X : Obj R) :
    ∃ a : G, (P).Tight (.point a) X := by
  obtain ⟨f, u, t⟩ := (turns r₀ markSize n hn odd).good
    (o := .point (1 : G)) (fun h => h) X
  have o := Sharp.Rot.Word.orbit _ u X
  obtain ⟨g, hg⟩ := anchor_orbit r₀ markSize n hn odd o
  rw [hg] at t
  have h := anchor_move r₀ markSize n hn g⁻¹ 1 t
  rw [act_mul, inv_mul, act_one] at h
  exact ⟨_, h⟩

theorem anchor_slide (odd : n % 2 = 1) (X : Obj R) (lx : IsLine X) (target : Int) :
    ∃ a : G, (P).Tight (.point a) X ∧ (P).a < dst ((P).p X (.point a)) target ∧
      dst ((P).p X (.point a)) target < (P).H := by
  obtain ⟨a, t⟩ := anchor_tight r₀ markSize n hn odd X
  let m := (target + (P).a - (P).p X (.point a)) / 20100 + 1
  have trans : Line.Trans (tau X m) ((allScene r₀).ln X)
      ((allScene r₀).ln (act (tau X m) X)) (-m) := by
    rw [tau_fix lx]
    obtain ⟨q, rfl⟩ := (isLine_iff X).mp lx
    exact Raw.turn_trans _ _
  have slide := coord_move r₀ markSize n hn lx trans (z := .point a) (by
    intro e
    rw [← e] at lx
    exact lx)
  have tight := anchor_move r₀ markSize n hn (tau X m) a t
  rw [tau_fix lx] at tight slide
  change (P).p X (.point (tau X m * a)) = _ at slide
  refine ⟨_, tight, ?_⟩
  rw [slide]
  have room : (P).a + 20100 < (P).H := by
    have l := (P).lam_pos
    have h := (P).half
    have u : (P).lam = 20100 * (O.d + 3 : Int) + 1 := rfl
    omega
  have pos : 0 < (P).a := by have := (P).sizes; omega
  unfold dst
  dsimp only [m]
  omega

/-- Pointwise stabilization in one direction and small local turns suffice.
    No backward endpoint enters the statement. -/
theorem endpoint121 (odd : n % 2 = 1) (p : Obj R → Int) (g : G) (b : Nat → G)
    (orb : ∀ i, b (i + 1) = g * b i)
    (fw : ∀ X, IsLine X → ∃ K, ∀ i, K ≤ i → (P).p X (.point (b i)) = p X)
    (turn : ∀ X, IsLine X → X ≠ act g⁻¹ X → (P).d X (act g⁻¹ X) (act g X) < (P).H) :
    ∃ a : G, ∀ X, IsLine X → dst ((P).p X (.point a)) (p X) < (P).H := by
  have V : Samples (P) p (.point (b 0)) (.point (b 1)) := by
    apply forward_isometry (g := act g) (r := act g⁻¹) (v := fun i => Obj.point (R := R) (b i))
      (fun _ h => h) _ fw _ _ turn
    · intro i
      exact congrArg Obj.point (orb i)
    · intro X x
      exact ⟨(act_line_iff _ _).mpr x, by rw [act_mul, mul_inv, act_one]⟩
    · intro Y y z a hz ha
      exact dist r₀ markSize n hn g y hz ha
  obtain ⟨a, pt, t⟩ := Sharp.Ideal.endpoint (turns r₀ markSize n hn odd) V (by
    intro X x
    obtain ⟨a, f, u, v⟩ := anchor_slide r₀ markSize n hn odd X x (p X)
    exact ⟨.point a, fun h => h, f, u, v⟩)
  cases a with
  | point a => exact ⟨a, t⟩
  | line _ => exact False.elim (pt trivial)

end Paths.Scene.Measure.SpinN
