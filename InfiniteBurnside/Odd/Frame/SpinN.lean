import InfiniteBurnside.Odd.Frame.BaseN
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Pass

/-! # How an element moves the lines of a stage

`move t X` is the image of the line `X`, and `spins t` records the prices of these images on
all lines. `angle`: the distance between the images of `X` under `t⁻¹` and `t`. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure.SpinN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1) (B : Ridge.Bend O.d (Policy.safePolicy (allScene r₀) d).top n)
local notation "π" => coord r₀ d n hn
local notation "K" => Policy.safePolicy (allScene r₀) d
local notation "P" => ridge111 (K) d n (roomy d hn) B
local notation "𝕃" => Observer (allScene r₀)

noncomputable def move (t : G) (X : 𝕃) : 𝕃 :=
  ⟨act t X.val,(act_line_iff _ _).mpr X.property⟩

section
omit [Ungapped O] [Narrow O]
theorem move_one (X : 𝕃) : move r₀ 1 X = X :=
  Subtype.ext (act_one _)

theorem move_mul (s t : G) (X : 𝕃) :
    move r₀ s (move r₀ t X) = move r₀ (s*t) X := Subtype.ext (act_mul _ _ _)

theorem move_back (t : G) (X : 𝕃) : move r₀ t⁻¹ (move r₀ t X) = X := by
  rw [move_mul,inv_mul,move_one]

theorem move_inj (t : G) (X Y : 𝕃) (e : move r₀ t X = move r₀ t Y) : X=Y := by
  have := congrArg (move r₀ t⁻¹) e
  rwa [move_back,move_back] at this

theorem move_onto (t : G) (X : 𝕃) : ∃ Y, move r₀ t Y = X :=
  ⟨move r₀ t⁻¹ X, by rw [move_mul,mul_inv,move_one]⟩

end

theorem gap_d (X Y Z : 𝕃) (xy : X ≠ Y) (xz : X ≠ Z) : 20100 * gap (K) X Y Z = (π).d X.1 Y.1 Z.1 := by
  rw [gap_eq (K) xy xz, ← Policy.grid_dst]; rfl

/-- Less than half a turn is the same for the bent distance. -/
theorem below (X Y Z : 𝕃) (xy : X ≠ Y) (xz : X ≠ Z) : (P).D X Y Z < (P).H ↔ (π).d X.1 Y.1 Z.1 < (π).H := by
  rw [← gap_d r₀ d n hn X Y Z xy xz]
  have a := B.half _ (gap_nonneg (K) X Y Z)
  have b := B.tie _ (gap_nonneg (K) X Y Z)
  have h : (π).H = 10050 * n := rfl
  have e : (P).D X Y Z = B.f (gap (K) X Y Z) := rfl
  have u : (P).H = B.H := rfl
  rw [h, e, u]
  have o := B.odd
  constructor <;> intro l <;> omega

/-- More than half a turn is the same. -/
theorem above (X Y Z : 𝕃) (xy : X ≠ Y) (xz : X ≠ Z) (h : (P).H < (P).D X Y Z) : (π).H < (π).d X.1 Y.1 Z.1 := by
  rw [← gap_d r₀ d n hn X Y Z xy xz]
  have a := (B.half _ (gap_nonneg (K) X Y Z)).mp h
  show 10050 * n < _
  omega

/-- A full turn stays a full turn. -/
theorem whole (X Y Z : 𝕃) (xy : X ≠ Y) (xz : X ≠ Z) (h : 2 * (π).H ≤ (π).d X.1 Y.1 Z.1) : 2 * (P).H ≤ (P).D X Y Z := by
  rw [← gap_d r₀ d n hn X Y Z xy xz] at h
  change 2 * (10050 * n) ≤ _ at h
  exact B.full _ (by omega)

theorem dist (t : G) {X a b : Obj R} (lx : IsLine X) (ax : a ≠ X) (bx : b ≠ X) :
    (π).d (act t X) (act t a) (act t b) = (π).d X a b := by
  obtain ⟨u,hu⟩ := (act_moves r₀ t).ln X lx
  have l := coord_move r₀ d n hn lx hu ax
  have r := coord_move r₀ d n hn lx hu bx
  unfold Sharp.Proj.d Tight.dst
  rw [l,r];omega

theorem isometry (t : G) (X Y Z : 𝕃) :
    (P).D (move r₀ t X) (move r₀ t Y) (move r₀ t Z) = (P).D X Y Z := by
  show B.f _ = B.f _
  congr 1
  by_cases y : X = Y
  · subst Y;rw [gap_self,gap_self]
  by_cases z : X = Z
  · subst Z;rw [gap_sym,gap_sym (K) X,gap_self,gap_self]
  have a := gap_d r₀ d n hn X Y Z y z
  have b := gap_d r₀ d n hn _ _ _ (fun e => y (move_inj r₀ t _ _ e)) (fun e => z (move_inj r₀ t _ _ e))
  have c : (π).d (move r₀ t X).1 (move r₀ t Y).1 (move r₀ t Z).1 = (π).d X.1 Y.1 Z.1 :=
    dist r₀ d n hn t X.2 (distinct (Ne.symm y)) (distinct (Ne.symm z))
  omega

noncomputable def spins (t : G) : Ridge.Motion (P) where
  f i := move r₀ (walk t i)
  zero X := by rw [show walk t 0 = 1 by simp [walk,gpow]];exact move_one _ X
  add i j X := by rw [move_mul,walk_add]
  dist i := isometry r₀ d n hn B (walk t i)

local notation "g" => spins r₀ d n hn B
theorem forward (t : G) (X : 𝕃) : (g t).f 1 X = move r₀ t X := by
  change move _ (walk t 1) _ = _
  rw [show walk t 1 = t by simp [walk,gpow,mul_one]]

theorem backward (t : G) (X : 𝕃) : (g t).f (-1) X = move r₀ t⁻¹ X := by
  change move _ (walk t (-1)) _ = _
  rw [show walk t (-1) = t⁻¹ by simp [walk,gpow,mul_one]]

theorem angle (t : G) (X : 𝕃) :
    (g t).angle X = (P).D X (move r₀ t⁻¹ X) (move r₀ t X) := by
  unfold Ridge.Motion.angle;rw [forward,backward]

theorem edge (t : G) (X Z : 𝕃) :
    (g t).Edge X Z = (P).D Z X (move r₀ t X) := by
  unfold Ridge.Motion.Edge;rw [forward]

end Paths.Scene.Measure.SpinN
