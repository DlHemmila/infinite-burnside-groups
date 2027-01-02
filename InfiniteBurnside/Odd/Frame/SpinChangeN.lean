import InfiniteBurnside.Odd.Frame.SpinN

/-! # Correcting a lift by one turn

If an element turns a line `X` by more than half a turn, a turn about `X` makes it better
(`change`). -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure.SpinN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1) (B : Ridge.Bend O.d (Policy.safePolicy (allScene r₀) d).top n)
local notation "τ" => turns r₀ d n hn odd
local notation "K" => Policy.safePolicy (allScene r₀) d
local notation "P" => ridge111 (K) d n (roomy d hn) B
local notation "𝕃" => Observer (allScene r₀)
local notation "g" => spins r₀ d n hn B

theorem displaced {Q : Type} {B : Sharp.Proj Q} (t : Sharp.Rot B) {k : Int}
    (h : k ≠ 0) (x z : Q) (l : B.line x) (e : x ≠ z) :
    2*B.H ≤ B.d x z (t.rot x k z) := by
  have := B.sizes.2.2.2
  unfold Sharp.Proj.d Tight.dst
  rw [t.shift x k z l e.symm]
  by_cases a : 1 ≤ k
  · have w := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ 2*B.H by omega)
    rw [Int.one_mul] at w; omega
  have w := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ 2*B.H by omega)
  rw [Int.neg_mul,Int.one_mul] at w; omega

theorem change_fixed (s t : G) (X : 𝕃) (fixX : move r₀ s X = X)
    (hi : (P).H < (g t).angle X) (lo : (g (s*t)).angle X < (P).H)
    (far : ∀ Z, X ≠ Z → 2*(P).H ≤ (P).D X Z (move r₀ s Z)) :
    Ridge.Motion.Change (g t) (g (s*t)) X := by
  have back : move r₀ (s*t)⁻¹ X = move r₀ t⁻¹ X := by
    rw [mul_inv_rev,←move_mul]
    have := move_back r₀ s X
    rw [fixX] at this
    rw [this]
  have ne := (Ridge.Motion.high_ne hi).2
  rw [backward] at ne
  have nt := (Ridge.Motion.high_ne hi).1
  rw [forward] at nt
  refine ⟨hi,lo,?_,?_,?_,?_,?_⟩
  · rw [angle,angle,back,←move_mul]
    have j := (P).tri X (move r₀ t X) (move r₀ t⁻¹ X) (move r₀ s (move r₀ t X)) ne
    rw [(P).sym X (move r₀ t X) (move r₀ t⁻¹ X)] at j
    exact Int.le_trans (far _ nt) j
  · rw [backward,backward,back]
  · intro Z z
    rw [forward] at z
    rw [forward,forward,←move_mul];exact far _ z
  · intro Z
    rw [forward,forward,forward,forward,←move_mul,←move_mul]
    have v := isometry r₀ d n hn B s X (move r₀ t X) (move r₀ t Z)
    rwa [fixX] at v
  refine ⟨move r₀ s,move_inj _ _,move_onto _ _,fun Y => ?_⟩
  rw [edge,edge,←move_mul]
  have w := isometry r₀ d n hn B s Y X (move r₀ t X)
  rwa [fixX] at w

include odd in
theorem change (t : G) (X : 𝕃) (hi : (P).H < (g t).angle X) :
    ∃ f : G, toNew R n f = toNew R n t ∧ Ridge.Motion.Change (g t) (g f) X := by
  obtain ⟨e,h⟩ := Ridge.Motion.high_ne hi
  rw [backward] at h
  rw [forward] at e
  have hv := hi
  rw [angle] at hv
  have hv := above r₀ d n hn B _ _ _ h e hv
  obtain ⟨k,small⟩ := (τ).exists_reduce (X:=X.val) X.2 (distinct h.symm) (distinct e.symm)
  have nz : k ≠ 0 := by
    rintro rfl
    rw [(τ).zero _ _ X.2] at small
    exact Int.lt_asymm hv small
  let s := tau X.val (k*n)
  have fixed : move r₀ s X = X := Subtype.ext (tau_fix X.2 (k*n))
  have fx (Z : 𝕃) (nz : X ≠ Z) : X ≠ move r₀ s Z :=
    fun a => nz (move_inj r₀ s X Z (fixed.trans a))
  refine ⟨s*t,by rw [toNew_mul,tau_gap,one_mul],change_fixed r₀ d n hn B s t X fixed hi ?_ ?_⟩
  · have : move r₀ s⁻¹ X = X := by
      have := move_back r₀ s X
      rwa [fixed] at this
    rw [angle,mul_inv_rev,←move_mul,this,←move_mul]
    exact (below r₀ d n hn B _ _ _ h (fx _ e)).mpr small
  intro Z l
  exact whole r₀ d n hn B _ _ _ l (fx _ l) (displaced (τ) nz _ _ X.2 (distinct l))
end Paths.Scene.Measure.SpinN
