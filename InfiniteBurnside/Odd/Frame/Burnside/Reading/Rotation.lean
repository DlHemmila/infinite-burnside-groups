import InfiniteBurnside.Odd.Frame.ClearProjection
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.Burnside.Reading.Lines

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Rotations on actual lines

`tau X m` moves along the line `X` by `m` laps. The rotation at `X` by `k` turns acts by
`tau X (k * n)`. `Ker R n` is the group that these full turns generate.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}

namespace Scene

/-- The element that moves a line along itself by `m` laps. -/
noncomputable def Raw.turn (a : Raw R) (m : Int) : G :=
  a.2 * vt S a.w (m * a.1.1.length) * a.2⁻¹

theorem Raw.turn_zero (a : Raw R) : a.turn 0 = 1 := by
  unfold Raw.turn
  rw [Int.zero_mul, vt_zero]
  group

theorem Raw.turn_add (a : Raw R) (m k : Int) : a.turn m * a.turn k = a.turn (m + k) := by
  unfold Raw.turn
  have h := vt_move S a.w_per m (k * a.1.1.length)
  have e : (m + k) * (a.1.1.length : Int) = k * a.1.1.length + m * a.1.1.length := by
    rw [Int.add_mul]
    omega
  rw [e, ← h]
  group

/-- It is read off any vertex of the line. -/
theorem Raw.turn_vtx (a : Raw R) (m x : Int) :
    a.ln.vtx (x + m * a.1.1.length) * (a.ln.vtx x)⁻¹ = a.turn m := by
  rw [a.ln_vtx, a.ln_vtx, ← vt_move S a.w_per]
  unfold Raw.turn
  group

/-- The line is its own translate, with the phase vertex moved back. -/
theorem Raw.turn_trans (a : Raw R) (m : Int) : Line.Trans (a.turn m) a.ln a.ln (-m) := by
  refine a.trans (a.turn m) a.2 (-m) ?_
  have h := vt_move S a.w_per m (-m * a.1.1.length)
  have e : -m * (a.1.1.length : Int) + m * a.1.1.length = 0 := by rw [Int.neg_mul]; omega
  rw [e, vt_zero] at h
  have h2 : a.turn m * (a.2 * vt S a.w (-m * a.1.1.length)) =
      a.2 * (vt S a.w (m * a.1.1.length) * vt S a.w (-m * a.1.1.length)) := by
    unfold Raw.turn
    group
  rw [h2, h, mul_one]

noncomputable def tau : Obj R → Int → G
  | .point _, _ => 1
  | .line q, m => (pickRep q).turn m

theorem tau_zero (X : Obj R) : tau X 0 = 1 := by
  cases X with
  | point g => rfl
  | line q => exact Raw.turn_zero _

theorem tau_add (X : Obj R) (m k : Int) : tau X m * tau X k = tau X (m + k) := by
  cases X with
  | point g => exact one_mul 1
  | line q => exact Raw.turn_add _ m k

theorem tau_fix {X : Obj R} (hX : IsLine X) (m : Int) : act (tau X m) X = X := by
  obtain ⟨q, rfl⟩ := (isLine_iff X).mp hX
  refine congrArg Obj.line ?_
  obtain ⟨a, ha⟩ : ∃ a : Raw R, a = pickRep q := ⟨_, rfl⟩
  have hq : q = Quotient.mk (rawSetoid R) a := by rw [ha, pickRep_eq]
  show actLine ((pickRep q).turn m) q = q
  rw [← ha]
  conv => lhs; rw [hq]
  conv => rhs; rw [hq]
  refine (Quotient.sound (s := rawSetoid R) (a := a) (b := a.at_ (a.turn m * a.2)) ?_).symm
  refine ⟨rfl, m, ?_⟩
  show a.turn m * a.2 = _
  unfold Raw.turn
  group

/-- The turn at a translate is the conjugate. -/
theorem tau_conj (t : G) {Y : Obj R} (hY : IsLine Y) (m : Int) :
    tau (act t Y) m * t = t * tau Y m := by
  obtain ⟨q, rfl⟩ := (isLine_iff Y).mp hY
  obtain ⟨u, h⟩ := act_ln t q
  show (pickRep (actLine t q)).turn m * t = t * (pickRep q).turn m
  obtain ⟨b, hb⟩ : ∃ b : Raw R, b = pickRep (actLine t q) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Raw R, a = pickRep q := ⟨_, rfl⟩
  rw [← hb, ← ha] at h ⊢
  have hp : b.1.1.length = a.1.1.length := h.p
  have hpa : (a.ln.p : Int) = a.1.1.length := rfl
  rw [← b.turn_vtx m 0, h.vtx, h.vtx, hp, hpa]
  have e : (0 : Int) + m * a.1.1.length + u * a.1.1.length =
      (0 + u * a.1.1.length) + m * a.1.1.length := by omega
  rw [e, ← a.turn_vtx m (0 + u * a.1.1.length)]
  group

variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) [Paths.Scene.Ungapped O]

/-- The rotation at `X`, `k` times. -/
noncomputable def rotation (X : Obj R) (k : Int) (z : Obj R) : Obj R := act (tau X (k * n)) z

/-! ### The relations of the new group -/

variable (R) in
/-- The products of the elements that move some current line by a multiple of `n`
laps.  They are the relations of the new group. -/
inductive Ker (n : Int) : G → Prop
  | one : Ker n 1
  | step (X : Obj R) (k : Int) (g : G) : Ker n g → Ker n (tau X (k * n) * g)

omit [Paths.Scene.Ungapped O] in
theorem Ker.mul {n : Int} {g h : G} (hg : Ker R n g) (hh : Ker R n h) : Ker R n (g * h) := by
  induction hg with
  | one => rw [one_mul]; exact hh
  | step X k g _ ih => rw [mul_assoc]; exact .step X k _ ih

omit [Paths.Scene.Ungapped O] in
theorem Ker.of_tau (n : Int) (X : Obj R) (k : Int) : Ker R n (tau X (k * n)) := by
  have := Ker.step X k 1 (Ker.one (R := R) (n := n))
  rw [mul_one] at this
  exact this

omit [Paths.Scene.Ungapped O] in
theorem Ker.inv {n : Int} {g : G} (hg : Ker R n g) : Ker R n g⁻¹ := by
  induction hg with
  | one => rw [inv_one]; exact .one
  | step X k g _ ih =>
    rw [mul_inv_rev]
    refine ih.mul ?_
    have h : (tau X (k * n))⁻¹ = tau X (-k * n) := by
      apply inv_eq_of_mul
      rw [tau_add, Int.neg_mul, Int.add_right_neg, tau_zero]
    rw [h]
    exact .of_tau n X _

/- They form a normal subgroup. -/
omit [Paths.Scene.Ungapped O] in
theorem Ker.conj {n : Int} {g : G} (hg : Ker R n g) (t : G) : Ker R n (t * g * t⁻¹) := by
  induction hg with
  | one =>
    have : t * 1 * t⁻¹ = 1 := by group
    rw [this]
    exact .one
  | step X k g _ ih =>
    have h : t * (tau X (k * n) * g) * t⁻¹ = (t * tau X (k * n) * t⁻¹) * (t * g * t⁻¹) := by group
    rw [h]
    refine Ker.mul ?_ ih
    cases X with
    | point x =>
      show Ker R n (t * 1 * t⁻¹)
      have : t * 1 * t⁻¹ = 1 := by group
      rw [this]
      exact .one
    | line q =>
      have h2 : t * tau (.line q) (k * n) * t⁻¹ = tau (act t (.line q)) (k * n) := by
        rw [← tau_conj t (Y := .line q) trivial]
        group
      rw [h2]
      exact .of_tau n _ _

end Scene

end Paths
