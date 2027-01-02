import InfiniteBurnside.Odd.Frame.Burnside.Reading.Rotation
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Quotient

set_option autoImplicit false
set_option linter.unusedSectionVars false

/- The asymmetric weak projection rule, in one observer's coordinates.
   A first step and a third step suffice. -/

/- A single preferred occurrence suffices for a periodic middle. At a current
   observer the same occurrence gives a single guard independent of both
   the starting index on the observer and the eventual right collar. -/
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {U W Z : List A} {R : Ranks O}

namespace Old
/-- Vary the right endpoint. The collar starts at the indicated power. -/
theorem collar (lap : O.Lap U) (w : O.Pref (W ++ wpow U O.d ++ Z)) (b : G) :
    ∃ (k : Nat) (T : List A), O.Pref (W ++ wpow U O.d ++ T) ∧ S.ev T = gpow (S.ev U) k * b := by
  have ne := O.lap_ne _ lap
  obtain ⟨v, per, eq⟩ := exists_seq ne
  let ℓ : Line O := {
    vtx := vt S v
    lab := v
    p := U.length
    p_pos := List.length_pos_iff.mpr ne
    step := vt_step S v
    per := per
    lap := by rw [eq]; exact lap
    W := W
    Z := Z
    cross := by rw [eq]; exact w }
  have lv : ℓ.V = U := eq
  have zero : ℓ.vtx 0 = 1 := vt_zero S v
  obtain ⟨k, T, h⟩ := ℓ.exists_tail b
  have h1 := h (k + O.d) (by omega)
  rw [Nat.add_sub_cancel_left, lv] at h1
  have p := ℓ.far_pref (k + O.d) b
  rw [h1] at p
  refine ⟨k, T, p, ?_⟩
  have a := ℓ.ev_far (k + O.d) b
  have e := ℓ.ev_sg (show ℓ.pos (k + O.d) ≤ 0 by have := ℓ.pos_le (k + O.d); omega)
  rw [ℓ.sg_pos_zero, lv, zero, mul_one, S.ev_wpow] at e
  rw [h1, ← e, Nat.add_comm k, gp_add, S.ev_append, S.ev_append, S.ev_wpow,
      mul_assoc, mul_assoc] at a
  exact mul_left_cancel (mul_left_cancel a)

/-- Both endpoints are arbitrary. No ideal endpoint occurs in this statement. -/
theorem middle (lap : O.Lap U) (w : O.Pref (W ++ wpow U O.d ++ Z)) (a b : G) :
    ∃ (k : Nat) (P T : List A), ∀ i : Nat, O.d ≤ i →
      O.pref (a⁻¹ * (gpow (S.ev U) (k + i) * b)) = P ++ wpow U i ++ T := by
  obtain ⟨j, T, t, v⟩ := collar lap w b
  have h := w.inv
  rw [S.winv_append, S.winv_append, S.winv_wpow, ← List.append_assoc] at h
  obtain ⟨l, B, u, f⟩ := collar (O.lap_inv U lap) h a
  have p := u.inv
  rw [S.winv_append, S.winv_append, S.winv_wpow, S.winv_winv, S.winv_winv,
    ← List.append_assoc] at p
  rw [S.ev_winv, gp_inv] at f
  refine ⟨l + j, S.winv B, T, fun i hi => (Pref.splice lap p t hi).eq_pref ?_⟩
  rw [S.ev_append, S.ev_append, S.ev_winv, f, mul_inv_rev, inv_inv, S.ev_wpow, v,
    Nat.add_assoc, Nat.add_comm j i, gp_add, gp_add]
  group

end Old

/-- A prefix that runs past the finite collar of the reversed incoming path
    would spell a later lap on the current line. -/
private theorem no_entry {X : Line O} (cur : R.Cur X.V) (lap : O.Lap U) (late : ¬ R.Cur U)
    (w : O.Pref (W ++ wpow U O.d ++ Z))
    {D B J F : List A} {k : Nat} (hd : D.length ≤ B.length)
    (hk : B.length + U.length ≤ D.length + k * X.p)
    (e : D ++ wpow X.V k ++ J = B ++ wpow U 1 ++ F) : False := by
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨M, hM, c⟩ := prefix_cut e hd
  have h : M.length + U.length ≤ k * X.p := by rw [hM, List.length_append] at hk; omega
  rw [← List.append_assoc] at c
  obtain ⟨T, v, _⟩ := prefix_cut c.symm (by rw [List.length_append, length_wpow, length_wpow, X.length_V]; omega)
  apply R.stretch_no_later cur lap late w rfl 0 (0 + (k : Int) * X.p) M T
  rw [X.sg_phase X.phase_zero k rfl]
  exact v

/-- The cut is chosen once, before choosing b. -/
theorem observer_guard {X : Line O} (cur : R.Cur X.V) (lap : O.Lap U) (late : ¬ R.Cur U)
    (w : O.Pref (W ++ wpow U O.d ++ Z)) :
    ∃ g : G, ∀ b : G, ∃ k : Nat, ∀ i, k ≤ i → FiveAt X U g (gpow (S.ev U) i * b) := by
  obtain ⟨c, D, hD⟩ := X.exists_tail (S.ev W)⁻¹
  let m := D.length
  let B := W ++ wpow U m
  let P := B ++ wpow U 1
  let F := P ++ wpow U O.d
  have len : (S.winv D).length ≤ B.length := by
    have u := List.length_pos_iff.mpr (O.lap_ne _ lap)
    have := Nat.le_mul_of_pos_right m u
    dsimp [B]
    rw [List.length_append, length_wpow, S.length_winv]
    exact Nat.le_trans this (by omega)
  refine ⟨(S.ev W)⁻¹ * S.ev F, ?_⟩
  intro b
  obtain ⟨k, T, t, val⟩ := Old.collar lap w b
  refine ⟨m + 1 + O.d + 5 + k, ?_⟩
  intro i hi
  obtain ⟨s, hs⟩ : ∃ s, i = m + 1 + O.d + 5 + s + k := ⟨i - (m + 1 + O.d + 5 + k), by omega⟩
  let Y := wpow U s ++ T
  let H := wpow U 5 ++ Y
  have p : O.Pref (P ++ wpow U O.d ++ H) := by
    have p₀ := Old.Pref.splice lap t t (k := m + 1 + O.d + 5 + s) (by omega)
    simp only [wpow_add, List.append_assoc] at p₀
    simpa only [P, B, H, Y, List.append_assoc] using p₀
  let z := gpow (S.ev U) i * b
  have valz : S.ev (P ++ wpow U O.d ++ H) = S.ev W * z := by
    dsimp only [z]
    rw [hs, gp_add, mul_assoc, val.symm, ← S.ev_wpow]
    simp only [P, B, H, Y, wpow_add, List.append_assoc, S.ev_append, mul_assoc]
  refine ⟨c + B.length + U.length, ?_⟩
  intro j hj
  have hh := hD j (by omega)
  have ein : O.pref (S.ev W * X.back j) =
      S.winv D ++ wpow X.rev.V (j - c) ++ S.winv X.W := by
    rw [← inv_inv (X.back j), ← inv_inv (S.ev W), ← mul_inv_rev, O.pref_inv]
    change S.winv (X.far j (S.ev W)⁻¹) = _
    rw [hh, S.winv_append, S.winv_append, S.winv_wpow, X.rev_V, List.append_assoc]
  have e : S.ev W * z = (S.ev W * X.back j) * ((X.back j)⁻¹ * z) := by group
  have tri := O.cover (S.ev W * X.back j) ((X.back j)⁻¹ * z) P U H lap (by
    rw [← e, ← valz]; exact p)
  rcases tri with ⟨a, A', L, _, l⟩ | ⟨A', a, L, _, l⟩
  · have rc : R.Cur X.rev.V := by rw [X.rev_V]; exact R.cur_inv _ cur
    have hlen := Nat.le_mul_of_pos_right (j - c) X.rev.p_pos
    exact False.elim (no_entry rc lap late w len (k := j - c) (by omega) (ein.symm.trans l))
  · refine ⟨L ++ [a], Y, ?_, ?_⟩
    · change O.pref ((X.back j)⁻¹ * z) = _
      rw [l]
      simp only [H, List.append_assoc, List.cons_append, List.nil_append]
    · have e₁ : S.ev F * S.ev H = S.ev W * z := by rw [← S.ev_append]; exact valz
      have e₂ := O.ev_pref ((X.back j)⁻¹ * z)
      rw [l, ← List.singleton_append, ← List.append_assoc, S.ev_append] at e₂
      apply mul_right_cancel (b := S.ev H)
      rw [mul_assoc, mul_assoc, e₁, inv_mul_left, e₂, mul_inv_left]

end Paths

/- From pointwise stabilization to one tight segment. This uses the
   actual coordinates of the 7-lap construction. -/
namespace Paths
variable {G : Type} [Grp G]

def walk (t : G) (i : Int) : G :=
  if 0 ≤ i then gpow t i.toNat else gpow t⁻¹ (-i).toNat

theorem walk_nat (t : G) (i : Nat) : walk t i = gpow t i := by
  simp [walk]

theorem walk_minus (t : G) (i : Nat) : walk t (-↑i) = gpow t⁻¹ i := by
  cases i with
  | zero => simp [walk, gpow]
  | succ i => simp only [walk, if_neg (by omega : ¬ 0 ≤ -(↑(i + 1 : Nat) : Int)),
    Int.neg_neg, Int.toNat_natCast]

theorem walk_succ (t : G) (i : Int) : walk t (i + 1) = t * walk t i := by
  by_cases h : 0 ≤ i
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, i = ↑k := ⟨i.toNat, by omega⟩
    rw [← Int.natCast_succ, walk_nat, walk_nat, gpow]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, i = -(↑(k + 1 : Nat) : Int) := ⟨(-i - 1).toNat, by omega⟩
    rw [walk_minus, show -(↑(k + 1 : Nat) : Int) + 1 = -(k : Int) by omega, walk_minus, gpow,
      mul_inv_left]

theorem walk_add (t : G) (i j : Int) : walk t (i + j) = walk t i * walk t j := by
  have h : ∀ k : Nat, ∀ l : Int, walk t (k + l) = gpow t k * walk t l := by
    intro k
    induction k with
    | zero => intro l; simp only [Int.natCast_zero, Int.zero_add, gpow, one_mul]
    | succ k ih =>
      intro l
      rw [show (↑(k + 1 : Nat) : Int) + l = ↑k + l + 1 by omega, walk_succ, ih, gpow, mul_assoc]
  by_cases p : 0 ≤ i
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, i = ↑k := ⟨i.toNat, by omega⟩
    rw [walk_nat, h]
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, i = -(k : Int) := ⟨(-i).toNat, by omega⟩
    apply mul_left_cancel (a := gpow t k)
    rw [← h, walk_minus, gp_inv, mul_inv_left, show ↑k + (-↑k + j) = j by omega]

end Paths
