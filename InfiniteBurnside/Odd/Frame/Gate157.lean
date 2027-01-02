import InfiniteBurnside.Odd.Frame.Collar157

set_option autoImplicit false

/-!
# A one-point test for exact projection

Read the same destination from both ends of a single periodic line.
Measure the two departures in the same direction along the line.
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line

variable {ℓ : Line O} {a b : G} {q u : Int} {B : List A} {k : Nat}

/-- Locate the partial lap using only the reverse ray to a. -/
theorem Cut.reverse (cut : ℓ.Cut a b q k) (hk : O.d ≤ k)
    (ra : ℓ.rev.IsRay a u B) :
    q + O.e * ℓ.p - ℓ.p < -u ∧ -u < q + O.e * ℓ.p := by
  have e2 := O.two_le ℓ.p
  have h6 := O.d_mul (ℓ.p : Int)
  have hd : ((O.d * ℓ.p : Nat) : Int) = O.d * ℓ.p := Int.natCast_mul _ _
  obtain ⟨ph, T, no, ⟨L, side⟩, read⟩ := cut
  let r := q + O.e * (ℓ.p : Int)
  have pr : ℓ.Phase r := ph.add O.e
  let P := L ++ [ℓ.lab (-1)]
  have w : O.pref (a⁻¹ * b) = P ++ wpow ℓ.V k ++ T := by
    unfold P
    rw [side]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  -- Identify the vertex before the k-lap tail from a single long side.
  obtain ⟨i, _, hi, word, _⟩ := read 0
  simp only [Int.natCast_zero, Int.zero_mul, Int.sub_zero, wpow_zero, List.append_nil] at hi word
  have addr : ℓ.vtx r * S.ev (wpow ℓ.V k ++ T) = b := by
    have hseg : sg ℓ.lab q r = wpow ℓ.V (O.e - 1) ++ ℓ.V := by
      have h := wpow_add ℓ.V (O.e - 1) 1
      rw [show O.e - 1 + 1 = O.e by have := O.e_pos; omega, wpow_succ ℓ.V 0, wpow_zero, List.append_nil] at h
      rw [ℓ.sg_phase (hi := r) ph O.e rfl, h]
    have big : ℓ.far i b = (ℓ.W ++ sg ℓ.lab (ℓ.pos i) r) ++ (wpow ℓ.V k ++ T) := by
      rw [word, sg_split ℓ.lab hi (by unfold r; omega : q ≤ r), hseg, wpow_succ ℓ.V k]
      simp only [List.append_assoc]
    have path := ℓ.ev_far i b
    rw [big, S.ev_append, S.ev_append, ℓ.ev_sg (by unfold r; omega : ℓ.pos i ≤ r)] at path
    rw [mul_assoc, mul_assoc] at path
    exact mul_left_cancel (mul_left_cancel path)
  have src : ℓ.vtx r * (S.ev P)⁻¹ = a := by
    have ev := O.ev_pref (a⁻¹ * b)
    rw [w, List.append_assoc, S.ev_append, ← addr, ← mul_assoc] at ev
    have e := mul_right_cancel ev
    rw [e]; group
  have pref := O.pref_pref (a⁻¹ * b)
  rw [w, show k = O.d + (k - O.d) by omega, wpow_add, List.append_assoc P,
    List.append_assoc (wpow ℓ.V O.d), ← List.append_assoc P] at pref
  obtain ⟨le, initial⟩ := ra.before_mark pref pr src
  constructor
  · apply Int.lt_of_not_ge
    intro early
    have piece : sg ℓ.lab (-u) r = sg ℓ.lab (-u) (q + O.e * ℓ.p - ℓ.p) ++ ℓ.V := by
      rw [sg_split ℓ.lab early (by unfold r; omega : q + O.e * (ℓ.p : Int) - ℓ.p ≤ r),
        ℓ.sg_phase ph.pred 1 (by unfold r; omega), wpow_succ, wpow_zero, List.append_nil]
    apply no
    refine ⟨S.winv B ++ sg ℓ.lab (-u) (q + O.e * ℓ.p - ℓ.p), ?_⟩
    rw [w, initial, piece, wpow_succ ℓ.V k]
    simp only [List.append_assoc]
  · change -u < r
    by_cases eq : -u = r
    case neg => omega
    rw [eq, show sg ℓ.lab r r = [] by simp [sg, seg_zero], List.append_nil] at initial
    have stop := congrArg S.winv initial.symm
    unfold P at stop
    rw [S.winv_winv, S.winv_append, S.winv_singleton, List.singleton_append] at stop
    exfalso; apply ra.stop _ _ stop
    rw [ℓ.rev_lab, eq, show r-1 = r+(-1) by omega, ℓ.lab_phase pr]

end Line
namespace Line

/-- Read one destination from the two ends. The second departure,
written in the forward coordinate, is internal to lap `e`
starting at the first phase at or after the first departure. -/
def Gate (ℓ : Line O) (s : Nat → G) : Prop :=
  ∃ e u, Dep ℓ s e ∧ Dep ℓ.rev s u ∧
    ℓ.nextPhase e + O.e * ℓ.p - ℓ.p < -u ∧ -u < ℓ.nextPhase e + O.e * ℓ.p

variable {ℓ : Line O} {s : Nat → G} {e : Int}

end Line

end Paths
