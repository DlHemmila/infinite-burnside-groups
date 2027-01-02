import InfiniteBurnside.Odd.Frame.RootFarEnd
import InfiniteBurnside.Odd.Gates.FiveD

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-! # The sharp rule for lines, from the rule of `t + 2` laps -/

namespace Paths
namespace LapD
open Line Scene.Measure
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {ℓ n m : Line O}

/-- The exchange rule for `s` laps. For `s = O.d` it is `Framed`. -/
def Exch (s : Nat) (O : Old S) : Prop := ∀ V, O.Lap V → Both7 O.pref s V

private theorem suffix_of {V W W' : List A} (p : W <:+ V) (q : W' <:+ V) (o : W.length ≤ W'.length) : W <:+ W' := by
  rcases List.suffix_or_suffix_of_suffix p q with h | h
  · exact h
  · rw [h.eq_of_length (by have := h.length_le; omega)]; simp

theorem last_suffix {L N : Line O} {i j : Nat} (τ : L.Run N) (ii : τ.i₁ ≤ i) (jj : τ.j₁ ≤ j)
    (big : O.d ≤ j) (room : N.pos j < τ.s)
    {U : List A} (x : U <:+ L.far i (N.rev.back j)) (y : U <:+ N.far j (N.rev.back j)) :
    U.length + (τ.U i).length ≤ (L.far i (N.rev.back j)).length := by
  obtain ⟨le, w⟩ := τ.word i j ii jj
  let B := sg N.lab τ.s (-(N.pos j)) ++ N.Z
  have wb : L.far i (N.rev.back j) = τ.U i ++ B := by rw [w, List.append_assoc]
  apply Nat.le_of_not_lt
  intro lt
  have shorter : B.length < U.length := by rw [wb, List.length_append] at lt; omega
  obtain ⟨Q, z, f, ne⟩ := τ.last i ii
  have p : z :: B <:+ L.far i (N.rev.back j) := by
    refine ⟨Q, ?_⟩
    rw [wb, f, List.append_assoc]; rfl
  have h : N.lab (τ.s - 1) :: B <:+ N.far j (N.rev.back j) := by
    refine ⟨N.W ++ sg N.lab (N.pos j) (τ.s - 1), ?_⟩
    rw [N.far_cross (by omega), ← N.sg_phase (N.phase_pos j) (j + j) (N.pos_neg_add j j),
      sg_split N.lab (by omega : N.pos j ≤ τ.s) le, sg_snoc N.lab room]
    simp only [B, List.append_assoc, List.nil_append, List.cons_append]
  have xx := suffix_of p x (by simp; omega)
  have yy := suffix_of h y (by simp; omega)
  have eq := (suffix_of xx yy (by simp)).eq_of_length (by simp)
  exact ne (List.cons.inj eq).1

/-- If the two rays toward the ends of `N` have separated at `q`, the joint must precede `q + t p`. -/
theorem through {t : Nat} (ex : Exch (t + 2) O) {L M N : Line O} {q c : Int} (ρ : L.Run M) (τ : L.Run N)
    (ag : L.Agree M.rev.back N.rev.back c) (phase : M.Phase q) (room : ρ.s ≤ q - M.p)
    (long : ρ.at (q + ((t : Int) + 1) * M.p) ≤ c) (joint : ρ.at (q + (t : Int) * M.p) ≤ τ.σ) :
    L.Agree N.rev.back N.back (ρ.at q + 1) := by
  have tp : (0 : Int) ≤ (t : Int) * M.p := Int.mul_nonneg (by omega) (by omega)
  rw [Int.add_mul, Int.one_mul] at long
  obtain ⟨j₀, r⟩ := ρ.read (by omega : ρ.s ≤ q + ((t : Int) * M.p + M.p)) ag.symm long
  refine ⟨j₀ + τ.j₁ + O.d + (-(τ.s - 1)).toNat, fun j hj => ?_⟩
  obtain ⟨i₀, r⟩ := r j (by omega)
  refine ⟨i₀ + ρ.i₁ + τ.i₁, fun i hi => ?_⟩
  obtain ⟨F, cut⟩ := r i (by omega)
  have ph : M.Phase (q - M.p) := by
    rw [show q - M.p = q + (-1) * M.p by omega]
    exact phase.add _
  let P := ρ.U i ++ sg M.lab ρ.s (q - M.p)
  have eq : L.far i (N.rev.back j) = P ++ wpow M.V (t + 2) ++ F := by
    rw [cut, sg_split M.lab room (by omega : q - M.p ≤ q + ((t : Int) * M.p + M.p)),
      M.sg_phase ph (t + 2) (by rw [Int.natCast_add, Int.add_mul]; omega), ← List.append_assoc]
  have len := ρ.len_to (i := i) (by omega) room
  change (P.length : Int) = _ at len
  have cov : Flank M.V P F (L.far i (N.back j)) (N.far j (N.rev.back j)) := by
    apply ex _ M.lapV
    rw [show (L.back i)⁻¹ * N.back j * ((N.back j)⁻¹ * N.rev.back j) = (L.back i)⁻¹ * N.rev.back j by group]
    exact eq
  rcases cov with ⟨x, U, T, head, e⟩ | ⟨U, y, T, tail, e⟩
  · have v : ∃ D, L.far i (N.rev.back j) = P ++ M.V ++ x :: D := by
      refine ⟨U ++ wpow M.V t ++ F, ?_⟩
      rw [eq, wpow_succ, wpow_succ, head]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨D, hD⟩ := v
    have f : ∀ E : List A, P ++ M.V ++ x :: E = P ++ M.V ++ [x] ++ E := by
      intro E; simp
    rw [hD, e, f D, f T]
    apply take_same
    rw [List.length_append, List.length_singleton, List.length_append, M.length_V]
    unfold Line.idx Line.Run.at at *
    omega
  · exfalso
    have left : y :: (M.V ++ F) <:+ L.far i (N.rev.back j) := by
      refine ⟨P ++ wpow M.V t ++ U, ?_⟩
      rw [eq, wpow_succ' M.V (t + 1), wpow_succ' M.V t, tail]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have upper := last_suffix τ (by omega) (by omega) (by omega) (by have := N.pos_le j; omega) left ⟨T, e.symm⟩
    have line := τ.len i (by omega)
    rw [eq] at upper
    simp only [List.length_cons, List.length_append, length_wpow, M.length_V] at upper
    have tt : (((t + 2) * M.p : Nat) : Int) = (t : Int) * M.p + 2 * M.p := by rw [Int.natCast_mul, Int.natCast_add, Int.add_mul]; omega
    unfold Line.Run.at at *
    omega

open Scene Clock
variable {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

/-- **The sharp rule for lines, for the real paths**, from the exchange rule for `t + 2` laps. -/
theorem sharp {t : Nat} (ex : Exch (t + 2) O) (hX : C.line X) : Gates.Sharp (tree hX) ((t : Int) + 1) := by
  intro m n c i meet pos birth far
  let ρ := m.run hX
  let τ := n.run hX
  change n.b hX ≤ ρ.at ρ.q + i * m.val.p at birth
  change ρ.at ρ.q + (i + ((t : Int) + 1)) * m.val.p ≤ c at far
  change τ.σ < ρ.at ρ.q + (i + ((t : Int) + 1) - 1) * m.val.p
  rw [show i + ((t : Int) + 1) - 1 = i + t by omega, Int.add_mul]
  rw [Int.add_mul] at far
  have le := Int.mul_le_mul_of_nonneg_right pos (Int.natCast_nonneg m.val.p)
  apply Int.lt_of_not_ge
  intro late
  have h := through ex ρ τ meet (ρ.q_phase.add i) (by have := ρ.q_ge; omega)
    (by unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)
  rw [← n.e_rev] at h
  have cap := (n.b_spec hX _).mp h
  unfold Line.Run.at at cap birth
  omega

end LapD
end Paths
