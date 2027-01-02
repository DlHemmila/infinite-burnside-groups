import InfiniteBurnside.Odd.Gates.ModelD
import InfiniteBurnside.Odd.Frame.Crossless

/-!
Short runs: what the gates and the rule about the overlap (`NoReturn.Separated`) give for an early departure.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Gates.Short97
open Clock
variable {N Z : Type} {T : Tree N Z} {Γ : Law} [Fits T Γ]
  {z u : Z} {R n : N} {φ : Int → Int}

theorem price_ge (W : Lag T Γ) (z : Z) : φ (T.D z) ≤ value T Γ φ z := by
  rcases value_trace (T := T) (Γ := Γ) (φ := φ) z with e | ⟨n, h⟩
  · exact Int.le_of_eq e.symm
  · rw [value_high W h, h.1.dep]
    exact Int.le_max_left _ _

/-- The higher target must use the other end of the root. Either it
reaches the initial high gate or the chain really takes a step. -/
theorem raised (W : Lag T Γ) (first : ∀ p, Γ.g [] p = Γ.hi)
    (same : T.D u = T.D z) (lt : value T Γ φ u < value T Γ φ z) :
    ∃ R, High T Γ z R ∧ φ (T.D z) < φ (T.D (T.e (T.rev R))) ∧
      (T.agree z (T.e R) (H T Γ R) ∨ ∃ n, Step T Γ z (init R) n) := by
  have ge := price_ge (φ := φ) W u
  rw [same] at ge
  rcases value_trace (T := T) (Γ := Γ) (φ := φ) z with eq | ⟨R, h⟩
  · omega
  refine ⟨R, h, ?_, ?_⟩
  · rw [value_high W h, ← h.1.dep] at lt
    omega
  by_cases hit : T.agree z (T.e R) (H T Γ R)
  · exact .inl hit
  right
  have early : ¬ behind T Γ z (init R) := by
    unfold behind gate
    simp only [init, first]
    exact hit
  apply Classical.byContradiction
  intro none
  have s : side T Γ z (init R) = false := by simp [side, early]
  have low := End.stop (T := T) (Γ := Γ) (z := z) (init R)
    (fun n t => none ⟨n, t⟩)
  have bad := h.2.unique W h.1.on low
  rw [s] at bad
  simp [init] at bad

/-- The true letter start of a successor is strictly past the start
of the final block of its predecessor's low display. -/
theorem successor_start {s : State N} (st : Step T Γ z s n)
    (on : T.agree z (T.e s.line) (L T Γ s.line)) :
    T.cut s.line (Γ.lo - T.d) < T.σ n := by
  obtain ⟨k, _, a, off⟩ := st.leave.beyond
  have lt : L T Γ s.line < k := Int.lt_of_not_ge fun le => off (down on le)
  have nn := Fits.nn (T := T) (Γ := Γ)
  have low := Fits.low (T := T) (Γ := Γ)
  apply Int.lt_of_not_ge
  intro early
  exact T.only s.line n _ (Γ.lo - T.d) st.leave.ne.symm
    (swap on (down a (Int.le_of_lt lt))) (by omega) early
    (by rw [Int.sub_add_cancel]; exact Int.le_refl _)

end Gates.Short97

namespace Paths.LapD.Short97
open Scene Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {ℓ n : Line O}

/-- (O) improves Run.early from a block to one lap. -/
theorem one_lap (apart : NoReturn.Separated O) (ρ : Run ℓ n) :
    ¬ Agree ℓ n.rev.back n.back (ρ.at (ρ.q + n.p)) := by
  intro h
  have hq := ρ.q_ge
  obtain ⟨j₀, read⟩ := ρ.read (x := ρ.q + n.p) (by omega) h.symm (Int.le_refl _)
  let j := j₀ + (-ρ.q).toNat
  let k := O.d + (ρ.q + n.p).toNat
  obtain ⟨i₀, read⟩ := read j (by unfold j; omega)
  let i := i₀ + ρ.i₁
  have hi : ρ.i₁ ≤ i := by unfold i; omega
  obtain ⟨D, word⟩ := read i (by unfold i; omega)
  have p : sg n.lab ρ.q (ρ.q + n.p) = n.V := by
    rw [n.sg_phase ρ.q_phase 1 (by simp), wpow_succ, wpow_zero, List.append_nil]
  rw [sg_split n.lab hq (by omega : ρ.q ≤ ρ.q + n.p), p, ← List.append_assoc] at word
  have jl : n.pos j ≤ ρ.q := by have := n.pos_le j; unfold j at *; omega
  have kh : ρ.q + n.p ≤ -(n.pos k) := by have := n.pos_le k; unfold k at *; omega
  have axis := n.far_cross (j := j) (k := k) (by unfold k; omega)
  rw [← n.sg_phase (n.phase_pos j) (j+k) (n.pos_neg_add j k),
    sg_split n.lab jl (by omega : ρ.q ≤ -(n.pos k)),
    sg_split n.lab (by omega : ρ.q ≤ ρ.q + n.p) kh, p] at axis
  have path : O.pref ((n.back j)⁻¹ * n.rev.back k) =
      (n.W ++ sg n.lab (n.pos j) ρ.q) ++ n.V ++ (sg n.lab (ρ.q + n.p) (-(n.pos k)) ++ n.Z) := by
    simpa only [far, List.append_assoc] using axis
  apply apart (o := ℓ.back i) n.lapV path word
  have src : n.back j * S.ev (n.W ++ sg n.lab (n.pos j) ρ.q) = n.vtx ρ.q := by
    rw [back, S.ev_append, n.vtx_sg jl]
    group
  rw [src, ← ρ.src_at hi hq]

variable {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

theorem early (apart : NoReturn.Separated O) (hX : C.line X) (J : C.Dir X) :
    (tree hX).b J < (tree hX).cut J 1 := by
  apply Int.lt_of_not_ge
  intro le
  have a := (J.b_spec hX _).mpr le
  rw [J.e_rev] at a
  apply one_lap apart (J.run hX)
  change Line.Agree _ J.1.rev.back J.1.back ((J.run hX).at (J.run hX).q + 1 * (J.1.p : Int)) at a
  unfold Run.at at *
  rw [Int.one_mul] at a
  rw [show (J.run hX).σ + ((J.run hX).q + (J.1.p : Int) - (J.run hX).s) =
      (J.run hX).σ + ((J.run hX).q - (J.run hX).s) + (J.1.p : Int) by omega]
  exact a

/-- Keep the actual cut in Line.agree_low, so it can be compared to the birth. -/
theorem agree_to_exit {s t : Nat → G} {e e' : Int}
    (hs : Dep ℓ s e) (ht : Dep ℓ t e') (order : e ≤ e') : Agree ℓ s t e := by
  obtain ⟨j₁, hs⟩ := hs
  obtain ⟨j₂, ht⟩ := ht
  refine ⟨j₁ + j₂, fun j hj => ?_⟩
  obtain ⟨P, hP⟩ := hs j (by omega)
  obtain ⟨Q, hQ⟩ := ht j (by omega)
  obtain ⟨i₁, r1⟩ := hP.reads
  obtain ⟨i₂, r2⟩ := hQ.reads
  refine ⟨i₁ + i₂, fun i hi => ?_⟩
  obtain ⟨l1, f1⟩ := r1 i (by omega)
  obtain ⟨_, f2⟩ := r2 i (by omega)
  rw [f1, f2, sg_split ℓ.lab l1 order, ← List.append_assoc ℓ.W,
    List.append_assoc _ (sg ℓ.lab e e') Q]
  apply take_same
  rw [List.length_append]
  have := length_sg ℓ.lab l1
  unfold idx
  omega

end Paths.LapD.Short97
