import Burnside381.Odd.Gates.ModelD
import Burnside381.Odd.Gates.HiddenD
import Burnside381.Odd.Gates.MarksD

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-! # A visible line has a translate -/

namespace Gates
open Clock
variable {N Z : Type} {T : Tree N Z}

end Gates

namespace Paths.LapD
open Scene Clock
open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {w : Int → A} {v : Nat}
  {hX : C.line X} {z : C.Dest X} {o β : Int} {g : G}

/-- A visible line has a translate. -/
theorem good_moves (V : ClockSight hX z w v o β g) {K : Nat} (hK : O.d ≤ K) {Γ : Gates.Law} (hlo : Γ.lo = K) (full : C.Full)
    (mv : ∀ t, ∃ f, Moves C t f) (n : C.Dir X) (c : Gates.Good (tree hX) Γ z (o + β) (o + 5 * v) v n) :
    ∃ u, Line.Trans (lapStep S w v g) n.1 (move (lapStep S w v g) n).1 u := by
  obtain ⟨F, mF⟩ := mv (lapStep S w v g)
  obtain ⟨h1, h2, h3⟩ := c
  have q : Gates.L (tree hX) Γ n = (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by
    show (n.run hX).at (n.run hX).q + Γ.lo * n.1.p = _
    rw [hlo]; unfold Line.Run.at; omega
  rw [q] at h2 h3
  change o + β < (n.run hX).σ at h1
  have b0 := V.lo
  have hq := (n.run hX).q_ge
  have kp : (0 : Int) ≤ (K : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  have p1 : (n.run hX).at (n.run hX).q ≤ (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by unfold Line.Run.at; omega
  have p2 : (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by unfold Line.Run.at; omega
  obtain ⟨n', hV, e1, e2, e3, e4⟩ := moved V hK full n 1 h1 (by omega) h2 (by omega) (by omega)
  rw [Int.one_mul] at e1 e2 e3 e4
  have vt : n'.1.vtx (n'.run hX).q = lapStep S w v g * n.1.vtx (n.run hX).q := by
    rw [e3, (V.read n hq (h2.mono p1) (by omega) (by omega)).1, ← lapStep_vtx V.late.per g (by omega)]
    congr 3
    omega
  obtain ⟨u, T⟩ := trans_of_vtx mF hV (n.run hX).q_phase (n'.run hX).q_phase vt
  exact ⟨u, by rw [move_eq T]; exact T⟩

end Paths.LapD
