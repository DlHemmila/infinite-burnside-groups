import InfiniteBurnside.Odd.Medium.Sight97
import InfiniteBurnside.Odd.Gates.VeilD

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # The gates 15, 20, 25 for six laps, with a wait of 9 laps -/

namespace Gates
open Clock
variable {N Z : Type} {T : Tree N Z}

def law97 : Three := ⟨9, 15, 20, 25, 5⟩

theorem good97 (d : T.d = 6) : Good3 T law97 := by
  constructor <;> simp only [law97, d] <;> omega

/-- Eleven laps are enough at a line whose period is not exceeded since the line `K`. -/
theorem reach11 (d : T.d = 6) (W : Lag T law97.law) (sh : Sharp T 5) {z u : Z} {J K : N} {φ : Int → Int} (a : T.agree z u (T.cut J 11))
    (on : T.agree z (T.e J) (L T law97.law J)) (ne : value T law97.law φ z ≠ value T law97.law φ u) (onK : T.agree z (T.e K) (L T law97.law K))
    (lt : L T law97.law K < T.cut J 11)
    (big : ∀ R, T.agree z (T.e R) (L T law97.law R) → L T law97.law K ≤ L T law97.law R → L T law97.law R ≤ T.cut J 11 → T.p R ≤ T.p J) :
    ∃ k f, Chain T law97.law z k f ∧ (f k).line = J := by
  haveI := good97 d
  have e : law97.e + T.d = 11 := by rw [d]; rfl
  exact reach_few (A := law97) W sh (by rw [e]; exact a) on ne onK (by rw [e]; exact lt) (by rw [e]; exact big)

end Gates

namespace Paths.Scene.Measure
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

theorem gates97 (d : O.d = 6) : LapD.gatesAt O.e 15 = Gates.law97 := by
  have hde : O.d = O.e + 1 := rfl
  have e : O.e = 5 := by omega
  rw [e]; rfl

theorem d97 (d : O.d = 6) (hX : C.line X) : (tree hX).d = 6 := by show (O.d : Int) = 6; omega

theorem lag97 [Ungapped O] (d : O.d = 6) (hX : C.line X) : Gates.Lag (tree hX) Gates.law97.law := by
  rw [← gates97 d]; exact LapD.lag_at 15 hX

theorem sharp97 [Ungapped O] (d : O.d = 6) (hX : C.line X) : Gates.Sharp (tree hX) 5 := by
  have h := LapD.sharp_at 15 hX
  rw [gates97 d] at h; exact h

/-- The reading of `X`, in laps, with these gates. -/
noncomputable def policy97 [Ungapped O] (C : Scene R α) (d : O.d = 6) : Policy C := LapD.policy C 15 (by omega) (by omega)

theorem policy97_val [Ungapped O] (d : O.d = 6) (hX : C.line X) (z : C.Dest X) :
    (policy97 C d).val hX z = Gates.value (tree hX) Gates.law97.law ((C.ln X).kap 200) z := by
  show Gates.value (tree hX) (LapD.gatesAt O.e 15).law _ z = _
  rw [gates97 d]

end Paths.Scene.Measure
