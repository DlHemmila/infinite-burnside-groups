import InfiniteBurnside.Odd.Medium.Sight97
import InfiniteBurnside.Odd.Frame.AllLaps

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# (4.2): where b leaves the observer, seen from the deciding end on the side of b

`(O)` is `NoReturn.Separated`: the ways `a → b` and `o → a` never contain the same lap at the same place.

`exit_before`: let `a → b` contain `O.d` laps of a line `L`, and let `o` be far back on `L.rev`, so on the side of b. If `a → b` and `o → b` contain the same lap `U` of any kind at
the same place, then `o → b` leaves the line of `o` before the end of this lap. No bound for the gates and no run of the later lap is used here.
`exit_low`: the same on the tree of an observer, for the first visible lap of a run.
-/

namespace Paths.Scene.Measure
open NoReturn (Separated)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-- The departure of the target from the far end is not behind the one of `a`. -/
theorem exit_order {L : Line O} {a b : G} {q : Int} {k : Nat} {H : List A} (hk : O.d ≤ k) (st : Str O a b L q k H) {D r : Int} {R A₀ : List A}
    (rb : L.rev.IsRay b D R) (ra : L.rev.IsRay a r A₀) : D ≤ r := by
  have s6 := st.mono hk
  obtain ⟨T, w⟩ := s6.word
  have bl : L.Block a b q O.d := ⟨_, _, by rw [w, List.append_assoc], Line.end_of s6.phase w s6.src⟩
  obtain ⟨e, R', re⟩ := L.exists_ray b
  obtain ⟨l, h⟩ := (Line.block_iff ra re st.phase).mp bl
  apply Int.le_of_not_gt
  intro lt
  obtain ⟨P, T', e1, _⟩ := (Line.block_iff rb re st.phase).mpr ⟨by omega, h⟩
  rw [show b⁻¹ * b = 1 by group, O.pref_one] at e1
  have := congrArg List.length e1
  rw [List.length_append, List.length_append, length_wpow, L.length_V] at this
  have m := Nat.mul_pos O.d_pos L.p_pos
  simp only [List.length_nil] at this
  omega

/-- **(4.2), 1.** The target leaves the observer before the end of a lap which both ways contain. -/
theorem exit_before (sep : Separated O) {L : Line O} {a b : G} {q : Int} {k : Nat} {H : List A} (hk : O.d ≤ k) (st : Str O a b L q k H) {D : Int} {R : List A}
    (rb : L.rev.IsRay b D R) {i₀ : Nat} {U : List A} (lap : O.Lap U)
    (both : ∀ i, i₀ ≤ i → ∃ E Q X₀ Q₀, L.rev.far i b = E ++ U ++ Q ∧ O.pref (a⁻¹ * b) = X₀ ++ U ++ Q₀ ∧ a * S.ev X₀ = L.rev.back i * S.ev E ∧
      ((E ++ U).length : Int) ≤ L.rev.W.length + (D - L.rev.pos i)) : False := by
  obtain ⟨r, A₀, ra⟩ := L.rev.exists_ray a
  have le := exit_order hk st rb ra
  obtain ⟨i, hi, ⟨l1, f1⟩, ⟨l2, f2⟩⟩ := rb.at₂ ra i₀
  obtain ⟨E, Q, X₀, Q₀, e, w, ad, len⟩ := both i hi
  have size := length_sg L.rev.lab l1
  obtain ⟨M, hM, _⟩ := prefix_cut (e.symm.trans f1) (by rw [List.length_append (as := L.rev.W)]; omega)
  have fa : O.pref ((L.rev.back i)⁻¹ * a) = E ++ U ++ (M ++ (sg L.rev.lab D r ++ A₀)) := by
    have : L.rev.far i a = _ := f2
    rw [sg_split L.rev.lab l1 le, ← List.append_assoc L.rev.W, hM] at this
    show L.rev.far i a = _
    rw [this]; simp only [List.append_assoc]
  exact sep lap w fa ad

variable [model121 : ReadingModel] {R : Ranks O} {α : Type} {C : Scene R α} {X : Observer C} {a b : Point C} {w : Int → A} {v : Nat} {P D U : List A} {g : G} {β : Nat}

/-- **(4.2), 1, on the tree.** `X` decides from the side of `b`, and `U` is the first visible lap of a run. Then `b` leaves `X` before the end of this lap. -/
theorem exit_low (sep : Separated O) (late : Late R w v) {L : Line O} {q : Int} {k : Nat} {H : List A} (hk : O.d ≤ k) (way : L.rev = C.ln X.1)
    (st : Str O (C.pt a.1) (C.pt b.1) L q k H) (word : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (6 * v) ++ D)) {o : Int}
    (V : ClockSight X.2 (address X b) w v o β (C.pt a.1 * S.ev P)) (vw : View (C.ln X.1) (C.pt a.1 * S.ev P) w β (6 * v) D (C.pt b.1)) (hβ : β ≤ 2 * v)
    (cur : R.Cur U) (pw : seg w β U.length = U) (fit : β + U.length ≤ 6 * v) :
    (tree X.2).D (address X b) ≤ o + β + U.length := by
  apply Int.le_of_not_gt
  intro gt
  obtain ⟨j₀, dep⟩ := ((address X b).dep X.2).choose_spec
  obtain ⟨R', ray⟩ := dep j₀ (Nat.le_refl _)
  have ray : L.rev.IsRay (C.pt b.1) ((tree X.2).D (address X b)) R' := by rw [way]; exact ray
  obtain ⟨i₀, vl⟩ := vw.length late V hβ
  refine exit_before sep hk st ray (i₀ := i₀) (R.cur_lap _ cur) fun i hi => ?_
  obtain ⟨E, e, f, l⟩ := vl i hi
  have cut : seg w β (6 * v - β) = U ++ seg w ((β + U.length : Nat) : Int) (6 * v - (β + U.length)) := by
    rw [show 6 * v - β = U.length + (6 * v - (β + U.length)) by omega, seg_add, pw]; congr 2
  have cut0 : seg w 0 (6 * v) = seg w 0 β ++ seg w β (6 * v - β) := by
    conv => lhs; rw [show 6 * v = β + (6 * v - β) by omega]
    rw [seg_add, Int.zero_add]
  refine ⟨E, _, P ++ seg w 0 β, _, by rw [way, f, cut]; simp only [List.append_assoc]; rfl, by rw [word, cut0, cut]; simp only [List.append_assoc]; rfl, ?_, ?_⟩
  · rw [way, e, S.ev_append, mul_assoc]
  · rw [way, List.length_append]; omega

end Paths.Scene.Measure
