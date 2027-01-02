import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Quotient
import InfiniteBurnside.Odd.Frame.Pair157

/-! # A stretch of laps on another path with the same beginning, and read backwards -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {w : Int → A}

/-- A stretch inside a common beginning is a stretch on both paths. -/
theorem Str.move {a u u' : G} {n : Line O} {q : Int} {k y : Nat} {B D : List A}
    (h : Str O a u n q k B) (h1 : Rch O a D w u y) (h2 : Rch O a D w u' y)
    (hl : B.length + k * n.p ≤ D.length + y) : Str O a u' n q k B := by
  obtain ⟨T, f⟩ := h.word
  obtain ⟨T1, f1⟩ := h1
  obtain ⟨T2, f2⟩ := h2
  obtain ⟨M, hM, _⟩ := prefix_cut (show (B ++ wpow n.V k) ++ T = (D ++ seg w 0 y) ++ T1 by
    rw [List.append_assoc, List.append_assoc, ← f, f1]) (by
      rw [List.length_append, List.length_append, length_wpow, length_seg, n.length_V]
      exact hl)
  refine ⟨h.phase, ⟨M ++ T2, ?_⟩, h.src⟩
  rw [f2, ← List.append_assoc, hM]
  simp only [List.append_assoc]

/-- The same path read from its other end. -/
theorem Str.back {a u : G} {n : Line O} {q : Int} {k : Nat} {B : List A}
    (h : Str O a u n q k B) : ∃ (q' : Int) (B' : List A), Str O u a n.rev q' k B' ∧
      (O.pref (a⁻¹ * u)).length = B.length + k * n.p + B'.length := by
  obtain ⟨T, f⟩ := h.word
  refine ⟨_, _, Str.rev h.phase f h.src, ?_⟩
  rw [f, S.length_winv]
  simp only [List.length_append, length_wpow, n.length_V]
  omega

end Paths
