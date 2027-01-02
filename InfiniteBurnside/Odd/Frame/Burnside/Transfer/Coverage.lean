import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Branch

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Two small lemmas: a stretch read backwards, and the periodic word of a later lap -/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}

/-- A stretch read backwards. -/
theorem Str.rev {a u : G} {n : Line O} {q : Int} {k : Nat} {P T : List A} (hq : n.Phase q)
    (h : O.pref (a⁻¹ * u) = P ++ (wpow n.V k ++ T)) (hv : n.vtx q = a * S.ev P) :
    Str O u a n.rev (-(q + k * n.p)) k (S.winv T) := by
  have e : O.pref (u⁻¹ * a) = S.winv T ++ (wpow n.rev.V k ++ S.winv P) := by
    have h1 : u⁻¹ * a = (a⁻¹ * u)⁻¹ := by group
    rw [h1, O.pref_inv, h, S.winv_append, S.winv_append, S.winv_wpow, n.rev_V, List.append_assoc]
  refine ⟨n.rev_phase (hq.add k), ⟨_, e⟩, ?_⟩
  rw [n.rev_vtx, Int.neg_neg, S.ev_winv, ← Line.end_of hq h hv]
  group

namespace Scene

variable {r₀ : Raw R} {markSize : 6 ≤ O.d} {n : Int} [Paths.Scene.Ungapped O]

/-- The periodic word of a later lap whose mark occurs. -/
theorem late_of {V : List A} (hV : O.Lap V) (hlate : ¬ R.Cur V)
    (hocc : ∃ P T, O.Pref (P ++ wpow V O.d ++ T)) :
    ∃ w : Int → A, Late R w V.length ∧ seg w 0 V.length = V := by
  obtain ⟨w, hper, hVw⟩ := exists_seq (O.lap_ne V hV)
  have hpos : 0 < V.length := by
    cases V with
    | nil => exact absurd rfl (O.lap_ne _ hV)
    | cons _ _ => exact Nat.succ_pos _
  exact ⟨w, ⟨hpos, hper, by rw [hVw]; exact hV, by rw [hVw]; exact hlate,
    by rw [hVw]; exact hocc⟩, hVw⟩

end Scene

end Paths
