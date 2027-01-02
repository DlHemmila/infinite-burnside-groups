import InfiniteBurnside.Odd.Frame.TravelN
import InfiniteBurnside.Odd.Frame.AdvanceN
import InfiniteBurnside.Odd.Frame.CyclicLiftN

/-! # Laps that occur at the next stage, too

If a power of a later lap moves no line by half a turn or more, a mark of this lap occurs in
a preferred word of the next group (`passes`). This is used for (8.9) of docs/odd.md. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
namespace Paths.Scene.Measure.SpinN
open Policy.SafeN RealN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {U W Z : List A} {R : Ranks O}

variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) (hn : Room O.d n) [Paths.Scene.Ungapped O] [Paths.Scene.Measure.Narrow O]
local notation "P" => coord r₀ markSize n hn

theorem later_stable (lap : O.Lap U) (late : ¬ R.Cur U)
    (w : O.Pref (W ++ wpow U O.d ++ Z)) :
    ∃ p, StableToward r₀ markSize n hn (S.ev U) p := by
  have atX : ∀ X : Obj R, ∃ v : Int, IsLine X → ∀ b : G, ∃ k : Nat, ∀ i, k ≤ i →
      (P).p X (.point (gpow (S.ev U) i * b)) = v := by
    intro X
    by_cases lx : IsLine X
    · obtain ⟨g, h⟩ := observer_guard ((allScene r₀).cur X lx) lap late w
      obtain ⟨j, r⟩ := h 1
      refine ⟨(P).p X (.point (gpow (S.ev U) j * 1)), fun _ b => ?_⟩
      obtain ⟨k, hk⟩ := h b
      refine ⟨k, fun i hi => ?_⟩
      exact Policy.five markSize (allScene_full r₀) (fun t => ⟨_,act_moves r₀ t⟩) lx lap late ⟨W, Z, w⟩
        (.inl rfl) (Y := .point (gpow (S.ev U) i * b)) (Z := .point (gpow (S.ev U) j * 1))
        (by intro e; rw [← e] at lx; exact lx) (by intro e; rw [← e] at lx; exact lx)
        (u := fun _ => gpow (S.ev U) i * b) (u' := fun _ => gpow (S.ev U) j * 1)
        (.inl ⟨fun e => e, rfl⟩) (.inl ⟨fun e => e, rfl⟩)
        g ⟨0, fun _ _ => hk i hi⟩ ⟨0, fun _ _ => r j (Nat.le_refl _)⟩
    · exact ⟨0, fun h => False.elim (lx h)⟩
  exact ⟨fun X => (atX X).choose, fun X => (atX X).choose_spec⟩

theorem stable_pow {t : G} {m : Nat} {p : Obj R → Int} (hm : 0 < m)
    (fp : StableToward r₀ markSize n hn t p) : StableToward r₀ markSize n hn (gpow t m) p := by
  intro X l b
  obtain ⟨k, hk⟩ := fp X l b
  refine ⟨k, fun i hi => ?_⟩
  rw [gp_mul]
  exact hk _ (Nat.le_trans hi (Nat.le_mul_of_pos_right _ hm))

theorem small_change {f t a : G} (eq : f * a = a * t) (s : SmallAt r₀ markSize n hn f) :
    SmallAt r₀ markSize n hn t := by
  intro X lx ne
  have u : a * t⁻¹ = f⁻¹ * a := by apply mul_left_cancel (a := f); rw [← mul_assoc, eq]; group
  have L : act a (act t⁻¹ X) = act f⁻¹ (act a X) := by rw [act_mul, u, act_mul]
  have J : act a (act t X) = act f (act a X) := by rw [act_mul, ← eq, act_mul]
  have e : act a X ≠ act f⁻¹ (act a X) := by
    rw [← L]
    intro bad
    have := congrArg (act a⁻¹) bad
    rw [act_mul, act_mul, inv_mul, act_one, act_one] at this
    exact ne this
  have r : X ≠ act t X := by
    intro bad
    have := congrArg (act t⁻¹) bad
    rw [act_mul, inv_mul, act_one] at this
    exact ne this.symm
  have d := dist r₀ markSize n hn a lx (Ne.symm ne) (Ne.symm r)
  rw [L, J] at d
  rw [← d]
  exact s _ ((act_line_iff _ _).mpr lx) e

/-- The only place that needs the long tight path. One mark suffices. -/
theorem passes (old : Framed O) (odd : n % 2 = 1) (step : FrameStep r₀ markSize n hn odd)
    (lap : O.Lap U) (late : ¬ R.Cur U)
    (w : O.Pref (W ++ wpow U O.d ++ Z)) {m : Nat} (hm : 0 < m)
    (s : SmallAt r₀ markSize n hn (gpow (S.ev U) m)) :
    ∃ P' T, (advance step).Pref (P' ++ wpow U O.d ++ T) := by
  obtain ⟨p, fp⟩ := later_stable r₀ markSize n hn lap late w
  have wi := w.inv
  rw [S.winv_append, S.winv_append, S.winv_wpow, ← List.append_assoc] at wi
  have nc : ¬ R.Cur (S.winv U) := by
    intro h
    have := R.cur_inv _ h
    rw [S.winv_winv] at this
    exact late this
  obtain ⟨q, bq⟩ := later_stable r₀ markSize n hn (O.lap_inv _ lap) nc wi
  rw [S.ev_winv] at bq
  have b := stable_pow r₀ markSize n hn hm bq
  rw [gp_inv] at b
  obtain ⟨x, y, k, hk⟩ := long_tight r₀ markSize n hn old odd s (stable_pow r₀ markSize n hn hm fp) b
  obtain ⟨c, P', T, t⟩ := Old.middle lap w x y
  let j := k + c + O.d
  obtain ⟨i, hi⟩ : ∃ i : Nat, j * m = c + O.d + i := by
    have r := Nat.le_mul_of_pos_right j hm
    exact ⟨j * m - (c + O.d), by dsimp [j] at *; omega⟩
  have tight := close_move x⁻¹ (hk j (by dsimp [j]; omega))
  rw [inv_mul, gp_mul, hi, Nat.add_assoc] at tight
  have a := path_of_close odd tight
  rw [t _ (by omega), wpow_add, List.append_assoc] at a
  refine ⟨P', wpow U i ++ T, ?_⟩
  have h := (advance step).pref_pref (toNew R n (x⁻¹ * (gpow (S.ev U) (c + (O.d + i)) * y)))
  change (advance step).Pref (chosenPath r₀ markSize n hn odd _) at h
  rw [a] at h
  simpa only [List.append_assoc] using h

end Paths.Scene.Measure.SpinN
