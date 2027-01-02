import InfiniteBurnside.Odd.Medium.Rectangle93

/-! The second direction of the translated contact. Once the two end marks
are known, (O) by itself excludes the far end. -/
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Paths.Scene.Measure.Lap15
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e : G} {U H L M N P D I K T Z : List A}

/-- If both paths from y have a common initial lap with its own incoming
path, then at least one of the two contacts is impossible. -/
theorem cap (R : Ranks O) [Ungapped O] (d : O.d = 6) (sep : NoReturn.Separated O) (cu : R.Cur U)
    (ac : O.pref (a⁻¹*c) = (L ++ wpow U 15 ++ M) ++ wpow U 10 ++ N)
    (ae : O.pref (a⁻¹*e) = L ++ wpow U 20 ++ D)
    (yc : O.pref (y⁻¹*c) = K ++ wpow U 15 ++ N)
    (miss : ¬ L ++ wpow U 16 <+: O.pref (a⁻¹*c))
    (front : K ++ wpow U 6 <+: O.pref (y⁻¹*e))
    (ay : O.pref (a⁻¹*y) = L ++ wpow U 25 ++ Z) : False := by
  have lap := R.cur_lap U cu
  have t := clip15 R d cu c (P:=L ++ wpow U 10) (D:=Z)
    (by rw [List.append_assoc L (wpow U 10), ← wpow_add, ay] : O.pref (a⁻¹*y) = _)
  have back := t.resolve_left (by rw [List.append_assoc, ← wpow_add]; exact miss)
  have py : S.winv (wpow U 6 ++ Z) <+: O.pref (y⁻¹*c) := by
    rw [reflect O c y]; exact Tile.inv_pre.mpr back
  have pc : K ++ wpow U 6 <+: O.pref (y⁻¹*c) := by
    rw [yc, show (15:Nat) = 6+9 from rfl, wpow_add]; simp only [← List.append_assoc]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix pc py with h | h
  · have pa : K ++ wpow U 6 <+: O.pref (y⁻¹*a) := by
      refine h.trans ?_
      rw [reflect O a y, Tile.inv_pre, ay, show (25:Nat) = 19+6 from rfl, wpow_add]
      simp only [List.append_assoc]
      exact (List.suffix_append _ _).trans (List.suffix_append _ _)
    obtain ⟨W, hw⟩ := pa
    rw [wpow_succ' U 5, ← List.append_assoc K] at hw
    rw [show (15:Nat) = 5+10 from rfl, wpow_add U 5, ← List.append_assoc K] at yc
    rw [List.append_assoc _ (wpow U 10)] at ac yc
    have ad := cut_address ac yc
    rw [wpow_succ U 9, List.append_assoc U, ← List.append_assoc _ U] at ac
    exact sep lap ac hw.symm ad
  · have endy := h.trans front
    rw [reflect O e y, Tile.inv_pre] at endy
    obtain ⟨F, hf⟩ := endy
    rw [← List.append_assoc] at hf
    rw [show (25:Nat) = 19+6 from rfl, wpow_add, ← List.append_assoc L] at ay
    rw [List.append_assoc _ (wpow U 6)] at hf ay
    have ad := cut_address ay hf.symm
    rw [wpow_succ U 5, List.append_assoc U, ← List.append_assoc _ U] at hf
    rw [wpow_succ' U 19, ← List.append_assoc L] at ae
    exact sep lap hf.symm ae ad.symm

end Paths.Scene.Measure.Lap15
