import InfiniteBurnside.Odd.Medium.Work97

/-! Six-lap arguments for the medium runs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Paths.Scene.Measure
open NoReturn (Separated)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A}
  {O : Old S} {R : Ranks O} {w : Int → A} {v : Nat} {P D U : List A} {g : G}

/-- Arbitrarily distant representatives of the deciding end suffice. -/
def Visits (m : Line O) (a : G) (P : List A) (w : Int → A) (n : Nat) : Prop :=
  ∀ i : Nat, ∃ j, i ≤ j ∧ Rch O a P w (m.back j) n

theorem Visits.of_eventual {m : Line O} {n : Nat}
    (ev : ∃ i : Nat, ∀ j, i ≤ j → Rch O g P w (m.back j) n) : Visits m g P w n := by
  obtain ⟨i, h⟩ := ev
  exact fun l => ⟨l + i, by omega, h _ (by omega)⟩

/-- The end and the point have the same exit when the common suffix reaches
strictly beyond the exit. Six laps suffice to force that suffix. -/
theorem stand6 (fr : Framed O) (d : O.d = 6) {s₁ : Nat} (mark : Six6 O w v U s₁)
    {M : Line O} {xs : Nat → G} {e e' : Int} {A₁ : List A}
    (ra : M.IsRay g e A₁) (dx : Dep M xs e')
    (toM : Visits M g P w (s₁ + 6 * U.length))
    (noX : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ¬ Rch O g P w (xs j) (s₁ + U.length))
    (long : P.length + s₁ + 5 * U.length < A₁.length) : e = e' := by
  obtain ⟨j₀, noX⟩ := noX
  obtain ⟨j₁, dx⟩ := dx
  obtain ⟨Rj, rx⟩ := dx (j₀ + j₁) (by omega)
  have noX := noX (j₀ + j₁) (by omega)
  obtain ⟨i, ai⟩ := ra.reads
  obtain ⟨j, xj⟩ := rx.reads
  obtain ⟨l, hl, T', word⟩ := toM (i+j)
  obtain ⟨le1, f1⟩ := ai l (by omega)
  obtain ⟨le2, f2⟩ := xj l (by omega)
  have wd : O.pref (g⁻¹ * M.back l) = (P ++ seg w 0 s₁) ++ wpow U 6 ++ T' := by
    rw [word, seg_add, Int.zero_add, mark.pow]
    simp only [List.append_assoc]
  have cut : O.pref ((g⁻¹ * xs (j₀+j₁)) * ((xs (j₀+j₁))⁻¹ * M.back l)) =
      (P ++ seg w 0 s₁) ++ wpow U O.d ++ T' := by
    rw [d, ← wd]; congr 1; group
  obtain ⟨E, hE⟩ : ∃ E, E ++ (U ++ T') = O.pref ((xs (j₀+j₁))⁻¹ * M.back l) := by
    rcases fr U mark.lap _ _ _ _ cut with ⟨c, V, B, _, hit⟩ | ⟨V, c, B, _, hit⟩
    · exfalso
      apply noX
      refine ⟨c :: B, ?_⟩
      rw [hit, seg_add, Int.zero_add, mark.first]; simp only [List.append_assoc]
    · refine ⟨B ++ [c], ?_⟩
      rw [hit]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have ga : M.far l g = S.winv (U ++ T') ++ S.winv ((P ++ seg w 0 s₁) ++ wpow U 5) := by
    unfold Line.far
    rw [reflect O g (M.back l), wd, ← S.winv_append, wpow_succ']
    simp only [List.append_assoc]
  have gx : M.far l (xs (j₀ + j₁)) = S.winv (U ++ T') ++ S.winv E := by
    unfold Line.far
    rw [reflect O (xs (j₀ + j₁)) (M.back l), ← hE, S.winv_append]
  have h1 := f1.symm.trans ga
  have h2 := f2.symm.trans gx
  rw [List.append_assoc] at h1 h2
  have ls := length_sg M.lab le1
  have size := congrArg List.length h1
  simp only [List.length_append, S.length_winv, length_wpow, length_seg] at size
  obtain ⟨K, hK, hr⟩ := prefix_cut h1 (by simp only [S.length_winv, List.length_append]; omega)
  have h2' : sg M.lab (M.pos l) e' ++ Rj = K ++ S.winv E := by
    rw [hK, List.append_assoc] at h2
    exact List.append_cancel_left h2
  have lK := congrArg List.length hK
  simp only [List.length_append, S.length_winv] at lK
  exact same_departure le1 le2 ra.stop rx.stop hr h2' (by omega)

end Paths.Scene.Measure
