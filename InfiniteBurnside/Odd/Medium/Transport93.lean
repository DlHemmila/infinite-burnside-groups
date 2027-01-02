import InfiniteBurnside.Odd.Medium.Cap93

/-!
The test after a translation. The two occurrences of M give an exact
change of coordinates for the *endpoints* y and t. No equivariance
of the endpoints a or b under that change of coordinates is assumed.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace Paths.Scene.Measure.Lap15
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e t : G} {U L M N P D I K Q : List A}

/-- Exchange at the first six of a longer run. -/
theorem transplant (d : O.d = 6) (lap : O.Lap U) {m : Nat} (ge : 6 ≤ m)
    (left : L ++ wpow U 6 <+: O.pref (a⁻¹*b))
    (right : O.pref (y⁻¹*c) = K ++ wpow U m ++ N)
    (idn : a * S.ev L * (S.ev K)⁻¹ * y⁻¹ * c = a * (a⁻¹*t)) :
    O.pref (a⁻¹*t) = L ++ wpow U m ++ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ge
  obtain ⟨E,w⟩ := left
  have g := O.pref_pref (a⁻¹*b)
  have h := O.pref_pref (y⁻¹*c)
  rw [←w] at g
  rw [right,wpow_add, ←List.append_assoc K, List.append_assoc (K ++ _)] at h
  have pref := Old.Pref.splice (O:=O) (P:=L) (Q:=K) (T:=E) (T':=wpow U r ++ N) (U:=U)
    lap (by rwa [d]) (by rwa [d]) (k:=6) (by omega)
  rw [wpow_add, ←List.append_assoc L, List.append_assoc (L ++ _)]
  apply pref.eq_pref
  have ev := O.ev_pref (y⁻¹*c)
  rw [right, wpow_add, ←List.append_assoc K, List.append_assoc (K ++ _)] at ev
  simp only [List.append_assoc, S.ev_append] at ev ⊢

  have e : a * S.ev L * (S.ev K)⁻¹ * (y⁻¹ * c) = a * (a⁻¹ * t) := by rw [←mul_assoc]; exact idn
  rw [←ev, ←mul_assoc _ (S.ev K), show a * S.ev L * (S.ev K)⁻¹ * S.ev K = a * S.ev L by group] at e
  apply mul_left_cancel (a:=a); rw [←mul_assoc]; exact e

private theorem head15 (eq : O.pref (a⁻¹*b) = L ++ wpow U 15 ++ N) :
    L ++ wpow U 6 <+: O.pref (a⁻¹*b) := by
  rw [eq,show (15:Nat) = 6+9 by decide,wpow_add]
  exact ⟨wpow U 9 ++ N, by simp only [List.append_assoc]⟩

/-- A point t entering Q from b through 20 laps cannot stop at 10 on C,
and cannot reach 25 on C either. -/
theorem translated_test (R : Ranks O) [Ungapped O] (d : O.d = 6)
    (cov : NoReturn.Covered O) (cu : R.Cur U)
    (ab : O.pref (a⁻¹*b) = (L ++ wpow U 15 ++ M) ++ wpow U 15 ++ M ++ wpow U 15 ++ I)
    (ac : O.pref (a⁻¹*c) = (L ++ wpow U 15 ++ M) ++ wpow U 10 ++ N)
    (ae : O.pref (a⁻¹*e) = L ++ wpow U 20 ++ D)
    (miss : ¬ L ++ wpow U 16 <+: O.pref (a⁻¹*c))
    (tail : ¬ wpow U 6 ++ N <:+ O.pref (e⁻¹*c))
    (tb : O.pref (t⁻¹*b) = K ++ wpow U 20 ++ I) :
    (L ++ wpow U 15 ++ M) ++ wpow U 11 <+: O.pref (a⁻¹*t) ∧
    ¬ (L ++ wpow U 15 ++ M) ++ wpow U 25 <+: O.pref (a⁻¹*t) := by
  let B := L ++ wpow U 15 ++ M
  let W := K ++ wpow U 5
  let y := a * S.ev B * (S.ev W)⁻¹
  have lap := R.cur_lap U cu
  have frontT : W ++ wpow U 6 <+: O.pref (t⁻¹*b) := by
    apply head15 (N:=I)
    rw [tb,show (20:Nat)=5+15 by decide,wpow_add,←List.append_assoc K]
  have preP : L ++ wpow U 6 <+: O.pref (a⁻¹*b) := by
    rw [ab,show (15:Nat)=6+9 by decide,wpow_add]
    simp only [←List.append_assoc]
    simp
  have preC : B ++ wpow U 6 <+: O.pref (a⁻¹*b) := by
    apply head15 (N:=M ++ wpow U 15 ++ I)
    unfold B; rw [ab]; simp only [List.append_assoc]
  have addr : t * S.ev W = a * S.ev (B ++ wpow U 15 ++ M) := by
    apply (cut_address (Q:=wpow U 15 ++ I) (c:=b))
    · rw [tb]; unfold W
      rw [show (20:Nat)=5+15 by decide,wpow_add];simp only [List.append_assoc]
    · rw [ab]; unfold B; simp only [List.append_assoc]
  have dy : a * S.ev B * (S.ev L)⁻¹ * a⁻¹ * y = t := by
    have et : t = a * S.ev (B ++ wpow U 15 ++ M) * (S.ev W)⁻¹ := by
      rw [←addr]; group
    rw [et]; unfold y B; simp only [S.ev_append]; group
  have yc : O.pref (y⁻¹*c) = K ++ wpow U 15 ++ N := by
    rw [show (15:Nat)=5+10 by decide,wpow_add,←List.append_assoc K]
    exact transplant d lap (by decide) (a:=y) (b:=y*(t⁻¹*b)) (by
      rw [show y⁻¹ * (y * (t⁻¹*b)) = t⁻¹*b by group]; exact frontT) ac (by unfold y W B; group)
  have front := (clip15 R d cu e yc).resolve_right tail
  constructor
  · apply Classical.byContradiction; intro no
    have missY : ¬ L ++ wpow U 11 <+: O.pref (a⁻¹*y) := by
      rintro ⟨D',w⟩
      exact no ⟨D', (transplant d lap (show 6 ≤ 11 by decide) preC w.symm (by rw [dy];group)).symm⟩
    have cut := clip15 R d cu y (P:=L ++ wpow U 5) (D:=D)
      (by rw [List.append_assoc L (wpow U 5),←wpow_add,ae] : O.pref (a⁻¹*e) = _)
    have back := cut.resolve_left (by rw [List.append_assoc,←wpow_add];exact missY)
    exact rectangle R d cov lap ac ae yc miss front back
  · rintro ⟨T,w⟩
    have ay : O.pref (a⁻¹*y) = L ++ wpow U 25 ++ T := by
      refine transplant d lap (by decide) preP w.symm ?_
      change a * S.ev L * (S.ev B)⁻¹ * a⁻¹ * t = _
      rw [←dy];group
    exact cap R d cov.separated cu ac ae yc miss front ay

end Paths.Scene.Measure.Lap15
