import InfiniteBurnside.Odd.Medium.Help97
import InfiniteBurnside.Odd.Short.SixWindowD
import InfiniteBurnside.Odd.Frame.Covered

/-! Two marks of equal period.
The attachment in the middle is a word. No intersection of rays is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paths.Scene.Measure.Lap15
open SixWindow
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b c y e : G} {U H L M N P D I K T : List A}

/-- A complete U starting inside a string of copies of U has the same phase.
In the prefix version the first path may change its mind after that one copy. -/
theorem extend_mark (R : Ranks O) (lap : O.Lap U) (m : Nat)
    (eq : K ++ U ++ T = I ++ wpow U (m+1) ++ D) (le : I.length ≤ K.length) :
    I ++ wpow U (m+1) <+: K ++ U ++ wpow U m := by
  induction m generalizing I with
  | zero =>
    have a : I ++ wpow U 1 <+: K ++ U ++ T := ⟨D, eq.symm⟩
    apply List.IsPrefix.trans (before_take97 a (List.prefix_append (K ++ U) T) ?_) (List.prefix_append _ _)
    simp only [List.length_append, length_wpow]; omega
  | succ m ih =>
    rw [wpow_succ U (m+1), ← List.append_assoc I] at eq ⊢
    by_cases far : (I ++ U).length ≤ K.length
    · have h := ih eq far
      rw [wpow_succ' U m, ← List.append_assoc (K ++ U)]
      rw [wpow_succ' U m] at h; exact h.trans (List.prefix_append _ _)
    have ip : I <+: K := by
      apply before_take97 (V := K ++ U ++ T) _ ((List.prefix_append _ _).trans (List.prefix_append _ _)) le
      rw [eq]; simp only [List.append_assoc]; exact List.prefix_append _ _
    obtain ⟨W, rfl⟩ := ip
    by_cases hw : W = []
    · subst W
      simp only [List.append_nil]; exact List.prefix_refl _
    simp only [List.length_append] at far
    simp only [List.append_assoc] at eq
    have eq' := List.append_cancel_left eq
    have wp : W <+: U :=
      before_take97 (V := W ++ (U ++ T)) (List.prefix_append _ _) ⟨_, eq'.symm⟩ (by omega)
    obtain ⟨B, hb⟩ := wp
    have be : U ++ T = B ++ (wpow U (m+1) ++ D) := by
      apply List.append_cancel_left (as := W)
      rw [eq', ← List.append_assoc W, hb]
    have bp : B <+: U :=
      before_take97 (V := U ++ T) ⟨_, be.symm⟩ (List.prefix_append _ _) (by rw [← hb, List.length_append]; omega)
    obtain ⟨Z, hz⟩ := bp
    exfalso
    exact R.unbordered U lap B Z W (by intro h; rw [h,List.append_nil] at hb; simp [hb] at far)
      (by intro h; have r := congrArg List.length (hb.trans hz.symm)
          rw [h,List.append_nil,List.length_append] at r
          exact hw (List.length_eq_zero_iff.mp (by omega))) hz.symm hb.symm

theorem cut_address {Q : List A} (h : O.pref (a⁻¹*c) = L ++ Q)
    (g : O.pref (y⁻¹*c) = K ++ Q) : a * S.ev L = y * S.ev K := by
  have u := O.ev_pref (a⁻¹*c)
  have v := O.ev_pref (y⁻¹*c)
  rw [h, S.ev_append] at u
  rw [g, S.ev_append] at v
  apply mul_right_cancel (b := S.ev Q)
  rw [mul_assoc, mul_assoc, u, v]; group

theorem exchange6 (d : O.d = 6) (lap : O.Lap U)
    (w : O.pref (a⁻¹*e) = L ++ wpow U 6 ++ D)
    (g : O.pref (y⁻¹*e) = K ++ wpow U 6 ++ D)
    (h : O.pref (y⁻¹*c) = K ++ wpow U 6 ++ N) :
    O.pref (a⁻¹*c) = L ++ wpow U 6 ++ N := by
  have v := O.pref_pref (a⁻¹*e)
  have v' := O.pref_pref (y⁻¹*c)
  rw [w] at v
  rw [h] at v'
  have pref := Old.Pref.splice (O:=O) (P:=L) (Q:=K) (T:=D) (T':=N) (U:=U) lap (by rwa [d]) (by rwa [d]) (k:=6) (by omega)
  have addr := cut_address w g
  have e' := O.ev_pref (y⁻¹*c)
  rw [h, S.ev_append] at e'
  apply pref.eq_pref
  apply mul_left_cancel (a:=a)
  rw [S.ev_append, ← mul_assoc, addr, mul_assoc, e']; group

theorem clip15 [u : Ungapped O] (R : Ranks O) (d : O.d = 6) (cu : R.Cur U)
    (b : G) (h : O.pref (a⁻¹*c) = P ++ wpow U 15 ++ D) :
    P ++ wpow U 6 <+: O.pref (a⁻¹*b) ∨ wpow U 6 ++ D <:+ O.pref (b⁻¹*c) := by
  have de : O.d = O.e + 1 := rfl
  have m : O.e + 4 + O.d = 15 := by omega
  have v := O.pref_pref (a⁻¹*c)
  rw [h] at v
  have f := Framed.clip u.framed u.lost U cu P D _ _ (by rwa [m] : O.Pref _) (O.pref_pref (a⁻¹*b)) (O.pref_pref (b⁻¹*c))
    (by rw [m, ← h, O.ev_pref, O.ev_pref, O.ev_pref]; group)
  rwa [d] at f

/-- The two marks force the single-lap crossing. No order assumption on their cuts. -/
theorem rectangle (R : Ranks O) (d : O.d = 6) (cov : NoReturn.Covered O) (lap : O.Lap U)
    (ac : O.pref (a⁻¹*c) = (L ++ wpow U 15 ++ M) ++ wpow U 10 ++ N)
    (ae : O.pref (a⁻¹*e) = L ++ wpow U 20 ++ D)
    (yc : O.pref (y⁻¹*c) = K ++ wpow U 15 ++ N)
    (miss : ¬ L ++ wpow U 16 <+: O.pref (a⁻¹*c))
    (front : K ++ wpow U 6 <+: O.pref (y⁻¹*e))
    (back : wpow U 6 ++ D <:+ O.pref (y⁻¹*e)) : False := by
  obtain ⟨B, f⟩ := front
  obtain ⟨I, g⟩ := back
  have r : O.pref (y⁻¹*e) = (K ++ wpow U 5) ++ U ++ B := by
    rw [← f, show (6 : Nat) = 5+1 from rfl, wpow_succ' U 5];simp only [List.append_assoc]
  have s : O.pref (y⁻¹*e) = I ++ wpow U 6 ++ D := by rw [← g,List.append_assoc]
  have c1 : O.pref (a⁻¹*c) = ((L ++ wpow U 15 ++ M) ++ U) ++ (wpow U 9 ++ N) := by
    rw [ac, wpow_succ U 9];simp only [List.append_assoc]
  have c2 : O.pref (y⁻¹*c) = ((K ++ wpow U 5) ++ U) ++ (wpow U 9 ++ N) := by
    rw [yc, show (15:Nat) = 5+10 from rfl, wpow_add, wpow_succ U 9]; simp only [List.append_assoc]
  have ad := cut_address (by rw [List.append_assoc _ U] at c1; exact c1 :
      O.pref (a⁻¹*c) = (L ++ wpow U 15 ++ M) ++ (U ++ (wpow U 9 ++ N)))
      (by rw [List.append_assoc _ U] at c2; exact c2 :
      O.pref (y⁻¹*c) = (K ++ wpow U 5) ++ (U ++ (wpow U 9 ++ N)))
  by_cases le : I.length ≤ (K ++ wpow U 5).length
  · have big := extend_mark R lap 5 (r.symm.trans s) le
    have hc : I ++ wpow U 6 <+: O.pref (y⁻¹*c) := by
      rw [c2]; apply big.trans
      rw [show (9:Nat) = 5+4 from rfl, wpow_add U 5]
      simp only [← List.append_assoc]
      exact (List.prefix_append _ _).trans (List.prefix_append _ _)
    obtain ⟨F,hc⟩ := hc
    rw [show (20:Nat) = 14+6 from rfl, wpow_add U 14, ← List.append_assoc L] at ae
    have eq := exchange6 d lap ae s hc.symm
    apply miss
    rw [eq, List.append_assoc L, ← wpow_add]
    exact ⟨wpow U 4 ++ F, by rw [← List.append_assoc, List.append_assoc L, ← wpow_add]⟩
  · have suf : wpow U 5 ++ D <:+ B := by
      refine after_take97 (V:=O.pref (y⁻¹*e)) ?_ ⟨_,r.symm⟩ ?_
      · rw [s, wpow_succ U 5];simp only [List.append_assoc]; exact (List.suffix_append _ _).trans (List.suffix_append _ _)
      · have eq := congrArg List.length (r.symm.trans s)
        simp only [List.length_append,length_wpow] at le eq ⊢; omega
    obtain ⟨F,hF⟩ := suf
    have wa : O.pref (a⁻¹*e) = (L ++ wpow U 15) ++ (wpow U 5 ++ D) := by
      rw [ae, show (20:Nat) = 15+5 from rfl, wpow_add U 15];simp only [List.append_assoc]
    have w := cov (Y:=M ++ U ++ B) (Z:=(L ++ wpow U 15 ++ M) ++ U ++ F)
      lap c1 r ad wa (by simp only [List.append_assoc]) (by rw [← hF]; simp only [List.append_assoc])
    have pr : (L ++ wpow U 15 ++ M) ++ U <+: (L ++ wpow U 15) ++ (wpow U 5 ++ D) := ⟨B,w⟩
    have pre : L ++ wpow U 16 <+: (L ++ wpow U 15 ++ M) ++ U := by
      refine before_take97 ?_ pr ?_
      · rw [← wa,ae, show (20:Nat) = 16+4 from rfl, wpow_add U 16, ← List.append_assoc L]
        exact (List.prefix_append _ _).trans (List.prefix_append _ _)
      · simp only [List.length_append, length_wpow]; omega
    apply miss
    rw [c1]; exact pre.trans (List.prefix_append _ _)

end Paths.Scene.Measure.Lap15

namespace Paths.Scene.Measure
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {a b : G}

theorem Tile.split93 [Ungapped O] (f : Tile O a b) (R : Ranks O) (d : O.d = 6)
    (cur : R.Cur f.L.V) (lo : 15 ≤ f.k) {j : Nat} (eq : j = f.k - 9) (c : G) :
    f.front 6 c ∨ f.rear j c := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le lo
  have w := f.word
  rw [hm, wpow_add, List.append_assoc (wpow _ 15), ← List.append_assoc] at w
  have r := Lap15.clip15 R d cur c w
  rw [← List.append_assoc, ← wpow_add, show 6 + m = j by omega] at r
  exact r

end Paths.Scene.Measure
