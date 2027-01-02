import InfiniteBurnside.Odd.Step.KeptCopy
import InfiniteBurnside.Odd.Frame.MeetArms
import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.Crossing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # docs/odd.md, (6.8): the three-lap rule for a later lap without a run of `top` laps -/

namespace Paths.Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {ℓ : Line O}

/-- The path from one end of a line towards the other one. -/
theorem far_end (ℓ : Line O) {i l : Nat} (h : O.d ≤ i + l) :
    ℓ.pos i ≤ -ℓ.pos l ∧ ℓ.far i (ℓ.rev.back l) = ℓ.W ++ sg ℓ.lab (ℓ.pos i) (-ℓ.pos l) ++ ℓ.Z := by
  have p0 := ℓ.p_pos
  have e : -ℓ.pos l = ℓ.pos i + ((i + l : Nat) : Int) * ℓ.p := by
    unfold pos; rw [show ((i + l : Nat) : Int) = (i : Int) + l by omega, Int.add_mul]; omega
  have kp : (0 : Int) ≤ ((i + l : Nat) : Int) * ℓ.p := Int.mul_nonneg (by omega) (by omega)
  have le : ℓ.pos i ≤ -ℓ.pos l := by omega
  have sgp := ℓ.sg_phase (ℓ.phase_pos i) (i + l) e
  have hp : O.Pref (ℓ.W ++ wpow ℓ.V (i + l) ++ ℓ.Z) := Old.Pref.splice ℓ.lapV ℓ.crossV ℓ.crossV h
  refine ⟨le, ?_⟩
  rw [sgp]
  apply ℓ.far_eq hp
  have h3 := ℓ.vtx_sg le
  have r : ℓ.rev.back l = ℓ.vtx (-ℓ.pos l) * S.ev ℓ.Z := by
    show ℓ.vtx (-ℓ.pos l) * (S.ev (S.winv ℓ.Z))⁻¹ = _
    rw [S.ev_winv, inv_inv]
  rw [r, h3, sgp, S.ev_append, S.ev_append]
  group

end Paths.Line

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b u z : Point C} {w : Int → A} {v m i j : Nat} {P D : List A}

private theorem take_seg {w : Int → A} {p n : Nat} (h : p ≤ n) : seg w 0 n = seg w 0 p ++ seg w (0 + (p : Int)) (n - p) := by
  conv => lhs; rw [show n = p + (n - p) by omega]
  rw [seg_add]

/-- The two ends leave `a → b` like the two ends of the pivot. -/
private theorem ends3 [Narrow O] (low : raw X u + (O.d + 4) ≤ min (raw X a) (raw X b))
    (high : max (raw X a) (raw X b) + (O.d + 4) ≤ raw X z) :
    BridgeEnds R (C.pt a.1) (C.pt b.1) (C.pt u.1) (C.pt z.1) := by
  let L := C.ln X.1
  let i := raw X u + 3
  let j := max (raw X a) (raw X b) + 3
  have f : L.Phase (i * L.p) := ⟨_, rfl⟩
  have g : L.Phase (j * L.p) := ⟨_, rfl⟩
  have l (c : Point C) (hc : raw X u + (O.d + 4) ≤ raw X c) :
      ∃ P, Str O (C.pt c.1) (C.pt u.1) L.rev (-(i * L.p + O.d * L.p)) O.d P := by
    have v := block3 (X := X) (a := u) (b := c) (k := O.d) (Nat.le_refl _) (i := i) (Int.le_refl _) (by unfold i; omega)
    exact Str.of_shows ⟨L.rev_phase (f.add O.d), 0, fun _ _ => v.flip f⟩
  have r (c : Point C) (hc : raw X c + 3 ≤ j) : ∃ P, Str O (C.pt c.1) (C.pt z.1) L (j * L.p) O.d P := by
    have v := block3 (X := X) (a := c) (b := z) (k := O.d) (Nat.le_refl _) hc (by unfold j; omega)
    exact Str.of_shows ⟨g, 0, fun _ _ => v⟩
  obtain ⟨P, x⟩ := l a (by omega)
  obtain ⟨Q, y⟩ := l b (by omega)
  obtain ⟨T, w⟩ := r a (by unfold j; omega)
  obtain ⟨U, v⟩ := r b (by unfold j; omega)
  exact ⟨L, C.cur _ X.2, ⟨_, _, _, x, y⟩, ⟨_, _, _, w, v⟩⟩

theorem across_ends [Ungapped O] [Narrow O] (K : Policy C) (f : (views111 K).Across a b u z X) :
    BridgeEnds R (C.pt a.1) (C.pt b.1) (C.pt u.1) (C.pt z.1) := by
  rcases f with ⟨l, r⟩ | ⟨l, r⟩
  · exact ends3 (X := X) l r
  · exact (ends3 (X := X) (u := z) (z := u) l r).flip

/-- **No line has its two ends on both sides of three missed copies.** -/
theorem no_three_missed (fr : Framed O) (L : Late R w v) {n : Line O} (cn : R.Cur n.V) {g x : G}
    (hm : m = i + 3 + j) (base : O.pref (g⁻¹ * x) = P ++ (seg w 0 (m * v) ++ D))
    (left : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O g P w (n.back l) (i * v + 1))
    (right : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O x (S.winv D) (rv S.bar w) (n.rev.back l) (j * v + 1)) : False := by
  have vp := L.v_pos
  obtain ⟨U, s, cU, fit, mark⟩ := L.mark
  have de : O.d * U.length = O.e * U.length + U.length := Nat.succ_mul _ _
  have dd : O.d = O.e + 1 := rfl
  have up : 0 < U.length := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ cU))
  obtain ⟨l₀, left⟩ := left
  obtain ⟨l₁, right⟩ := right
  obtain ⟨e, T₀, ray⟩ := n.exists_ray x
  obtain ⟨l₂, reads⟩ := ray.reads
  have mv : m * v = i * v + v + v + v + j * v := by rw [hm, Nat.add_mul, Nat.add_mul]; omega
  have cast : ∀ q : Nat, ((q * v : Nat) : Int) = (q : Int) * v := fun q => Int.natCast_mul _ _
  have mark1 : seg w ((i * v + s : Nat) : Int) (O.d * U.length) = wpow U O.d := by
    have := mark i; rw [← cast] at this; rw [← this]; congr 1
  have mark3 : seg w ((i * v + v + v + s : Nat) : Int) (O.d * U.length) = wpow U O.d := by
    have := mark (i + 2 : Nat); rw [← cast] at this; rw [← this]; congr 1; rw [Nat.add_mul]; omega
  -- cut the copies at a place
  have cut : ∀ p : Nat, p ≤ m * v → seg w 0 (m * v) = seg w 0 p ++ seg w p (m * v - p) := by
    intro p hp
    conv => lhs; rw [show m * v = p + (m * v - p) by omega]
    rw [seg_add, Int.zero_add]
  have cutM : ∀ p q : Nat, p + O.d * U.length ≤ q → seg w p (O.d * U.length) = wpow U O.d → seg w p (q - p) =
      wpow U O.d ++ seg w ((p + O.d * U.length : Nat) : Int) (q - (p + O.d * U.length)) := by
    intro p q hq hU
    rw [show q - p = O.d * U.length + (q - (p + O.d * U.length)) by omega, seg_add, hU]; congr 2
  have lap1 : ∀ p : Int, seg w p (O.d * U.length) = wpow U O.d → seg w p U.length = U := by
    intro p h
    rw [show O.d * U.length = U.length + O.e * U.length by omega, seg_add, dd, wpow_succ] at h
    exact (List.append_inj h (length_seg _ _ _)).1
  have lap7 : ∀ p : Nat, seg w p (O.d * U.length) = wpow U O.d → seg w ((p + O.e * U.length : Nat) : Int) U.length = U := by
    intro p h
    rw [show O.d * U.length = O.e * U.length + U.length by omega, seg_add, dd, wpow_succ'] at h
    have := (List.append_inj' h (length_seg _ _ _)).2
    rwa [show (p : Int) + ((O.e * U.length : Nat) : Int) = ((p + O.e * U.length : Nat) : Int) by omega] at this
  let l := l₀ + l₁ + l₂ + (e.natAbs + m * v + D.length + 7 + O.d)
  let l' := l₀ + l₁ + l₂ + (e.natAbs + T₀.length + v + 7 + O.d)
  let y := n.back l
  let y' := n.rev.back l'
  have noL := left l (by omega)
  have noR := right l' (by omega)
  -- the near end contains everything from the last lap of the first mark on
  have p1 : i * v + s + O.d * U.length ≤ m * v := by omega
  have b1 : O.pref ((g⁻¹ * y) * (y⁻¹ * x)) = (P ++ seg w 0 (i * v + s)) ++ wpow U O.d ++
      (seg w ((i * v + s + O.d * U.length : Nat) : Int) (m * v - (i * v + s + O.d * U.length)) ++ D) := by
    rw [show (g⁻¹ * y) * (y⁻¹ * x) = g⁻¹ * x by group, base, cut (i * v + s) (by omega), cutM _ _ p1 mark1]
    simp only [List.append_assoc]
  have view : ∃ E, n.far l x = E ++ (seg w ((i * v + v : Nat) : Int) (m * v - (i * v + v)) ++ D) := by
    rcases fr U (R.cur_lap _ cU) _ _ _ _ b1 with ⟨c, W', T, hU, hit⟩ | ⟨W', c, T, hU, hit⟩
    · exfalso
      apply noL
      have first := lap1 _ mark1
      have : Rch O g P w y (i * v + s + U.length) := by
        refine ⟨c :: T, ?_⟩
        rw [hit, show seg w 0 (i * v + s + U.length) = seg w 0 (i * v + s) ++ U by rw [seg_add, Int.zero_add, first]]
        simp only [List.append_assoc]
      exact this.mono (by omega)
    · refine ⟨T ++ c :: U ++ seg w ((i * v + s + O.d * U.length : Nat) : Int) ((i * v + v) - (i * v + s + O.d * U.length)), ?_⟩
      show O.pref (y⁻¹ * x) = _
      rw [hit, show m * v - (i * v + s + O.d * U.length) = ((i * v + v) - (i * v + s + O.d * U.length)) + (m * v - (i * v + v)) by omega, seg_add]
      simp only [List.append_assoc, List.cons_append]
      congr 6; omega
  obtain ⟨E, view⟩ := view
  -- so the line contains the middle copy
  have p3 : i * v + v + v + s + O.d * U.length ≤ m * v := by omega
  have cutE : seg w ((i * v + v : Nat) : Int) (m * v - (i * v + v)) =
      seg w ((i * v + v : Nat) : Int) (v + s) ++ (wpow U O.d ++
        seg w ((i * v + v + v + s + O.d * U.length : Nat) : Int) (m * v - (i * v + v + v + s + O.d * U.length))) := by
    rw [show m * v - (i * v + v) = (v + s) + (m * v - (i * v + v + v + s)) by omega, seg_add, ← cutM _ _ p3 mark3]
    congr 2; omega
  have b3 : O.pref ((y⁻¹ * y') * (y'⁻¹ * x)) = (E ++ seg w ((i * v + v : Nat) : Int) (v + s)) ++ wpow U O.d ++
      (seg w ((i * v + v + v + s + O.d * U.length : Nat) : Int) (m * v - (i * v + v + v + s + O.d * U.length)) ++ D) := by
    rw [show (y⁻¹ * y') * (y'⁻¹ * x) = y⁻¹ * x by group]
    have : O.pref (y⁻¹ * x) = _ := view
    rw [this, cutE]; simp only [List.append_assoc]
  have copy : ∃ T, n.far l y' = E ++ (seg w ((i * v + v : Nat) : Int) v ++ T) := by
    rcases fr U (R.cur_lap _ cU) _ _ _ _ b3 with ⟨c, W', T, hU, hit⟩ | ⟨W', c, T, hU, hit⟩
    · refine ⟨seg w ((i * v + v + v : Nat) : Int) s ++ U ++ c :: T, ?_⟩
      show O.pref (y⁻¹ * y') = _
      rw [hit, seg_add]
      simp only [List.append_assoc]
      congr 4
    · exfalso
      apply noR
      have last := lap7 _ mark3
      have whole : O.pref (y'⁻¹ * x) = (T ++ [c]) ++
          (seg w (((m * v : Nat) : Int) - ((v + j * v - s - O.e * U.length : Nat) : Int)) (v + j * v - s - O.e * U.length) ++ D) := by
        rw [hit, show v + j * v - s - O.e * U.length = U.length + (m * v - (i * v + v + v + s + O.d * U.length)) by omega, seg_add,
          show ((m * v : Nat) : Int) - ((U.length + (m * v - (i * v + v + v + s + O.d * U.length)) : Nat) : Int) =
            ((i * v + v + v + s + O.e * U.length : Nat) : Int) by omega, last,
          show ((i * v + v + v + s + O.e * U.length : Nat) : Int) + (U.length : Int) = ((i * v + v + v + s + O.d * U.length : Nat) : Int) by omega]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have : Rch O x (S.winv D) (rv S.bar w) y' (v + j * v - s - O.e * U.length) := by
        refine ⟨S.winv (T ++ [c]), ?_⟩
        rw [reflect O, whole, S.winv_append, S.winv_append, rv_copies L.per, List.append_assoc]
      exact this.mono (by omega)
  obtain ⟨T, copy⟩ := copy
  -- the middle copy lies on the periodic part of the line
  obtain ⟨le1, r1⟩ := reads l (by omega)
  obtain ⟨le2, r2⟩ := n.far_end (i := l) (l := l') (by omega)
  have len1 := congrArg List.length (view.symm.trans r1)
  have e1 := length_sg n.lab le1
  have e2 := length_sg n.lab le2
  have pl := n.pos_le l
  have pl' := n.pos_le l'
  simp only [List.length_append, length_seg] at len1
  have eq : E ++ sg w ((i * v + v : Nat) : Int) (((i * v + v : Nat) : Int) + (v : Int)) ++ T =
      n.W ++ sg n.lab (n.pos l) (-n.pos l') ++ n.Z := by
    rw [sg_eq_seg, List.append_assoc]; exact copy.symm.trans r2
  have mm := mid (u₁ := ((i * v + v : Nat) : Int)) (u₂ := n.pos l + (E.length - n.W.length)) (k := v) eq (Int.le_refl _)
    (Int.le_refl _) (by omega) (by omega) (by omega)
  apply L.not_on cn ((i + 1 : Nat) : Int) (n.pos l + (E.length - n.W.length))
  rw [← mm]; congr 1
  rw [← Int.natCast_mul, Nat.add_mul, Nat.one_mul]

/-- **Statement (3) for a later lap without a run of `top` laps** ((6.7) and (6.8)). The three alternatives for the chain are
those of `chain_cases`. -/
theorem light_loss [Ungapped O] [Narrow O] (K : Policy C) {h : Int} (hh : Reading.Views.Roomy (O.d + 3) (K.top + 4) h) (fr : Framed O) (l3 : Lost3 O)
    (L : Late R w v) (cap : Short R w K.top) (hm : m = i + 3 + j)
    (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D))
    (hu : Rch O (C.pt a.1) P w (C.pt u.1) v) (hz : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) v)
    (chain : u = z ∨ (∃ X, (views111 K).Pinned X a b ∧ (views111 K).Across a b u z X) ∨
      ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ (views111 K).Sequence h a b u z i) :
    Rch O (C.pt a.1) P w (C.pt u.1) (i * v + 1) ∨
      Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j * v + 1) := by
  have vp := L.v_pos
  have per := L.per
  -- a line separates the ends
  have cut : (∃ X, (views111 K).Across a b u z X) → Rch O (C.pt a.1) P w (C.pt u.1) (i * v + 1) ∨
      Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j * v + 1) := by
    rintro ⟨X, ac⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨n, cn, s1, s2⟩ := across_ends K ac
    obtain ⟨l₀, e1⟩ := s1.eventual
    obtain ⟨l₁, e2⟩ := s2.swap.eventual
    refine no_three_missed fr L cn hm base ⟨l₀, fun l hl r => no (.inl ?_)⟩ ⟨l₁, fun l hl r => no (.inr ?_)⟩
    · have s := e1 l hl (P ++ seg w 0 (i * v + 1)) (by
        refine ⟨seg w (0 + ((i * v + 1 : Nat) : Int)) (m * v - (i * v + 1)) ++ D, ?_⟩
        rw [base]
        have : i * v + 1 ≤ m * v := by rw [hm, Nat.add_mul, Nat.add_mul]; omega
        rw [take_seg this]; simp only [List.append_assoc])
      obtain ⟨T, t⟩ := r
      rw [Line.rev_rev] at s
      obtain ⟨T', t'⟩ := s.mpr ⟨T, by rw [t, List.append_assoc]⟩
      exact ⟨T', by rw [← t', List.append_assoc]⟩
    · have baser : O.pref ((C.pt b.1)⁻¹ * C.pt a.1) = S.winv D ++ (seg (rv S.bar w) 0 (m * v) ++ S.winv P) := by
        rw [reflect O, base, S.winv_append, S.winv_append, List.append_assoc]
        congr 2
        rw [← rv_copies (S := S) (m := m) per (m * v)]; congr 2; omega
      have s := e2 l hl (S.winv D ++ seg (rv S.bar w) 0 (j * v + 1)) (by
        refine ⟨seg (rv S.bar w) (0 + ((j * v + 1 : Nat) : Int)) (m * v - (j * v + 1)) ++ S.winv P, ?_⟩
        rw [baser]
        have : j * v + 1 ≤ m * v := by rw [hm, Nat.add_mul, Nat.add_mul]; omega
        rw [take_seg this]; simp only [List.append_assoc])
      obtain ⟨T, t⟩ := r
      obtain ⟨T', t'⟩ := s.mpr ⟨T, by rw [t, List.append_assoc]⟩
      exact ⟨T', by rw [← t', List.append_assoc]⟩
  rcases chain with rfl | ⟨X, _, ac⟩ | ⟨k, k1, k3, sq⟩
  · -- one point: the rule for the group itself
    have g : O.pref (((C.pt a.1)⁻¹ * C.pt u.1) * ((C.pt u.1)⁻¹ * C.pt b.1)) = P ++ wpow (seg w 0 v) m ++ D := by
      rw [show ((C.pt a.1)⁻¹ * C.pt u.1) * ((C.pt u.1)⁻¹ * C.pt b.1) = (C.pt a.1)⁻¹ * C.pt b.1 by group, base, ← seg_pow per,
        List.append_assoc]
    obtain ⟨T, t⟩ := hu
    obtain ⟨T', t'⟩ := hz
    have back : O.pref ((C.pt u.1)⁻¹ * C.pt b.1) = S.winv T' ++ (seg w (((1 * v : Nat) : Int) - (v : Int)) v ++ D) := by
      rw [reflect O, t', S.winv_append, S.winv_append, S.winv_winv, ← rv_copies (S := S) (m := 1) per v, S.winv_winv, List.append_assoc]
    rw [show ((1 * v : Nat) : Int) - (v : Int) = 0 by omega] at back
    rcases l3 _ L.lap L.occurs _ _ _ _ m g ⟨T, by rw [t, List.append_assoc]⟩ ⟨S.winv T', back.symm⟩ i j hm with
      ⟨c, U, T, hU, hit⟩ | ⟨U, c, T, hU, hit⟩
    · left
      have c0 : seg w ((i * v : Nat) : Int) 1 = [c] := by
        have h1 : seg w 0 v = seg w 0 1 ++ seg w (0 + ((1 : Nat) : Int)) (v - 1) := take_seg (by omega)
        rw [h1] at hU
        have h2 : seg w 0 1 = [c] := (List.append_inj (s₂ := [c]) hU (by simp [length_seg])).1
        have := seg_per per 0 i 1
        rw [← h2, ← this]; congr 1; rw [Int.natCast_mul]; omega
      refine ⟨T, ?_⟩
      rw [hit, seg_add, Int.zero_add, c0, seg_pow per]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    · right
      have cl : seg w (-1) 1 = [c] := by
        have h1 : seg w 0 v = seg w 0 (v - 1) ++ seg w ((v - 1 : Nat) : Int) 1 := by
          conv => lhs; rw [show v = (v - 1) + 1 by omega]
          rw [seg_add, Int.zero_add]
        rw [h1] at hU
        have h2 := (List.append_inj' hU rfl).2
        rw [← h2]
        have := seg_per per (-1) 1 1
        rw [← this]; congr 1; omega
      have whole : O.pref ((C.pt u.1)⁻¹ * C.pt b.1) = T ++ (seg w (((j * v : Nat) : Int) - ((j * v + 1 : Nat) : Int)) (j * v + 1) ++ D) := by
        rw [hit, show ((j * v : Nat) : Int) - ((j * v + 1 : Nat) : Int) = -1 by omega, Nat.add_comm (j * v) 1, seg_add, cl,
          show (-1 : Int) + ((1 : Nat) : Int) = 0 by omega, seg_pow per]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨S.winv T, ?_⟩
      rw [reflect O, whole, S.winv_append, S.winv_append, rv_copies per, List.append_assoc]
  · exact cut ⟨X, ac⟩
  · rcases sq.light hh k3 (fun X _ wide => kept_ends (by have := K.low_ge; have := K.top_ge; omega) L cap (by omega) base hu hz wide) with ⟨e, _⟩ | ⟨X, u', z', q, e1, e2, small⟩
    · omega
    · exact cut ⟨X, q.across_of hh.fit e1 e2 small⟩

end Paths.Scene.Measure
