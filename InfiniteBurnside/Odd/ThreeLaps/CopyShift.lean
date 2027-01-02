import InfiniteBurnside.Odd.ThreeLaps.CopyFacts
import InfiniteBurnside.Odd.Frame.RootTranslate
import InfiniteBurnside.Odd.Frame.RootMoves

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Long runs, E3 and E4: one copy further

Three runs `f₁, f₂, f₃` with the same lap end at `y`, `y + v`, `y + 2 v` on the strip. The translation by one copy of `W` takes the line of the first one to the second one and the
second one to the third one (`Ends.moves`). It moves departures and prices by the same whole number of laps as the boundary `zero` of the run. So measured from there
`D_2(3) = D_1(2)`, `D_2(1) = D_3(2)` and `P_2(3) = P_1(2)` (`three_sights`).
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-- A line does not return to a vertex of the same phase. -/
theorem Line.vtx_once (L : Line O) {q q' : Int} (h : L.Phase q) (h' : L.Phase q') (e : L.vtx q = L.vtx q') : q = q' := by
  have p0 := L.p_pos
  have key : ∀ n : Nat, 0 < n → ¬ ∀ x, L.vtx x = L.vtx (x + (n : Int) * L.p) := by
    intro n n0 s
    have b : L.back (O.d + n) = L.back O.d := by
      unfold Line.back
      rw [s (L.pos (O.d + n))]
      congr 2
      unfold Line.pos
      rw [Int.natCast_add, Int.add_mul]; omega
    have c1 := L.far_cross (j := O.d + n) (k := 0) (by omega)
    have c2 := L.far_cross (j := O.d) (k := 0) (by omega)
    have f : L.far (O.d + n) (L.rev.back 0) = L.far O.d (L.rev.back 0) := by unfold Line.far; rw [b]
    have len := congrArg List.length (c1.symm.trans (f.trans c2))
    simp only [List.length_append, length_wpow, L.length_V] at len
    have := Nat.le_mul_of_pos_right n p0
    rw [Nat.add_zero, Nat.add_zero, Nat.add_mul] at len
    omega
  obtain ⟨i, hi⟩ := id h
  obtain ⟨j, hj⟩ := id h'
  have sh := (Line.shift_of_vtx rfl h h' e).1
  have m : q - q' = (i - j) * L.p := by rw [hi, hj, Int.sub_mul]
  rcases Int.lt_trichotomy i j with lt | eq | gt
  · exfalso
    refine key (j - i).toNat (by omega) fun x => ?_
    have := sh (x + ((j - i).toNat : Int) * L.p)
    rw [this, m, show ((j - i).toNat : Int) = j - i by omega]
    congr 1; rw [Int.sub_mul, Int.sub_mul]; omega
  · rw [hi, hj, eq]
  · exfalso
    refine key (i - j).toNat (by omega) fun x => ?_
    rw [sh x, m, show ((i - j).toNat : Int) = i - j by omega]

theorem Line.up_back (L : Line O) (e u : Int) : L.up (e - u * L.p) = L.up e - u := by
  have p : (0 : Int) < L.p := by have := L.p_pos; omega
  have h := L.up_spec e
  have h' := L.up_spec (e - u * L.p)
  have a : L.up (e - u * L.p) < L.up e - u + 1 := by
    apply Int.lt_of_mul_lt_mul_right (a := (L.p : Int)) _ (Int.le_of_lt p)
    rw [Int.add_mul, Int.sub_mul]; omega
  have b : L.up e - u < L.up (e - u * L.p) + 1 := by
    apply Int.lt_of_mul_lt_mul_right (a := (L.p : Int)) _ (Int.le_of_lt p)
    rw [Int.add_mul, Int.sub_mul]; omega
  omega

namespace Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel] {R : Ranks O} {α : Type} {C : Scene R α} {t : G} {F : α → α}

/-- The image of an observer. -/
def Moved (F : α → α) (X X' : Observer C) : Prop := F X.1 = X'.1

/-- Departures toward lines under a translation. -/
theorem Moved.sight (M : Moves C t F) {X X' Y Y' : Observer C} (ne : X ≠ Y) (ne' : X' ≠ Y') (x : Moved F X X') (y : Moved F Y Y') {u : Int}
    (tr : Line.Trans t (C.ln X.1) (C.ln X'.1) u) : sight X' Y' = sight X Y - u := by
  obtain ⟨u', tr'⟩ := M.ln Y.1 Y.2
  rw [show F Y.1 = Y'.1 from y] at tr'
  have d := tr.dep (line_dep ne)
  have d' : Dep (C.ln X'.1) (C.ln Y'.1).back (atLine X Y - u * (C.ln X.1).p) := by
    obtain ⟨j₀, h⟩ := d
    refine ⟨j₀ + u'.natAbs, fun j hj => ?_⟩
    have e : ((j - u').toNat : Int) = j - u' := by omega
    obtain ⟨T, h⟩ := h (j - u').toNat (by omega)
    exact ⟨T, by rw [tr'.back e]; exact h⟩
  have e := Dep.unique (line_dep ne') d'
  have pe : (C.ln X'.1).p = (C.ln X.1).p := tr.p
  show (C.ln X'.1).up (atLine X' Y') = (C.ln X.1).up (atLine X Y) - u
  rw [e, ← Line.up_back]
  unfold Line.up
  rw [pe]

/-- Prices of lines under a translation. -/
theorem Moved.price [Ungapped O] (six : 6 ≤ O.d) (M : Moves C t F) {X X' Y Y' : Observer C} (ne : X ≠ Y) (x : Moved F X X') (y : Moved F Y Y') {u : Int}
    (tr : Line.Trans t (C.ln X.1) (C.ln X'.1) u) : (Policy.safePolicy C six).lap X'.1 Y'.1 = (Policy.safePolicy C six).lap X.1 Y.1 - u := by
  have tr₀ := tr
  rw [← show F X.1 = X'.1 from x] at tr₀
  have h := Policy.price_move six M X.2 tr₀ (z := Y.1) (distinct ne.symm)
  rw [show F X.1 = X'.1 from x, show F Y.1 = Y'.1 from y] at h
  have pe : (C.ln X'.1).p = (C.ln X.1).p := tr.p
  have p0 := (C.ln X.1).p_pos
  unfold Policy.lap
  rw [h, pe]
  have e : (Policy.safePolicy C six).cash X.1 Y.1 - u * (((200 : Nat) : Int) * (C.ln X.1).p) + (C.ln X.1).p =
      ((Policy.safePolicy C six).cash X.1 Y.1 + (C.ln X.1).p) + (200 * ((C.ln X.1).p : Int)) * (-u) := by
    rw [Int.mul_neg, Int.mul_comm (200 * ((C.ln X.1).p : Int)) u]
    have : (((200 : Nat) : Int) * (C.ln X.1).p) = 200 * (C.ln X.1).p := rfl
    rw [this]; omega
  rw [e, Int.add_mul_ediv_left _ _ (by omega)]
  omega

variable {a b : Point C} {w : Int → A} {v m y : Nat} {P D : List A} {f g f₁ f₂ f₃ : Mounted C (C.pt a.1) (C.pt b.1)}

/-- The run `f` ends at the place `y` of the strip. -/
structure EndsAt (P : List A) (y : Nat) (f : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  place : f.B.en = P.length + y
  face : Faced f

/-- The vertex at the end of the run. -/
theorem EndsAt.vertex (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)) (le : y ≤ m * v) (e : EndsAt P y f) :
    (C.ln f.X.1).vtx f.B.flip.q = C.pt a.1 * S.ev P * S.ev (sg w 0 y) := by
  have h1 : f.B.P ++ wpow f.B.L.V f.B.k = P ++ seg w 0 y := by
    have l : P ++ seg w 0 y <+: O.pref ((C.pt a.1)⁻¹ * C.pt b.1) := by
      refine ⟨seg w (0 + (y : Int)) (m * v - y) ++ D, ?_⟩
      rw [base]
      conv => rhs; rw [show m * v = y + (m * v - y) by omega]
      rw [seg_add]; simp only [List.append_assoc]
    have len : (f.B.P ++ wpow f.B.L.V f.B.k).length = (P ++ seg w 0 y).length := by
      have := e.place
      unfold Tile.en at this
      rw [List.length_append, List.length_append, length_wpow, length_seg]; exact this
    exact (before_take f.B.front_base l (Nat.le_of_eq len)).eq_of_length len
  have h2 : f.B.L.vtx (f.B.q + f.B.k * f.B.L.p) = C.pt a.1 * S.ev (f.B.P ++ wpow f.B.L.V f.B.k) := by
    have hk : (0 : Int) ≤ (f.B.k : Int) * f.B.L.p := Int.mul_nonneg (by omega) (by omega)
    have h := f.B.L.vtx_sg (by omega : f.B.q ≤ f.B.q + (f.B.k : Int) * f.B.L.p)
    rw [f.B.L.sg_phase f.B.phase f.B.k rfl, f.B.src] at h
    rw [h, S.ev_append, mul_assoc]
  have h3 : sg w 0 (y : Int) = seg w 0 y := by rw [show (y : Int) = 0 + (y : Int) by omega, sg_eq_seg]
  rw [← e.face, f.B.L.rev_vtx]
  show f.B.L.vtx (-(-(f.B.q + f.B.k * f.B.L.p))) = _
  rw [Int.neg_neg, h2, h1, S.ev_append, h3, mul_assoc]

/-- **The translation by one copy takes the line of `f` to the one of `g`**, and the boundary of the run with it. -/
theorem EndsAt.moves (per : Words.Per w v) (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)) (le : y + v ≤ m * v)
    (M : Moves C (lapStep S w v (C.pt a.1 * S.ev P)) F) (name : f.B.L.V = g.B.L.V) (ef : EndsAt P y f) (eg : EndsAt P (y + v) g) :
    Moved F f.X g.X ∧ ∃ u, Line.Trans (lapStep S w v (C.pt a.1 * S.ev P)) (C.ln f.X.1) (C.ln g.X.1) u ∧ g.zero = f.zero - u := by
  have vf := ef.vertex base (by omega)
  have vg := eg.vertex base le
  have step := lapStep_vtx (S := S) per (C.pt a.1 * S.ev P) (y := (y : Int)) (by omega)
  have push : (C.ln g.X.1).vtx g.B.flip.q = lapStep S w v (C.pt a.1 * S.ev P) * (C.ln f.X.1).vtx f.B.flip.q := by
    rw [vg, vf, ← step, Int.natCast_add]
  obtain ⟨u, tr⟩ := M.ln f.X.1 f.X.2
  let X' : Observer C := ⟨F f.X.1, (M.line_iff _).mpr f.X.2⟩
  have pe : (C.ln X'.1).p = (C.ln f.X.1).p := tr.p
  have phf : (C.ln f.X.1).Phase f.B.flip.q := by rw [← ef.face]; exact f.B.flip.phase
  have phg : (C.ln g.X.1).Phase g.B.flip.q := by rw [← eg.face]; exact g.B.flip.phase
  have ph : (C.ln X'.1).Phase (f.B.flip.q - u * (C.ln f.X.1).p) := by
    obtain ⟨i, hi⟩ := phf
    exact ⟨i - u, by rw [hi, pe, Int.sub_mul]⟩
  have vx : (C.ln X'.1).vtx (f.B.flip.q - u * (C.ln f.X.1).p) = (C.ln g.X.1).vtx g.B.flip.q := by
    rw [push, tr.vtx, Int.sub_add_cancel]
  have vv : (C.ln X'.1).V = (C.ln g.X.1).V := by
    rw [tr.V, ← ef.face, ← eg.face, Line.rev_V, Line.rev_V, name]
  have same : X' = g.X := by
    apply Classical.byContradiction
    intro ne
    exact (C.differ _ _ X'.2 g.X.2 (distinct ne)).1 _ (Line.shift_of_vtx vv ph phg vx)
  have mo : F f.X.1 = g.X.1 := congrArg Subtype.val same
  rw [mo] at tr
  refine ⟨mo, u, tr, ?_⟩
  have ph' : (C.ln g.X.1).Phase (f.B.flip.q - u * (C.ln f.X.1).p) := by rw [← mo]; exact ph
  have vx' : (C.ln g.X.1).vtx (f.B.flip.q - u * (C.ln f.X.1).p) = (C.ln g.X.1).vtx g.B.flip.q := by rw [← mo]; rw [← mo] at vx; exact vx
  have q := (C.ln g.X.1).vtx_once ph' phg vx'
  show (C.ln g.X.1).up g.B.flip.q = (C.ln f.X.1).up f.B.flip.q - u
  rw [← q, ← Line.up_back]
  unfold Line.up
  rw [tr.p]

/-- **Three copies.** Measured from the boundaries toward `b`, neighboring copies see each other in the same way. -/
theorem three_sights [Ungapped O] (six : 6 ≤ O.d) (mv : ∀ t, ∃ F, Moves C t F) (per : Words.Per w v)
    (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)) (le : y + v + v ≤ m * v)
    (n₁ : f₁.B.L.V = f₂.B.L.V) (n₂ : f₂.B.L.V = f₃.B.L.V) (ne₁ : f₁.X ≠ f₂.X) (ne₂ : f₂.X ≠ f₃.X)
    (e₁ : EndsAt P y f₁) (e₂ : EndsAt P (y + v) f₂) (e₃ : EndsAt P (y + v + v) f₃) :
    sight f₂.X f₃.X - f₂.zero = sight f₁.X f₂.X - f₁.zero ∧ sight f₃.X f₂.X - f₃.zero = sight f₂.X f₁.X - f₂.zero ∧
    (Policy.safePolicy C six).lap f₂.X.1 f₃.X.1 - f₂.zero = (Policy.safePolicy C six).lap f₁.X.1 f₂.X.1 - f₁.zero := by
  obtain ⟨F, M⟩ := mv (lapStep S w v (C.pt a.1 * S.ev P))
  obtain ⟨m₁, u, t₁, z₁⟩ := EndsAt.moves per base (by omega) M n₁ e₁ e₂
  obtain ⟨m₂, u', t₂, z₂⟩ := EndsAt.moves per base le M n₂ e₂ e₃
  have s₁ := Moved.sight M ne₁ ne₂ m₁ m₂ t₁
  have s₂ := Moved.sight M ne₁.symm ne₂.symm m₂ m₁ t₂
  have s₃ := Moved.price six M ne₁ m₁ m₂ t₁
  omega

end Scene.Measure
end Paths
