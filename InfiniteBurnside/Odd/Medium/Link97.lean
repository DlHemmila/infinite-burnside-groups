import InfiniteBurnside.Odd.Medium.Row97
import InfiniteBurnside.Odd.Medium.Seen97
import InfiniteBurnside.Odd.Medium.Part97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Between the tree of the deciding end and the paths from a

`Sees`: the way from the deciding end to `y` and the one to `b` begin alike, and the one to `y` goes on with the later laps from `β` on.
`Sees.agree`: two such targets agree on the tree as far as both show the later laps. `Sees.run`: laps of a line on the tree are laps on the path from `a`. `Sees.laps`: the converse.
`extend`: a target follows a line as long as the later laps read the letters of the line.
-/

namespace Paths.Scene.Measure
open Words (Per)
open Clock
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X : Observer C}
  {a b : Point C} {w : Int → A} {v : Nat} {P D U : List A} {β m k : Nat} {o : Int} {y y' : G} {T T' : List A}

def Sees (X : Observer C) (a b : Point C) (P : List A) (w : Int → A) (v : Nat) (D : List A) (β : Nat) (o : Int) (y : G) (m : Nat) (T : List A) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ E, (C.ln X.1).back i * S.ev E = C.pt a.1 * S.ev P * S.ev (seg w 0 β) ∧
    (C.ln X.1).far i (C.pt b.1) = E ++ (seg w β (6 * v - β) ++ D) ∧ (C.ln X.1).far i y = E ++ (seg w β (m - β) ++ T) ∧
    (E.length : Int) = (C.ln X.1).W.length + (o + β - (C.ln X.1).pos i)

theorem View.sees (d : O.d = 6) (L : Late R w v) (V : ClockSight X.2 (address X b) w v o β (C.pt a.1 * S.ev P))
    (vb : View (C.ln X.1) (C.pt a.1 * S.ev P) w β (6 * v) D (C.pt b.1)) (vy : View (C.ln X.1) (C.pt a.1 * S.ev P) w β m T y) (hβ : β ≤ 2 * v)
    (cu : R.Cur U) {t : Nat} (pw : seg w t (6 * U.length) = wpow U 6) (le : β ≤ t) (f1 : t + 6 * U.length ≤ 6 * v) (f2 : t + 6 * U.length ≤ m) :
    Sees X a b P w v D β o y m T := by
  obtain ⟨i₀, h⟩ := vb.both vy d cu pw le f1 f2
  obtain ⟨i₁, h'⟩ := vb.length L V hβ
  refine ⟨i₀ + i₁, fun i hi => ?_⟩
  obtain ⟨E, e, f, f'⟩ := h i (by omega)
  obtain ⟨E', _, g, l⟩ := h' i (by omega)
  have : E = E' := List.append_cancel_right (f.symm.trans g)
  exact ⟨E, e, f, f', by rw [this]; exact l⟩

/-- Two sequences of targets agree as far as both show the later laps. -/
theorem Sees.agree {M : Nat} {s s' : Nat → G} (bM : β ≤ M)
    (h : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ m T, M ≤ m ∧ Sees X a b P w v D β o (s j) m T)
    (h' : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ m T, M ≤ m ∧ Sees X a b P w v D β o (s' j) m T) :
    Line.Agree (C.ln X.1) s s' (o + M) := by
  obtain ⟨j₀, h⟩ := h
  obtain ⟨j₁, h'⟩ := h'
  refine ⟨j₀ + j₁, fun j hj => ?_⟩
  obtain ⟨m, T, mM, i₀, r⟩ := h j (by omega)
  obtain ⟨m', T', mM', i₁, r'⟩ := h' j (by omega)
  refine ⟨i₀ + i₁ + (-(o + β)).toNat, fun i hi => ?_⟩
  obtain ⟨E, _, f, g, l⟩ := r i (by omega)
  obtain ⟨E', _, f', g', l'⟩ := r' i (by omega)
  have pi := (C.ln X.1).pos_le i
  have EE : E = E' := (List.append_inj (f.symm.trans f') (by omega)).1
  have cut : ∀ n, M ≤ n → ∀ Q : List A, seg w β (n - β) ++ Q = seg w β (M - β) ++ (seg w ((M : Nat) : Int) (n - M) ++ Q) := by
    intro n hn Q
    rw [show n - β = (M - β) + (n - M) by omega, seg_add, show (β : Int) + ((M - β : Nat) : Int) = M by omega, List.append_assoc]
  show List.take _ ((C.ln X.1).far i (s j)) = List.take _ ((C.ln X.1).far i (s' j))
  rw [g, g', ← EE, cut m mM, cut m' mM', ← List.append_assoc E, ← List.append_assoc E]
  apply take_same
  rw [List.length_append, length_seg]
  unfold Line.idx; omega

theorem front_split (bm : β ≤ m) (T : List A) : P ++ (seg w 0 m ++ T) = (P ++ seg w 0 β) ++ (seg w β (m - β) ++ T) := by
  conv => lhs; rw [show m = β + (m - β) by omega]
  rw [seg_add, Int.zero_add]; simp only [List.append_assoc]

/-- **Laps of a line on the tree are laps on the path from `a`.** -/
theorem Sees.run (h : Sees X a b P w v D β o y m T) (bm : β ≤ m) (word : O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T)) (n : C.Dir X.1) {q : Int}
    (ph : n.1.Phase q) (hs : (n.run X.2).s ≤ q) (vis : o + β ≤ (n.run X.2).σ) (ag : Line.Agree (C.ln X.1) (fun _ => y) n.1.rev.back ((n.run X.2).at (q + k * n.1.p))) :
    ∃ H, Str O (C.pt a.1) y n.1 q k H ∧ (H.length : Int) = P.length + ((n.run X.2).at q - o) := by
  have kp : (0 : Int) ≤ (k : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  obtain ⟨j₀, r⟩ := (n.run X.2).read (x := q + k * n.1.p) (by omega) ag (Int.le_refl _)
  obtain ⟨i₀, r⟩ := r j₀ (Nat.le_refl _)
  obtain ⟨i₁, h⟩ := h
  obtain ⟨T', f⟩ := r (i₀ + i₁ + (n.run X.2).i₁) (by omega)
  obtain ⟨E, e, _, f', l⟩ := h (i₀ + i₁ + (n.run X.2).i₁) (by omega)
  have lu := (n.run X.2).len (i₀ + i₁ + (n.run X.2).i₁) (by omega)
  have eq : E ++ (seg w β (m - β) ++ T) = (n.run X.2).U (i₀ + i₁ + (n.run X.2).i₁) ++ (sg n.1.lab (n.run X.2).s (q + k * n.1.p) ++ T') := by
    rw [← f', ← List.append_assoc]; exact f
  obtain ⟨M, hM, hR⟩ := prefix_cut eq (by omega)
  have ls := length_sg n.1.lab hs
  have lM := congrArg List.length hM
  rw [List.length_append] at lM
  refine ⟨(P ++ seg w 0 β) ++ M ++ sg n.1.lab (n.run X.2).s q, ⟨ph, ⟨T', ?_⟩, ?_⟩, ?_⟩
  · rw [word, front_split bm, hR, sg_split n.1.lab hs (by omega : q ≤ q + k * n.1.p), n.1.sg_phase ph k rfl]
    simp only [List.append_assoc]
  · rw [← (n.run X.2).src_at (i := i₀ + i₁ + (n.run X.2).i₁) (by omega) hs, hM]
    simp only [S.ev_append]
    rw [← mul_assoc, ← mul_assoc, e]
    simp only [mul_assoc]
  · simp only [List.length_append, length_seg]
    unfold Line.Run.at
    omega

/-- **Laps on the path from `a` are laps of a line on the tree.** -/
theorem Sees.laps (h : Sees X a b P w v D β o y m T) (bm : β ≤ m) (word : O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T)) (n : C.Dir X.1) {q : Int}
    {H : List A} (hk : O.d ≤ k) (st : Str O (C.pt a.1) y n.1 q k H) (le : P.length + β ≤ H.length) :
    Line.Agree (C.ln X.1) (fun _ => y) n.1.rev.back ((n.run X.2).at (q + k * n.1.p)) := by
  obtain ⟨T', f⟩ := st.word
  have eq := (word.symm.trans f)
  rw [front_split bm] at eq
  obtain ⟨M, hM, hR⟩ := prefix_cut eq (by rw [List.length_append, length_seg]; exact le)
  have e1 := O.ev_pref ((C.pt a.1)⁻¹ * y)
  have h3 := n.1.vtx_sg (by have : (0 : Int) ≤ (k : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
                            omega : q ≤ q + (k : Int) * n.1.p)
  rw [n.1.sg_phase st.phase k rfl] at h3
  have fin : n.1.vtx (q + (k : Int) * n.1.p) * S.ev T' = y := by
    rw [h3, st.src, mul_assoc, mul_assoc, ← S.ev_append, ← S.ev_append, ← f, e1, mul_inv_left]
  obtain ⟨i₀, h⟩ := h
  refine ((n.run X.2).of_shows hk (s := fun _ => y) ⟨0, fun _ _ => ⟨st.phase, i₀, fun i hi => ?_⟩⟩).2
  obtain ⟨E, _, _, f', _⟩ := h i hi
  refine ⟨E ++ M, T', ?_, fin⟩
  show (C.ln X.1).far i y = _
  rw [f', hR]; simp only [List.append_assoc]

/-- A target follows a line as long as its later laps read the letters of the line. -/
theorem extend (V : ClockSight X.2 (address X b) w v o β (C.pt a.1 * S.ev P)) (n : C.Dir X.1) {x x' : Int} (hx : (n.run X.2).s ≤ x) (lo : o + β ≤ (n.run X.2).at x)
    (xx : x ≤ x') (hi : (n.run X.2).at x' ≤ o + 5 * v) (ag : Line.Agree (C.ln X.1) (address X b).1 n.e.1 ((n.run X.2).at x))
    (read : ∀ i, x ≤ i → i < x' → n.1.lab i = w ((n.run X.2).at i - o)) : Line.Agree (C.ln X.1) (address X b).1 n.e.1 ((n.run X.2).at x') := by
  have b0 := V.lo
  obtain ⟨j₀, r⟩ := (n.run X.2).read hx ag (Int.le_refl _)
  obtain ⟨j₁, pin⟩ := V.pin
  refine ⟨j₀ + j₁ + (n.run X.2).j₁ + x'.toNat, fun j hj => ?_⟩
  obtain ⟨i₀, r⟩ := r j (by omega)
  obtain ⟨i₁, pin⟩ := pin j (by omega)
  refine ⟨i₀ + i₁ + (n.run X.2).i₁, fun i hi' => ?_⟩
  obtain ⟨T, f⟩ := r i (by omega)
  obtain ⟨Q, T', f', l, _⟩ := pin i (by omega)
  obtain ⟨l1, f2⟩ := (n.run X.2).word i j (by omega) (by omega)
  have far := n.1.pos_le j
  have len := (n.run X.2).len_to (i := i) (by omega) hx
  have len' := (n.run X.2).len_to (i := i) (by omega) (by omega : (n.run X.2).s ≤ x')
  have ax : (n.run X.2).at x' = (n.run X.2).at x + (x' - x) := by unfold Line.Run.at; omega
  -- the letters after `x`
  have e : ((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s x) ++ T =
      (Q ++ sg w β ((n.run X.2).at x - o)) ++ (sg w ((n.run X.2).at x - o) ((n.run X.2).at x' - o) ++ (sg w ((n.run X.2).at x' - o) (5 * v) ++ T')) := by
    rw [← f, f', sg_split w (by omega : (β : Int) ≤ (n.run X.2).at x - o) (by omega : (n.run X.2).at x - o ≤ 5 * (v : Int)),
      sg_split w (by omega : (n.run X.2).at x - o ≤ (n.run X.2).at x' - o) (by omega : (n.run X.2).at x' - o ≤ 5 * (v : Int))]
    simp only [List.append_assoc]
  have lw := length_sg w (by omega : (β : Int) ≤ (n.run X.2).at x - o)
  have hT := (List.append_inj e (by rw [List.length_append (as := Q)]; omega)).2
  have same : sg w ((n.run X.2).at x - o) ((n.run X.2).at x' - o) = sg n.1.lab x x' := by
    obtain ⟨t, ht⟩ : ∃ t : Nat, (t : Int) = x' - x := ⟨(x' - x).toNat, by omega⟩
    rw [show (n.run X.2).at x' - o = (n.run X.2).at x - o + t by omega, show x' = x + t by omega, sg_eq_seg, sg_eq_seg]
    apply seg_congr
    intro i hi
    rw [read (x + i) (by omega) (by omega)]; congr 1; unfold Line.Run.at; omega
  have f3 : (C.ln X.1).far i ((address X b).1 j) = ((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s x') ++ (sg w ((n.run X.2).at x' - o) (5 * v) ++ T') := by
    rw [f, hT, same, sg_split n.1.lab hx xx]; simp only [List.append_assoc]
  have f4 : (C.ln X.1).far i (n.e.1 j) = ((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s x') ++ (sg n.1.lab x' (-(n.1.pos j)) ++ n.1.Z) := by
    show (C.ln X.1).far i (n.1.rev.back j) = _
    rw [f2, sg_split n.1.lab (by omega : (n.run X.2).s ≤ x') (by omega : x' ≤ -(n.1.pos j))]; simp only [List.append_assoc]
  rw [f3, f4]
  apply take_same
  unfold Line.idx; omega

end Paths.Scene.Measure
