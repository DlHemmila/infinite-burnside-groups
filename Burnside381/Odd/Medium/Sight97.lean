import Burnside381.Odd.Medium.Runs97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # What the two ends of an observer see of six later laps -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int}

/-- From far back on `ℓ` the path to `z` shows `w` from `β` on, and then `D`. The place `0` of `w` is at `g`. -/
def View (ℓ : Line O) (g : G) (w : Int → A) (β n : Nat) (D : List A) (z : G) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ E, ℓ.back i * S.ev E = g * S.ev (seg w 0 β) ∧
    ℓ.far i z = E ++ (seg w β (n - β) ++ D)

/-- The end from which the observer enters sees everything. -/
theorem view_near {g z : G} {L : Line O} {q : Int} {H : List A} {n : Nat} (d : O.d = 6)
    (st : Str O g z L q 36 H) (low : H.length ≤ P.length)
    (word : O.pref (g⁻¹ * z) = P ++ (seg w 0 n ++ D)) : View L (g * S.ev P) w 0 n D z := by
  obtain ⟨T, f⟩ := st.word
  obtain ⟨M, hM, hT⟩ := prefix_cut (f.symm.trans word) low
  have e38 : wpow L.V 36 = wpow L.V O.d ++ wpow L.V 30 := by rw [← wpow_add, d]
  have hp := O.pref_pref (g⁻¹ * z)
  rw [f, e38, List.append_assoc, ← List.append_assoc H] at hp
  have f' : O.pref (g⁻¹ * z) = H ++ (wpow L.V O.d ++ (wpow L.V 30 ++ T)) := by
    rw [f, e38]; simp only [List.append_assoc]
  obtain ⟨i₁, r⟩ := Line.far_of_mark hp st.phase (Line.end_of st.phase f' st.src)
  refine ⟨i₁, fun i hi => ?_⟩
  obtain ⟨l1, l2⟩ := r i hi
  have dp : (0 : Int) ≤ O.d * L.p := Int.mul_nonneg (by omega) (by omega)
  refine ⟨L.W ++ sg L.lab (L.pos i) q ++ M, ?_, ?_⟩
  · have h9 := L.vtx_sg l1
    have : L.back i * S.ev (L.W ++ sg L.lab (L.pos i) q ++ M) = L.vtx q * S.ev M := by
      rw [h9, S.ev_append, S.ev_append]
      unfold Line.back
      group
    rw [this, st.src, hM, S.ev_append]
    show _ = g * (S.ev H * S.ev M) * S.ev ([] : List A)
    rw [S.ev_nil, mul_one, mul_assoc]
  · rw [l2, sg_split L.lab l1 (by omega : q ≤ q + O.d * L.p), L.sg_mark st.phase]
    have : wpow L.V O.d ++ (wpow L.V 30 ++ T) = M ++ (seg w 0 n ++ D) := by
      rw [← hT, e38]; simp only [List.append_assoc]
    simp only [List.append_assoc]
    rw [this]; rfl

/-- The other end sees the first run at the latest from its lap 11 on. -/
theorem view_far (fr : Framed O) (d : O.d = 6) (full : C.Full) {g z : G} {L : Line O} {q : Int} {H : List A} {n s₀ : Nat}
    (cl : R.Cur L.V) (sp : Spot R w v U k x s y) (x1 : 1 ≤ x) (hs : (s₀ : Int) = s)
    (st : Str O g z L q 36 H) (low : H.length ≤ P.length)
    (word : O.pref (g⁻¹ * z) = P ++ (seg w 0 n ++ D)) (fit : s₀ + k * U.length ≤ n) :
    View L.rev (g * S.ev P) w (s₀ + 10 * U.length) n D z := by
  have hde : O.d = O.e + 1 := rfl
  have sz := sp.size
  have k19 := Nat.mul_le_mul_right U.length sp.size
  have u0 := sp.pos
  -- the tile of the first run
  have en : n = s₀ + (k * U.length + (n - (s₀ + k * U.length))) := by omega
  have word' : O.pref (g⁻¹ * z) = (P ++ seg w 0 s₀) ++ (wpow U k ++
      (seg w (s + ((k * U.length : Nat) : Int)) (n - (s₀ + k * U.length)) ++ D)) := by
    rw [word]
    conv => lhs; rw [en]
    rw [seg_add, seg_add, Int.zero_add, hs, sp.pow]
    simp only [List.append_assoc]
  obtain ⟨F, fV, fk, fP, fT⟩ := mount97 full (by omega) sp.cur word'
  obtain ⟨T, f⟩ := st.word
  have e38 : wpow L.V 36 = wpow L.V O.d ++ wpow L.V 30 := by rw [← wpow_add, d]
  have f' : O.pref (g⁻¹ * z) = H ++ (wpow L.V O.d ++ (wpow L.V 30 ++ T)) := by
    rw [f, e38]; simp only [List.append_assoc]
  obtain ⟨j₁, hj⟩ := Line.to_end st.phase f' st.src (P.length + s₀ + 6 * U.length)
  refine ⟨j₁, fun j hj' => ?_⟩
  obtain ⟨r, r1, _, _, pr⟩ := hj j hj'
  have p0 := L.p_pos
  have rp : r ≤ r * L.p := Nat.le_mul_of_pos_right r p0
  have rear := (F.B.split fr (i := 6) (j := k - 10) (by decide) (by omega) (by omega) (L.rev.back j)).resolve_left (by
    rintro ⟨T', e⟩
    have st' : Str O g (L.rev.back j) L q r H := ⟨st.phase, ⟨_, pr⟩, st.src⟩
    have reach : Rch O g P w (L.rev.back j) (s₀ + 6 * U.length) := by
      refine ⟨T', ?_⟩
      rw [← e, fP, fV, seg_add, Int.zero_add, hs, sp.seven]
      simp only [List.append_assoc]
    exact sp.clash d cl fun i h1 h2 => onWord st' reach (by omega) (by omega) (by omega) (by omega))
  obtain ⟨E, e⟩ := rear
  have cut : seg w (s₀ + 10 * U.length : Nat) (n - (s₀ + 10 * U.length)) =
      wpow U (k - 10) ++ seg w (s + ((k * U.length : Nat) : Int)) (n - (s₀ + k * U.length)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 10 ≤ k by omega)
    have pw := sp.pow
    rw [Nat.add_mul, seg_add, wpow_add] at pw
    have p2 := (List.append_inj pw (by rw [length_seg, length_wpow])).2
    have e1 : n - (s₀ + 10 * U.length) = m * U.length + (n - (s₀ + (10 + m) * U.length)) := by
      rw [Nat.add_mul] at fit ⊢; omega
    rw [e1, seg_add, show 10 + m - 10 = m by omega]
    congr 1
    · rw [← p2]; congr 1; omega
    · congr 1; rw [Nat.add_mul]; omega
  refine ⟨E, ?_, ?_⟩
  · have h1 := O.ev_pref ((L.rev.back j)⁻¹ * z)
    have h2 := O.ev_pref (g⁻¹ * z)
    rw [← e, fV, fT, ← List.append_assoc (wpow U (k - 10)), ← cut, S.ev_append] at h1
    have en' : n = (s₀ + 10 * U.length) + (n - (s₀ + 10 * U.length)) := by omega
    rw [word] at h2
    conv at h2 => lhs; rw [en']
    rw [seg_add, Int.zero_add, S.ev_append, S.ev_append, S.ev_append] at h2
    rw [S.ev_append] at h1
    apply mul_right_cancel (b := S.ev (seg w (s₀ + 10 * U.length : Nat) (n - (s₀ + 10 * U.length))) * S.ev D)
    rw [mul_assoc, h1, mul_inv_left, mul_assoc, mul_assoc, ← mul_assoc (S.ev (seg w 0 _)), h2, mul_inv_left]
  · show O.pref ((L.rev.back j)⁻¹ * z) = _
    rw [← e, fV, fT, cut]; simp only [List.append_assoc]

/-- Two targets seen alike have the same words in front. -/
theorem View.both {ℓ : Line O} {g z z' : G} {β n n' : Nat} {D D' : List A} (h : View ℓ g w β n D z)
    (h' : View ℓ g w β n' D' z') (d : O.d = 6) (cu : R.Cur U) {t : Nat} (pw : seg w t (6 * U.length) = wpow U 6)
    (le : β ≤ t) (f1 : t + 6 * U.length ≤ n) (f2 : t + 6 * U.length ≤ n') :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ E, ℓ.back i * S.ev E = g * S.ev (seg w 0 β) ∧
      ℓ.far i z = E ++ (seg w β (n - β) ++ D) ∧ ℓ.far i z' = E ++ (seg w β (n' - β) ++ D') := by
  obtain ⟨i₀, h⟩ := h
  obtain ⟨i₁, h'⟩ := h'
  refine ⟨i₀ + i₁, fun i hi => ?_⟩
  obtain ⟨E, e, f⟩ := h i (by omega)
  obtain ⟨E', e', f'⟩ := h' i (by omega)
  have cut : ∀ N, t + 6 * U.length ≤ N → seg w β (N - β) = seg w β (t - β) ++ wpow U O.d ++
      seg w ((t + 6 * U.length : Nat) : Int) (N - (t + 6 * U.length)) := by
    intro N hN
    rw [show N - β = (t - β) + (6 * U.length + (N - (t + 6 * U.length))) by omega, seg_add, seg_add,
      show (β : Int) + ((t - β : Nat) : Int) = t by omega, pw, d, List.append_assoc]
    congr 3
  have p1 := ℓ.far_pref i z
  have p2 := ℓ.far_pref i z'
  rw [f, cut n f1] at p1
  rw [f', cut n' f2] at p2
  have q1 : O.Pref ((E ++ seg w β (t - β)) ++ wpow U O.d ++ (seg w ((t + 6 * U.length : Nat) : Int) (n - (t + 6 * U.length)) ++ D)) := by
    simpa only [List.append_assoc] using p1
  have q2 : O.Pref ((E' ++ seg w β (t - β)) ++ wpow U O.d ++ (seg w ((t + 6 * U.length : Nat) : Int) (n' - (t + 6 * U.length)) ++ D')) := by
    simpa only [List.append_assoc] using p2
  have ev : S.ev E = S.ev E' := mul_left_cancel (e.trans e'.symm)
  have := Old.Pref.eq_before (R.cur_lap _ cu) q1 q2 (by rw [S.ev_append, S.ev_append, ev])
  have EE := List.append_cancel_right this
  exact ⟨E, e, f, by rw [EE]; exact f'⟩

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int} {g : G} {β : Nat}

/-- The position of the display on the tree of the observer. -/
theorem View.sight (L : Late R w v) (vw : View (C.ln X.1) g w β (6 * v) D (C.pt b.1)) (hβ : β ≤ 2 * v) :
    ∃ o, ClockSight X.2 (address X b) w v o β g := by
  obtain ⟨i₀, h⟩ := vw
  have cut : seg w β (6 * v - β) = sg w β (5 * v) ++ seg w ((5 * v : Nat) : Int) (1 * v) := by
    rw [show 6 * v - β = (5 * v - β) + 1 * v by omega, seg_add]
    congr 1
    · rw [← sg_eq_seg]; congr 1; omega
    · congr 1; omega
  have rd : Rd (C.ln X.1) w v g (C.pt b.1) β := by
    refine ⟨i₀, fun i hi => ?_⟩
    obtain ⟨E, e, f⟩ := h i hi
    refine ⟨E, seg w ((5 * v : Nat) : Int) (1 * v) ++ D, ?_, ?_⟩
    · rw [f, cut]; simp only [List.append_assoc]
    · rw [e, ← sg_eq_seg, Int.zero_add]
  obtain ⟨o, i₁, r⟩ := Rd.place L rd (by omega)
  exact ⟨o, L, by omega, by omega, 0, fun _ _ => ⟨i₁, r⟩⟩

/-- Two targets agree as far as their common letters. -/
theorem View.agree {m : Nat} {D' : List A} {o : Int} (L : Late R w v)
    (V : ClockSight X.2 (address X b) w v o β g)
    (h : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ E, (C.ln X.1).back i * S.ev E = g * S.ev (seg w 0 β) ∧
      (C.ln X.1).far i (C.pt b.1) = E ++ (seg w β (6 * v - β) ++ D) ∧
      (C.ln X.1).far i (C.pt c.1) = E ++ (seg w β (m - β) ++ D')) (hβ : β ≤ 2 * v) (bm : β ≤ m) (m7 : m ≤ 6 * v) :
    (tree X.2).agree (address X b) (address X c) (o + m) := by
  obtain ⟨j₀, pin⟩ := V.pin
  obtain ⟨i₁, pin⟩ := pin j₀ (Nat.le_refl _)
  obtain ⟨i₀, h⟩ := h
  refine ⟨0, fun _ _ => ⟨i₀ + i₁ + (-(o + β)).toNat, fun i hi => ?_⟩⟩
  obtain ⟨E, e, f, f'⟩ := h i (by omega)
  obtain ⟨Q, T, q, l, e2⟩ := pin i (by omega)
  have ff : (C.ln X.1).far i (C.pt b.1) = Q ++ sg w β (5 * v) ++ T := q
  have pi := (C.ln X.1).pos_le i
  -- the word in front is the same
  have EQ : E = Q := by
    have cut : seg w β (6 * v - β) = sg w β (5 * v) ++ seg w ((5 * v : Nat) : Int) (1 * v) := by
      rw [show 6 * v - β = (5 * v - β) + 1 * v by omega, seg_add]
      congr 1
      · rw [← sg_eq_seg]; congr 1; omega
      · congr 1; omega
    have fE : (C.ln X.1).far i (C.pt b.1) = E ++ sg w β (5 * v) ++ (seg w ((5 * v : Nat) : Int) (1 * v) ++ D) := by
      rw [f, cut]; simp only [List.append_assoc]
    have e0 : (C.ln X.1).back i * S.ev E = g * S.ev (sg w 0 β) := by
      rw [e, ← sg_eq_seg, Int.zero_add]
    have sh := L.share (by omega) (by omega) (by omega) (by omega) ff e2 fE e0
    rw [fE] at sh
    simp only [List.append_assoc] at sh
    exact List.append_cancel_right (as := E) (cs := Q) (bs := sg w β (5 * v) ++ (seg w ((5 * v : Nat) : Int) (1 * v) ++ D)) (by simpa only [List.append_assoc] using sh)
  have lE : (E.length : Int) = (C.ln X.1).W.length + (o + β - (C.ln X.1).pos i) := by rw [EQ]; exact l
  show List.take _ ((C.ln X.1).far i (C.pt b.1)) = List.take _ ((C.ln X.1).far i (C.pt c.1))
  have n1 : (C.ln X.1).idx i (o + m) = (E ++ seg w β (m - β)).length + 0 := by
    unfold Line.idx; rw [List.length_append, length_seg]; omega
  rw [f, f', show 6 * v - β = (m - β) + (6 * v - m) by omega, seg_add, List.append_assoc, ← List.append_assoc E,
    ← List.append_assoc E]
  exact (Line.take_beyond n1).mpr rfl

/-- A line with laps in the display. Its run starts before them. -/
theorem ClockSight.sit {hX : C.line X.1} {z : C.Dest X.1} {o β : Int} (V : ClockSight hX z w v o β g) (n : C.Dir X.1)
    {q y : Int} {j : Nat} (ph : n.1.Phase q) (vt : n.1.vtx q = g * S.ev (sg w 0 y))
    (pw : seg w y (j * n.1.p) = wpow n.1.V j) (dj : O.d ≤ j) (lo : β ≤ y)
    (hi : y + ((j * n.1.p : Nat) : Int) ≤ 5 * v) :
    (n.run hX).s ≤ q ∧ (n.run hX).at q = o + y ∧
      Line.Agree (C.ln X.1) z.1 n.e.1 ((n.run hX).at (q + j * n.1.p)) := by
  have b0 := V.lo
  obtain ⟨j₀, hr⟩ := V.pin
  have on : ∀ t, j₀ ≤ t → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P T,
      (C.ln X.1).far i (z.1 t) = P ++ wpow n.1.V j ++ T ∧
        (P.length : Int) = (C.ln X.1).W.length + (o + y - (C.ln X.1).pos i) ∧
        (C.ln X.1).back i * S.ev P = n.1.vtx q := by
    intro t ht
    obtain ⟨i₀, hr⟩ := hr t ht
    refine ⟨i₀, fun i hi' => ?_⟩
    obtain ⟨Q', T', f', l', v'⟩ := hr i hi'
    refine ⟨Q' ++ sg w β y, sg w (y + ((j * n.1.p : Nat) : Int)) (5 * v) ++ T', ?_, ?_, ?_⟩
    · rw [f', sg_split w lo (by omega : y ≤ 5 * (v : Int)),
        sg_split w (by omega : y ≤ y + ((j * n.1.p : Nat) : Int)) hi, sg_eq_seg w y, pw]
      simp only [List.append_assoc]
    · have := length_sg w lo
      rw [List.length_append]; omega
    · rw [S.ev_append, ← mul_assoc, v', vt, mul_assoc, ← S.ev_append, ← sg_split w b0 lo]
  have hkp : (0 : Int) ≤ (j : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  have h3 := n.1.vtx_sg (by omega : q ≤ q + (j : Int) * n.1.p)
  rw [n.1.sg_phase ph j rfl] at h3
  have shows : ∃ j₀ : Nat, ∀ t, j₀ ≤ t → Line.Shows (C.ln X.1).back n.1 q j (z.1 t) := by
    refine ⟨j₀, fun t ht => ⟨ph, ?_⟩⟩
    obtain ⟨i₁, on₁⟩ := on t ht
    refine ⟨i₁, fun i hi' => ?_⟩
    obtain ⟨P, T, f, _, vP⟩ := on₁ i hi'
    refine ⟨P, T, f, ?_⟩
    have h4 := O.ev_pref (((C.ln X.1).back i)⁻¹ * z.1 t)
    have h5 : O.pref (((C.ln X.1).back i)⁻¹ * z.1 t) = _ := f
    rw [h5, S.ev_append, S.ev_append] at h4
    rw [h3, ← vP, mul_assoc, mul_assoc, ← mul_assoc (S.ev P), h4, mul_inv_left]
  obtain ⟨b1, b3⟩ := (n.run hX).of_shows dj shows
  refine ⟨b1, ?_, b3⟩
  obtain ⟨i₁, on₁⟩ := on j₀ (Nat.le_refl _)
  obtain ⟨P, T, f, l, vP⟩ := on₁ (i₁ + (n.run hX).i₁) (by omega)
  have hpref := (C.ln X.1).far_pref (i₁ + (n.run hX).i₁) (z.1 j₀)
  have mark : P ++ wpow n.1.V j ++ T = P ++ wpow n.1.V O.d ++ (wpow n.1.V (j - O.d) ++ T) := by
    have e : j = O.d + (j - O.d) := by omega
    conv => lhs; rw [e, wpow_add]
    simp only [List.append_assoc]
  rw [f, mark] at hpref
  obtain ⟨_, c2⟩ := (n.run hX).mark (i₁ + (n.run hX).i₁) q P _ (by omega) ph hpref (by
    rw [← vP]
    group)
  have c3 := (n.run hX).len_to (i := i₁ + (n.run hX).i₁) (by omega) b1
  rw [← c2] at c3
  omega

/-- The first visible lap of a line. -/
theorem first_lap {hX : C.line X.1} (n : C.Dir X.1) {q : Int} (ph : n.1.Phase q) (s : (n.run hX).s ≤ q) :
    ∃ i : Nat, (n.run hX).at q = (tree hX).a n + i * n.1.p := by
  obtain ⟨i, hi⟩ := (n.run hX).q_phase
  obtain ⟨j, hj⟩ := id ph
  have le : (n.run hX).q ≤ q := n.1.up_le_phase ph s
  have p := n.1.p_pos
  have : i ≤ j := by
    apply Int.le_of_not_gt
    intro lt
    have := Int.mul_le_mul_of_nonneg_right (by omega : j + 1 ≤ i) (by omega : (0 : Int) ≤ n.1.p)
    rw [Int.add_mul, Int.one_mul] at this
    omega
  refine ⟨(j - i).toNat, ?_⟩
  show (n.run hX).at q = (n.run hX).at (n.run hX).q + _
  unfold Line.Run.at
  rw [show (((j - i).toNat : Nat) : Int) = j - i by omega, Int.sub_mul]
  omega

/-- A maximal run whose first letter is visible, with the letter before it, starts a run of the tree. -/
theorem Spot.dir {z : C.Dest X.1} {o β : Int} (V : ClockSight X.2 z w v o β g) (d : O.d = 6) (full : C.Full)
    (sp : Spot R w v U k x s y) (vis : β ≤ x - 1) (hi : y ≤ 5 * v) :
    ∃ n : C.Dir X.1, n.1.V = U ∧ (tree X.2).a n = o + s ∧ (tree X.2).σ n = o + x ∧
      (∃ q, n.1.Phase q ∧ n.1.vtx q = g * S.ev (sg w 0 s) ∧ (n.run X.2).s ≤ q ∧ (n.run X.2).q = q) ∧
      (tree X.2).agree z ((tree X.2).e n) (o + s + ((k * U.length : Nat) : Int)) := by
  have b0 := V.lo
  have u0 := sp.pos
  have sz := sp.size
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k1 := Nat.mul_le_mul_right U.length (show 1 ≤ k by omega)
  rw [Nat.one_mul] at k1
  -- any line with this lap
  obtain ⟨V₁, a₁, cV, _, _⟩ := V.late.mark
  obtain ⟨n₀, q₀, hq₀, hV₀⟩ : ∃ (n₀ : Line O) (q₀ : Int), n₀.Phase q₀ ∧ n₀.V = U := by
    obtain ⟨j₀, hr⟩ := V.pin
    obtain ⟨i₀, hr⟩ := hr j₀ (Nat.le_refl _)
    obtain ⟨Q', T', f', _, _⟩ := hr i₀ (Nat.le_refl _)
    have hp := (C.ln X.1).far_pref i₀ (z.1 j₀)
    rw [f', sg_split w (by omega : β ≤ s) (by omega : s ≤ 5 * (v : Int)),
      sg_split w (by omega : s ≤ s + ((k * U.length : Nat) : Int)) (by omega), sg_eq_seg w s, sp.pow] at hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by omega)
    rw [wpow_add] at hp
    obtain ⟨Y, n, q, lY, way, hq, hV, hvtx⟩ := full U (Q' ++ sg w β s)
      (wpow U r ++ (sg w (s + (((6 + r) * U.length : Nat) : Int)) (5 * v) ++ T')) sp.cur
      (by rw [d]; simpa only [List.append_assoc] using hp) 1
    exact ⟨n, q, hq, hV⟩
  have hp₀ : n₀.p = U.length := by rw [← hV₀, n₀.length_V]
  have pw : seg w s (k * n₀.p) = wpow n₀.V k := by rw [hp₀, hV₀]; exact sp.pow
  have lap := (first_last97 (by omega : 0 < k) sp.pow).1
  have br : Break w n₀ q₀ s (x - 1) := by
    have lt : ∀ i : Int, 0 ≤ i → i < U.length → w (s + i) = n₀.lab (q₀ + i) := by
      intro i h1 h2
      have e : seg n₀.lab q₀ U.length = U := by
        have := n₀.sg_phase hq₀ 1 rfl
        rw [show wpow n₀.V 1 = n₀.V by simp [wpow], hV₀, show q₀ + ((1 : Nat) : Int) * n₀.p = q₀ + (U.length : Int) by rw [hp₀]; omega,
          sg_eq_seg] at this
        exact this
      exact seg_get (lap.trans e.symm) h1 h2
    have per := n₀.per
    refine ⟨by omega, ?_, ?_⟩
    · intro e
      apply sp.left
      rw [e, show x - 1 + (U.length : Int) = s + (x - 1 + U.length - s) by omega, lt _ (by omega) (by omega)]
      have := per (q₀ - (s - (x - 1)))
      rw [← this, hp₀]; congr 1; omega
    · intro i h1 h2
      rw [sp.per i (by omega) (by omega), show i + (U.length : Int) = s + (i + U.length - s) by omega, lt _ (by omega) (by omega)]
      have := per (q₀ - (s - i))
      rw [← this, hp₀]; congr 1; omega
  obtain ⟨n, q, hV, ph, h1, h2, h3, h4, h5, _⟩ := V.place full (by rw [hV₀]; exact sp.cur) hq₀ (k := k) (by omega)
    (by rw [hp₀]; omega) pw br vis
  have hV' : n.1.V = U := hV.trans hV₀
  have hp : n.1.p = U.length := by rw [← hV', n.1.length_V]
  have hq : (n.run X.2).q = q := by
    have c1 : (n.run X.2).q ≤ q := n.1.up_le_phase ph h1
    have c2 := (n.run X.2).q_ge
    obtain ⟨i, hi⟩ := first_lap (hX := X.2) n ph h1
    have : i = 0 := by
      apply Classical.byContradiction
      intro ne
      have m := Nat.mul_le_mul_right n.1.p (show 1 ≤ i by omega)
      have : (tree X.2).a n = (n.run X.2).at (n.run X.2).q := rfl
      unfold Line.Run.at at *
      rw [← Int.natCast_mul] at hi
      omega
    rw [this] at hi
    have : (tree X.2).a n = (n.run X.2).at (n.run X.2).q := rfl
    unfold Line.Run.at at *
    omega
  refine ⟨n, hV', ?_, ?_, ⟨q, ph, h3, h1, hq⟩, ?_⟩
  · show (n.run X.2).at (n.run X.2).q = _
    rw [hq, h2]
  · show (n.run X.2).σ = _
    rw [h5]; omega
  · have : (n.run X.2).at (q + k * n.1.p) = o + s + ((k * U.length : Nat) : Int) := by
      rw [hp]; unfold Line.Run.at at *; rw [Int.natCast_mul]; omega
    show Line.Agree _ _ _ _
    rw [← this]; exact h4

end Paths.Scene.Measure

namespace Paths.Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {ℓ n : Line O}

/-- The other end does not follow the run of a different line for seven laps. -/
theorem Run.miss (ρ : Run ℓ n) {D : Int} (hD : Dep ℓ n.rev.back D) (off : D < ρ.at ρ.q + O.d * n.p)
    {q₀ : Int} (ph : n.Phase q₀) (hs : ρ.s ≤ q₀) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ l₀ : Nat, ∀ l, l₀ ≤ l →
      ¬ ((ρ.U i ++ sg n.lab ρ.s q₀) ++ wpow n.V O.d <+: ℓ.far i (ℓ.rev.back l)) := by
  obtain ⟨j₀, hr⟩ := hD
  obtain ⟨m, hm⟩ := id ph
  let j := j₀ + ρ.j₁ + (m + O.d).toNat
  obtain ⟨Rj, ray⟩ := hr j (by omega)
  obtain ⟨i₀, rd⟩ := ray.reads
  have qq : ρ.q ≤ q₀ := n.up_le_phase ph hs
  have np := n.p_pos
  refine ⟨i₀ + ρ.i₁, fun i hi => ⟨O.d + (D + 1).toNat, fun l hl => ?_⟩⟩
  rintro ⟨rest, e⟩
  obtain ⟨l1, f1⟩ := rd i (by omega)
  obtain ⟨l2, f2⟩ := ρ.word i j (by omega) (by omega)
  obtain ⟨l3, f3⟩ := ℓ.far_end (i := i) (l := l) (by omega)
  have far : q₀ + O.d * n.p ≤ -n.pos j := by
    unfold pos
    rw [hm, ← Int.add_mul, Int.neg_neg]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have dn : (0 : Int) ≤ O.d * n.p := Int.mul_nonneg (by omega) (by omega)
  have pl := ℓ.pos_le l
  -- the common front
  have front : (ρ.U i ++ sg n.lab ρ.s q₀) ++ wpow n.V O.d ++ (sg n.lab (q₀ + O.d * n.p) (-n.pos j) ++ n.Z) =
      (ℓ.W ++ sg ℓ.lab (ℓ.pos i) D) ++ Rj := by
    rw [← f1, f2, sg_split n.lab (by omega : ρ.s ≤ q₀) (by omega : q₀ ≤ -n.pos j),
      sg_split n.lab (by omega : q₀ ≤ q₀ + O.d * n.p) far, n.sg_mark ph]
    simp only [List.append_assoc]
  have len1 := ρ.len i (by omega)
  have len2 := length_sg n.lab hs
  have len3 := length_sg ℓ.lab l1
  have size : (ℓ.W ++ sg ℓ.lab (ℓ.pos i) D).length < ((ρ.U i ++ sg n.lab ρ.s q₀) ++ wpow n.V O.d).length := by
    rw [List.length_append, List.length_append, List.length_append, length_wpow, n.length_V]
    have : ((O.d * n.p : Nat) : Int) = O.d * n.p := Int.natCast_mul _ _
    unfold Run.at at off
    omega
  obtain ⟨M, h1, h2⟩ := prefix_cut front.symm (Nat.le_of_lt size)
  cases M with
  | nil => rw [h1, List.append_nil] at size; omega
  | cons y M =>
    apply ray.stop y _ h2
    have g : (ℓ.W ++ sg ℓ.lab (ℓ.pos i) D) ++ (sg ℓ.lab D (D + 1) ++ (sg ℓ.lab (D + 1) (-ℓ.pos l) ++ ℓ.Z)) =
        (ℓ.W ++ sg ℓ.lab (ℓ.pos i) D) ++ (y :: (M ++ rest)) := by
      have := f3
      rw [← e, h1, sg_split ℓ.lab l1 (by omega : D ≤ -ℓ.pos l),
        sg_split ℓ.lab (by omega : D ≤ D + 1) (by omega : D + 1 ≤ -ℓ.pos l)] at this
      simp only [List.append_assoc, List.cons_append] at this ⊢
      exact this.symm
    have g := List.append_cancel_left g
    have one : sg ℓ.lab D (D + 1) = [ℓ.lab D] := by
      have := sg_eq_seg ℓ.lab D 1
      rw [show D + ((1 : Nat) : Int) = D + 1 by omega] at this
      rw [this]; rfl
    rw [one] at g
    exact (List.cons.inj g).1.symm

end Paths.Line

namespace Paths.Scene.Measure
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int} {g : G} {β : Nat}

/-- The words in front of the display have the length given by its position. -/
theorem View.length (L : Late R w v) {o : Int} (V : ClockSight X.2 (address X b) w v o β g)
    (vw : View (C.ln X.1) g w β (6 * v) D (C.pt b.1)) (hβ : β ≤ 2 * v) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ E, (C.ln X.1).back i * S.ev E = g * S.ev (seg w 0 β) ∧
      (C.ln X.1).far i (C.pt b.1) = E ++ (seg w β (6 * v - β) ++ D) ∧
      (E.length : Int) = (C.ln X.1).W.length + (o + β - (C.ln X.1).pos i) := by
  obtain ⟨j₀, pin⟩ := V.pin
  obtain ⟨i₁, pin⟩ := pin j₀ (Nat.le_refl _)
  obtain ⟨i₀, h⟩ := vw
  refine ⟨i₀ + i₁, fun i hi => ?_⟩
  obtain ⟨E, e, f⟩ := h i (by omega)
  obtain ⟨Q, T, q, l, e2⟩ := pin i (by omega)
  have ff : (C.ln X.1).far i (C.pt b.1) = Q ++ sg w β (5 * v) ++ T := q
  refine ⟨E, e, f, ?_⟩
  have cut : seg w β (6 * v - β) = sg w β (5 * v) ++ seg w ((5 * v : Nat) : Int) (1 * v) := by
    rw [show 6 * v - β = (5 * v - β) + 1 * v by omega, seg_add]
    congr 1
    · rw [← sg_eq_seg]; congr 1; omega
    · congr 1; omega
  have fE : (C.ln X.1).far i (C.pt b.1) = E ++ sg w β (5 * v) ++ (seg w ((5 * v : Nat) : Int) (1 * v) ++ D) := by
    rw [f, cut]; simp only [List.append_assoc]
  have e0 : (C.ln X.1).back i * S.ev E = g * S.ev (sg w 0 β) := by
    rw [e, ← sg_eq_seg, Int.zero_add]
  have sh := L.share (by omega) (by omega) (by omega) (by omega) ff e2 fE e0
  rw [fE] at sh
  simp only [List.append_assoc] at sh
  have := List.append_cancel_right (as := E) (cs := Q) (bs := sg w β (5 * v) ++ (seg w ((5 * v : Nat) : Int) (1 * v) ++ D)) (by simpa only [List.append_assoc] using sh)
  rw [this]; exact l

/-- If the deciding end follows a line for `N ≥ 16` laps, then from lap 11 of them on it sees the same
later laps as the other end. -/
theorem share (fr : Framed O) (d : O.d = 6) (L : Late R w v)
    (near : View (C.ln X.1).rev g w 0 (6 * v) D (C.pt b.1))
    (vw : View (C.ln X.1) g w β (6 * v) D (C.pt b.1)) (hβ : β ≤ 2 * v)
    {o : Int} (V : ClockSight X.2 (address X b) w v o β g) (n : C.Dir X.1) {q₀ : Int} {N : Nat} (hN : 16 ≤ N)
    (ph : n.1.Phase q₀) (hs : (n.run X.2).s ≤ q₀)
    (ag : Line.Agree (C.ln X.1) (address X b).1 n.e.1 ((n.run X.2).at (q₀ + N * n.1.p)))
    {r : Nat} (r7 : r ≤ 6 * v) (hr : (n.run X.2).at (q₀ + ((10 * n.1.p : Nat) : Int)) ≤ o + r) :
    View (C.ln X.1) g w r (6 * v) D (C.pt b.1) := by
  have hde : O.d = O.e + 1 := rfl
  have np := n.1.p_pos
  have hDe : Dep (C.ln X.1) n.1.rev.back ((tree X.2).D n.e) := (n.e.dep X.2).choose_spec
  obtain ⟨i₀, mis⟩ := (n.run X.2).miss hDe ((tree X.2).off n) ph hs
  have Np : (0 : Int) ≤ (N : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  have hq0 : (n.run X.2).s ≤ q₀ + N * n.1.p := by omega
  obtain ⟨j₀, rd⟩ := (n.run X.2).read hq0 ag (Int.le_refl _)
  obtain ⟨i₁, rd⟩ := rd j₀ (Nat.le_refl _)
  obtain ⟨i₂, len⟩ := vw.length L V hβ
  refine ⟨i₀ + i₁ + i₂ + (n.run X.2).i₁, fun i hi => ?_⟩
  obtain ⟨T, f⟩ := rd i (by omega)
  obtain ⟨E, eE, fE, lE⟩ := len i (by omega)
  have f : (C.ln X.1).far i (C.pt b.1) = (n.run X.2).U i ++ sg n.1.lab (n.run X.2).s (q₀ + N * n.1.p) ++ T := f
  have l1 := (n.run X.2).len_to (i := i) (by omega) hs
  have wN : sg n.1.lab (n.run X.2).s (q₀ + N * n.1.p) = sg n.1.lab (n.run X.2).s q₀ ++ wpow n.1.V N := by
    rw [sg_split n.1.lab hs (by omega : q₀ ≤ q₀ + N * n.1.p), n.1.sg_phase ph N rfl]
  have word : O.pref (((C.ln X.1).back i)⁻¹ * C.pt b.1) =
      ((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s q₀) ++ (wpow n.1.V N ++ T) := by
    have : O.pref (((C.ln X.1).back i)⁻¹ * C.pt b.1) = _ := f
    rw [this, wN]; simp only [List.append_assoc]
  have src : n.1.vtx q₀ = (C.ln X.1).back i * S.ev ((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s q₀) :=
    ((n.run X.2).src_at (i := i) (by omega) hs).symm
  let F : Tile O ((C.ln X.1).back i) (C.pt b.1) := ⟨n.1, q₀, N, _, T, ph, word, src⟩
  obtain ⟨l₀, mis⟩ := mis i (by omega)
  obtain ⟨l₁, near⟩ := near
  obtain ⟨E', eE', fE'⟩ := near (l₀ + l₁) (by omega)
  have room : 6 + (N - 10) + O.e ≤ F.k + 1 := by show 6 + (N - 10) + O.e ≤ N + 1; omega
  have rear := (F.split fr (i := 6) (j := N - 10) (by decide) (by omega) room ((C.ln X.1).rev.back (l₀ + l₁))).resolve_left (by
    intro x
    apply mis (l₀ + l₁) (by omega)
    rw [d]; exact x)
  have fE' : O.pref (((C.ln X.1).rev.back (l₀ + l₁))⁻¹ * C.pt b.1) = E' ++ (seg w 0 (6 * v) ++ D) := fE'
  have rear : wpow n.1.V (N - 10) ++ T <:+ E' ++ (seg w 0 (6 * v) ++ D) := by rw [← fE']; exact rear
  -- the later laps from `r` on end both paths
  have tail : seg w r (6 * v - r) ++ D <:+ E' ++ (seg w 0 (6 * v) ++ D) := by
    refine ⟨E' ++ seg w 0 r, ?_⟩
    have : seg w 0 (6 * v) = seg w 0 r ++ seg w r (6 * v - r) := by
      conv => lhs; rw [show 6 * v = r + (6 * v - r) by omega]
      rw [seg_add, Int.zero_add]
    rw [this]; simp only [List.append_assoc]
  have lens := congrArg List.length (word.symm.trans fE)
  have e12 : wpow n.1.V N = wpow n.1.V 10 ++ wpow n.1.V (N - 10) := by rw [← wpow_add]; congr 1; omega
  have le : (seg w r (6 * v - r) ++ D).length ≤ (wpow n.1.V (N - 10) ++ T).length := by
    rw [e12] at lens
    simp only [List.length_append, length_seg, length_wpow, n.1.length_V] at lens l1 ⊢
    unfold Line.Run.at at hr l1
    omega
  obtain ⟨M, hM⟩ := after_take97 tail rear le
  refine ⟨((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s q₀) ++ wpow n.1.V 10 ++ M, ?_, ?_⟩
  · have h1 := O.ev_pref (((C.ln X.1).back i)⁻¹ * C.pt b.1)
    have h2 := O.ev_pref (((C.ln X.1).rev.back (l₀ + l₁))⁻¹ * C.pt b.1)
    have w1 : O.pref (((C.ln X.1).back i)⁻¹ * C.pt b.1) =
        (((n.run X.2).U i ++ sg n.1.lab (n.run X.2).s q₀) ++ wpow n.1.V 10 ++ M) ++ (seg w r (6 * v - r) ++ D) := by
      rw [word, e12]
      simp only [List.append_assoc]
      rw [← hM]
    have w2 : O.pref (((C.ln X.1).rev.back (l₀ + l₁))⁻¹ * C.pt b.1) = (E' ++ seg w 0 r) ++ (seg w r (6 * v - r) ++ D) := by
      rw [fE']
      conv => lhs; rw [show 6 * v = r + (6 * v - r) by omega]
      rw [seg_add, Int.zero_add]; simp only [List.append_assoc]
    rw [w1, S.ev_append] at h1
    rw [w2, S.ev_append, S.ev_append] at h2
    have eg : (C.ln X.1).rev.back (l₀ + l₁) * S.ev E' = g := by
      rw [eE']; show g * S.ev ([] : List A) = g; rw [S.ev_nil, mul_one]
    apply mul_right_cancel (b := S.ev (seg w r (6 * v - r) ++ D))
    rw [mul_assoc, h1, mul_inv_left, ← eg]
    rw [mul_assoc] at h2
    rw [mul_assoc, mul_assoc, h2, mul_inv_left]
  · show O.pref (((C.ln X.1).back i)⁻¹ * C.pt b.1) = _
    rw [word, e12]
    simp only [List.append_assoc]
    rw [← hM]

/-- Sights of one path have one position. -/
theorem same_place (L : Late R w v) {β' : Nat} {o o' : Int} (V : ClockSight X.2 (address X b) w v o β g)
    (V' : ClockSight X.2 (address X b) w v o' β' g) (vw : View (C.ln X.1) g w β (6 * v) D (C.pt b.1))
    (vw' : View (C.ln X.1) g w β' (6 * v) D (C.pt b.1)) (h : β ≤ 2 * v) (h' : β' ≤ 2 * v) : o = o' := by
  obtain ⟨i₀, r⟩ := vw.length L V h
  obtain ⟨i₁, r'⟩ := vw'.length L V' h'
  obtain ⟨E, _, f, l⟩ := r (i₀ + i₁) (by omega)
  obtain ⟨E', _, f', l'⟩ := r' (i₀ + i₁) (by omega)
  have := congrArg List.length (f.symm.trans f')
  simp only [List.length_append, length_seg] at this
  omega

end Paths.Scene.Measure
