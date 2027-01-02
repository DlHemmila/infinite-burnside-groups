import InfiniteBurnside.Odd.Frame.RootTranslate

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# The shift of a display in the real groups, part two

The path to `z` shows the `v`-periodic word `w` from `β` to `5 v`; position `0` of `w` has the
coordinate `o` and the vertex `g`.

`Break w n q y c`: the word `w` follows the line `n` between `c` and `y`, and leaves it at `c`.
`place`: a power of a current lap in the display, with such a break before it, lies on a
line other than `X`, and the run on this line starts right after the break.
-/

namespace Paths.Scene

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {w : Int → A} {v : Nat}

/-- The display, read from the vertex `g`, is visible from `β` on. -/
structure ClockSight (hX : C.line X) (z : C.Dest X) (w : Int → A) (v : Nat) (o β : Int) (g : G) :
    Prop where
  late : Late R w v
  lo : 0 ≤ β
  hi : β ≤ 2 * v
  pin : Pinned hX z w v o β g

/-- The word `w` follows `n` between `c` and `y`, where `y` is at the place `q` of `n`,
and does not follow it at `c`. -/
structure Break (w : Int → A) (n : Line O) (q y c : Int) : Prop where
  lt : c < y
  miss : w c ≠ n.lab (q - (y - c))
  hit : ∀ x, c < x → x < y → w x = n.lab (q - (y - x))

variable {hX : C.line X} {z : C.Dest X} {o β : Int} {g : G}

namespace ClockSight

/-- Letters and vertices of a run inside the display. -/
theorem read (V : ClockSight hX z w v o β g) (n : C.Dir X) {x : Int} (hx : (n.run hX).s ≤ x)
    (h : Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at x)) (hE : (n.run hX).at x ≤ o + 5 * v)
    (hB : o + β ≤ (n.run hX).at x) :
    n.1.vtx x = g * S.ev (sg w 0 ((n.run hX).at x - o)) ∧
    (∀ u, (n.run hX).s ≤ u → u < x → o + β ≤ (n.run hX).at u →
      n.1.lab u = w ((n.run hX).at u - o)) ∧
    (o + β < (n.run hX).σ → n.1.lab ((n.run hX).s - 1) ≠ w ((n.run hX).σ - 1 - o)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = n.run hX := ⟨_, rfl⟩
  rw [← hρ] at hx h hE hB ⊢
  have b0 := V.lo
  have b2 := V.hi
  obtain ⟨j₀, hr⟩ := ρ.read hx h (Int.le_refl _)
  obtain ⟨j₁, hq⟩ := V.pin
  obtain ⟨i₀, hr⟩ := hr (j₀ + j₁) (by omega)
  obtain ⟨i₁, hq⟩ := hq (j₀ + j₁) (by omega)
  let i := i₀ + i₁ + ρ.i₁
  obtain ⟨T, f⟩ := hr i (by omega)
  obtain ⟨Q', T', f', l', v'⟩ := hq i (by omega)
  have l := ρ.len i (by omega)
  have lx := ρ.len_to (i := i) (by omega) hx
  have e := f.symm.trans f'
  have dx := length_sg n.1.lab hx
  refine ⟨?_, ?_, ?_⟩
  · -- the vertex
    have hy : β ≤ ρ.at x - o := by omega
    rw [sg_split w hy (by omega : ρ.at x - o ≤ 5 * (v : Int))] at e
    have e2 : (ρ.U i ++ sg n.1.lab ρ.s x) ++ T =
        (Q' ++ sg w β (ρ.at x - o)) ++ (sg w (ρ.at x - o) (5 * v) ++ T') := by
      rw [e]; simp only [List.append_assoc]
    have ly := length_sg w hy
    have e3 := (List.append_inj e2 (by
      rw [List.length_append (as := Q')]; omega)).1
    rw [← ρ.src_at (i := i) (by omega) hx, e3, S.ev_append, ← mul_assoc, v', mul_assoc,
      ← S.ev_append, ← sg_split w b0 hy]
  · intro u h1 h2 h3
    have m := mid (u₁ := u) (u₂ := ρ.at u - o) (k := 1) e h1 (by omega) (by omega)
      (by unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)
    have := seg_get m (x := 0) (Int.le_refl _) (by omega)
    simpa only [Int.add_zero] using this
  · intro hs
    obtain ⟨L, x0, hl, hne⟩ := ρ.last i (by omega)
    rw [hl, List.length_append, List.length_singleton] at l
    have g1 : L ++ sg (fun _ => x0) 0 1 ++ (sg n.1.lab ρ.s x ++ T) = Q' ++ sg w β (5 * v) ++ T' := by
      rw [← e, hl]
      simp only [List.append_assoc]
      rfl
    have g2 := mid (u₁ := 0) (u₂ := ρ.σ - 1 - o) (k := 1) g1 (Int.le_refl _) (by omega)
      (by omega) (by unfold Line.Run.at at *; omega) (by omega)
    have := seg_get g2 (x := 0) (Int.le_refl _) (by omega)
    rw [Int.add_zero] at this
    rw [← this]
    exact Ne.symm hne

/-- The break before the run of a visible line. -/
theorem break_of (V : ClockSight hX z w v o β g) (n : C.Dir X) (hs : o + β < (n.run hX).σ)
    (h : Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at (n.run hX).q))
    (hE : (n.run hX).at (n.run hX).q ≤ o + 5 * v) :
    Break w n.1 (n.run hX).q ((n.run hX).at (n.run hX).q - o) ((n.run hX).σ - 1 - o) := by
  have hq := (n.run hX).q_ge
  have hat : (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by unfold Line.Run.at; omega
  obtain ⟨_, r, m⟩ := V.read n hq h hE (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · have := Ne.symm (m hs)
    rwa [show (n.run hX).q - ((n.run hX).at (n.run hX).q - o - ((n.run hX).σ - 1 - o)) =
      (n.run hX).s - 1 by unfold Line.Run.at; omega]
  · intro x h1 h2
    have := r ((n.run hX).q - ((n.run hX).at (n.run hX).q - o - x))
      (by unfold Line.Run.at at *; omega) (by omega) (by unfold Line.Run.at at *; omega)
    rw [this]
    congr 1
    unfold Line.Run.at; omega

/-- With a break before the place `q`, the run starts right after the break. -/
theorem start_of (V : ClockSight hX z w v o β g) (n : C.Dir X) {q y c : Int}
    (hs : (n.run hX).s ≤ q) (hat : (n.run hX).at q = o + y)
    (h : Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at q)) (hE : y ≤ 5 * v)
    (b : Break w n.1 q y c) (hc : β ≤ c) : (n.run hX).σ = o + c + 1 := by
  have lt := b.lt
  obtain ⟨_, r, m⟩ := V.read n hs h (by omega) (by omega)
  apply Int.le_antisymm
  · apply Int.not_lt.mp
    intro hlt
    have m := m (by omega)
    apply m
    rw [b.hit ((n.run hX).σ - 1 - o) (by omega) (by unfold Line.Run.at at hat; omega)]
    congr 1
    unfold Line.Run.at at hat; omega
  · apply Int.not_lt.mp
    intro hlt
    apply b.miss
    have := r (q - (y - c)) (by unfold Line.Run.at at hat; omega) (by omega)
      (by unfold Line.Run.at at *; omega)
    rw [this]
    congr 1
    unfold Line.Run.at at *; omega

/-- A power in the display with a break before it lies on a line other than `X`. -/
theorem place (V : ClockSight hX z w v o β g) (full : C.Full) {n₀ : Line O} (hU : R.Cur n₀.V)
    {q₀ y c : Int} (hq₀ : n₀.Phase q₀) {k : Nat} (hk : O.d ≤ k)
    (h2 : y + ((k * n₀.p : Nat) : Int) ≤ 5 * v)
    (hw : seg w y (k * n₀.p) = wpow n₀.V k) (b : Break w n₀ q₀ y c) (hc : β ≤ c) :
    ∃ (n : C.Dir X) (q : Int), n.1.V = n₀.V ∧ n.1.Phase q ∧ (n.run hX).s ≤ q ∧
      (n.run hX).at q = o + y ∧ n.1.vtx q = g * S.ev (sg w 0 y) ∧
      Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at (q + k * n.1.p)) ∧
      (n.run hX).σ = o + c + 1 ∧ Break w n.1 q y c := by
  have lt := b.lt
  have b0 := V.lo
  have b2 := V.hi
  obtain ⟨U, eU⟩ : ∃ U, U = n₀.V := ⟨_, rfl⟩
  have lU : U.length = n₀.p := by rw [eU, n₀.length_V]
  rw [← eU] at hU hw ⊢
  rw [← lU] at h2 hw
  obtain ⟨j₀, hr⟩ := V.pin
  obtain ⟨u, hu⟩ : ∃ u, u = g * S.ev (sg w 0 y) := ⟨_, rfl⟩
  have on : ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P T,
      (C.ln X).far i (z.1 j) = P ++ wpow U k ++ T ∧
        (P.length : Int) = (C.ln X).W.length + (o + y - (C.ln X).pos i) ∧
        (C.ln X).back i * S.ev P = u ∧
        ∃ P₁, P = P₁ ++ sg w c y ∧
          (P₁.length : Int) = (C.ln X).W.length + (o + c - (C.ln X).pos i) := by
    intro j hj
    obtain ⟨i₀, hr⟩ := hr j hj
    refine ⟨i₀, fun i hi => ?_⟩
    obtain ⟨Q', T', f', l', v'⟩ := hr i hi
    refine ⟨Q' ++ sg w β y, sg w (y + ((k * U.length : Nat) : Int)) (5 * v) ++ T', ?_, ?_, ?_,
      Q' ++ sg w β c, ?_, ?_⟩
    · rw [f', sg_split w (by omega : β ≤ y) (by omega : y ≤ 5 * (v : Int)),
        sg_split w (by omega : y ≤ y + ((k * U.length : Nat) : Int)) h2, sg_eq_seg w y, hw]
      simp only [List.append_assoc]
    · have := length_sg w (by omega : β ≤ y)
      rw [List.length_append]; omega
    · rw [S.ev_append, ← mul_assoc, v', hu, mul_assoc, ← S.ev_append,
        ← sg_split w b0 (by omega : β ≤ y)]
    · rw [sg_split w hc (by omega : c ≤ y), List.append_assoc]
    · have := length_sg w hc
      rw [List.length_append]; omega
  have mark : ∀ {P T : List A}, P ++ wpow U k ++ T = P ++ wpow U O.d ++ (wpow U (k - O.d) ++ T) := by
    intro P T
    have e : k = O.d + (k - O.d) := by omega
    conv => lhs; rw [e, wpow_add]
    simp only [List.append_assoc]
  obtain ⟨i₀, on₀⟩ := on j₀ (Nat.le_refl _)
  obtain ⟨P₀, T₀, f₀, l₀, v₀, _⟩ := on₀ i₀ (Nat.le_refl _)
  have hp₀ := (C.ln X).far_pref i₀ (z.1 j₀)
  rw [f₀, mark] at hp₀
  obtain ⟨Y, n, q, lY, way, hq, hV, hvtx⟩ := full U P₀ _ hU hp₀ u
  have hlen : U.length = n.p := by rw [← hV, n.length_V]
  have hV0 : n.V = n₀.V := hV.trans eU
  -- the break, read on the new line
  have bn : Break w n q y c := by
    have sw : ∀ x, n.lab (q - x) = n₀.lab (q₀ - x) := by
      intro x
      rw [Int.sub_eq_add_neg, n.lab_phase hq, Line.lab_eq hV0, Int.sub_eq_add_neg, n₀.lab_phase hq₀]
    exact ⟨lt, by rw [sw]; exact b.miss, fun x h1 h2 => by rw [sw]; exact b.hit x h1 h2⟩
  -- the line is not `X`
  have hYX : Y ≠ X := by
    intro hY
    subst hY
    obtain ⟨e, he⟩ := z.dep hX
    obtain ⟨j₁, he'⟩ := id he
    obtain ⟨Re, hRe⟩ := he' (j₀ + j₁) (by omega)
    obtain ⟨i₁, on₁⟩ := on (j₀ + j₁) (by omega)
    obtain ⟨i, hi, li, fi⟩ := hRe.at (i₁ + (O.d * (C.ln Y).p + (-e).toNat + (-(o + c)).toNat))
    obtain ⟨P, T, f, l, vP, P₁, eP, lP⟩ := on₁ i (by omega)
    have hpref := (C.ln Y).far_pref i (z.1 (j₀ + j₁))
    have f2 := f.trans mark
    have hsrc : n.vtx q * (S.ev P)⁻¹ = (C.ln Y).back i := by
      rw [hvtx, ← vP]
      group
    rcases way with hn | hn
    · subst hn
      rw [f2, ← hV] at hpref
      have hend : (C.ln Y).vtx (q + O.d * (C.ln Y).p) * S.ev (wpow (C.ln Y).V (k - O.d) ++ T) =
          z.1 (j₀ + j₁) := by
        have h3 := (C.ln Y).vtx_sg (by
          have := (C.ln Y).dp_ge
          omega : q ≤ q + O.d * (C.ln Y).p)
        rw [(C.ln Y).sg_mark hq] at h3
        have h4 := O.ev_pref (((C.ln Y).back i)⁻¹ * z.1 (j₀ + j₁))
        have h5 : O.pref (((C.ln Y).back i)⁻¹ * z.1 (j₀ + j₁)) = _ := f2
        rw [h5, ← hV, S.ev_append, S.ev_append] at h4
        rw [h3, hvtx, ← vP, mul_assoc, mul_assoc, ← mul_assoc (S.ev P), h4, mul_inv_left]
      obtain ⟨a1, a2⟩ := hRe.of_mark hpref hq hend
      have a3 := congrArg List.length (f2.symm.trans fi)
      rw [← hV, a2] at a3
      simp only [List.length_append, length_wpow, (C.ln Y).length_V] at a3
      have a4 := length_sg (C.ln Y).lab a1
      have a5 := length_sg (C.ln Y).lab li
      have a6 : ((O.d * (C.ln Y).p : Nat) : Int) = O.d * (C.ln Y).p := Int.natCast_mul _ _
      have qe : q = o + y := by omega
      have pi := (C.ln Y).pos_le i
      have dp := (C.ln Y).dp_ge
      -- the letter at the break lies on `X`
      have e1 : (C.ln Y).W ++ sg (C.ln Y).lab ((C.ln Y).pos i) e ++ Re =
          P₁ ++ sg w c y ++ (wpow U k ++ T) := by
        rw [← fi, f, eP]; simp only [List.append_assoc]
      have m := mid (u₁ := o + c) (u₂ := c) (k := 1) e1 (by omega) (by omega) (Int.le_refl _)
        (by omega) (by omega)
      have m := seg_get m (x := 0) (Int.le_refl _) (by omega)
      rw [Int.add_zero, Int.add_zero] at m
      apply bn.miss
      rw [← m, qe]
      congr 1
      omega
    · have hr1 : n.rev = C.ln Y := by rw [hn, Line.rev_rev]
      have hpi := (C.ln Y).pos_le i
      have hle : (C.ln Y).pos i + O.d * (C.ln Y).p ≤ e := by
        have a6 : ((O.d * (C.ln Y).p : Nat) : Int) = O.d * (C.ln Y).p := Int.natCast_mul _ _
        omega
      have w1 : (C.ln Y).far i (z.1 (j₀ + j₁)) = (C.ln Y).W ++ wpow (C.ln Y).V O.d ++
          (sg (C.ln Y).lab ((C.ln Y).pos i + O.d * (C.ln Y).p) e ++ Re) := by
        have := (C.ln Y).dp_ge
        rw [fi, sg_split (C.ln Y).lab
          (by omega : (C.ln Y).pos i ≤ (C.ln Y).pos i + O.d * (C.ln Y).p) hle,
          (C.ln Y).sg_mark ((C.ln Y).phase_pos i)]
        simp only [List.append_assoc]
      rw [w1] at hpref
      have hVr : U = S.winv (C.ln Y).V := by rw [← hV, hn, Line.rev_V]
      obtain ⟨q', hq'⟩ : ∃ q', q' = -q := ⟨_, rfl⟩
      have hvq : (C.ln Y).vtx q' = n.vtx q := by rw [← hr1, n.rev_vtx, hq', Int.neg_neg]
      have hph : (C.ln Y).Phase q' := by
        have := n.rev_phase hq
        rw [hr1] at this
        rw [hq']
        exact this
      refine Line.no_opposite (a := (C.ln Y).back i) (P₂ := P) (T₂ := wpow U (k - O.d) ++ T)
        hpref ((w1.symm.trans f2).trans (by rw [← hVr])) ((C.ln Y).phase_pos i) hph rfl ?_
      rw [hvq]
      exact hsrc
  obtain ⟨N, hN⟩ : ∃ N : C.Dir X, N.1 = n := ⟨⟨n, Y, lY, hYX, way⟩, rfl⟩
  subst hN
  have shows : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → Line.Shows (C.ln X).back N.1 q k (z.1 j) := by
    refine ⟨j₀, fun j hj => ⟨hq, ?_⟩⟩
    obtain ⟨i₁, on₁⟩ := on j hj
    refine ⟨i₁, fun i hi => ?_⟩
    obtain ⟨P, T, f, _, vP, _⟩ := on₁ i hi
    refine ⟨P, T, by rw [hV]; exact f, ?_⟩
    have hkp : (0 : Int) ≤ (k : Int) * N.1.p := Int.mul_nonneg (by omega) (by omega)
    have h3 := N.1.vtx_sg (by omega : q ≤ q + (k : Int) * N.1.p)
    rw [N.1.sg_phase hq k rfl] at h3
    have h4 := O.ev_pref (((C.ln X).back i)⁻¹ * z.1 j)
    have h5 : O.pref (((C.ln X).back i)⁻¹ * z.1 j) = _ := f
    rw [h5, S.ev_append, S.ev_append] at h4
    rw [h3, hvtx, hV, ← vP, mul_assoc, mul_assoc, ← mul_assoc (S.ev P), h4, mul_inv_left]
  obtain ⟨b1, b3⟩ := (N.run hX).of_shows hk shows
  -- the coordinate
  have hat : (N.run hX).at q = o + y := by
    obtain ⟨i₁, on₁⟩ := on j₀ (Nat.le_refl _)
    obtain ⟨P, T, f, l, vP, _⟩ := on₁ (i₁ + (N.run hX).i₁) (by omega)
    have hpref := (C.ln X).far_pref (i₁ + (N.run hX).i₁) (z.1 j₀)
    rw [f, mark, ← hV] at hpref
    obtain ⟨_, c2⟩ := (N.run hX).mark (i₁ + (N.run hX).i₁) q P _ (by omega) hq hpref (by
      rw [hvtx, ← vP]
      group)
    have c3 := (N.run hX).len_to (i := i₁ + (N.run hX).i₁) (by omega) b1
    rw [← c2] at c3
    omega
  have hkp : (0 : Int) ≤ (k : Int) * N.1.p := Int.mul_nonneg (by omega) (by omega)
  have short : Line.Agree (C.ln X) z.1 N.e.1 ((N.run hX).at q) :=
    b3.mono (by unfold Line.Run.at; omega)
  have kk : (0 : Int) ≤ ((k * U.length : Nat) : Int) := by omega
  exact ⟨N, q, hV, hq, b1, hat, by rw [hvtx, hu], b3,
    V.start_of N b1 hat short (by omega) bn hc, bn⟩

end ClockSight
end Paths.Scene
