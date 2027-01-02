import InfiniteBurnside.Odd.Gates.LineD

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# Translation by one lap of a later line

`moved`, `shift` and `twin`: a line of which the display shows `K` laps has a translate, and the gates that
separate two consecutive lines stay the same. Here `K` is any number of at least `d` laps.
-/

namespace Paths.LapD
open Scene
open Words (Per)
open Scene.ClockSight

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {w : Int → A} {v : Nat}
  {hX : C.line X} {z : C.Dest X} {o β : Int} {g : G}

/-- A visible line has a translate, as long as the translate is visible too. -/
theorem moved (V : ClockSight hX z w v o β g) {K : Nat} (hK : O.d ≤ K) (full : C.Full) (n : C.Dir X) (m : Int)
    (hs : o + β < (n.run hX).σ) (hs' : o + β < (n.run hX).σ + m * v)
    (h : Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at ((n.run hX).q + (K : Int) * n.1.p)))
    (hE : (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) ≤ o + 5 * v)
    (hE' : (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) + m * v ≤ o + 5 * v) :
    ∃ n' : C.Dir X, n'.1.V = n.1.V ∧ (n'.run hX).σ = (n.run hX).σ + m * v ∧
      (n'.run hX).at (n'.run hX).q = (n.run hX).at (n.run hX).q + m * v ∧
      n'.1.vtx (n'.run hX).q = g * S.ev (sg w 0 ((n.run hX).at (n.run hX).q + m * v - o)) ∧
      Line.Agree (C.ln X) z.1 n'.e.1
        ((n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) + m * v) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = n.run hX := ⟨_, rfl⟩
  have hq := (n.run hX).q_ge
  have kp : (0 : Int) ≤ (K : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  have ek : ((K * n.1.p : Nat) : Int) = (K : Int) * n.1.p :=
    Int.natCast_mul _ _
  have hs0 : (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by unfold Line.Run.at; omega
  have a1 : (n.run hX).at (n.run hX).q ≤
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by unfold Line.Run.at; omega
  have b := V.break_of n hs (h.mono a1) (by omega)
  obtain ⟨_, r, _⟩ := V.read n (x := (n.run hX).q + (K : Int) * n.1.p) (by omega) h hE
    (by omega)
  have per := V.late.per
  -- the power, and the power one period away
  have hw : seg w ((n.run hX).at (n.run hX).q + m * v - o) (K * n.1.p) =
      wpow n.1.V K := by
    rw [← Vis.seg_power n.1 (n.run hX).q_phase K]
    have e : (n.run hX).at (n.run hX).q + m * v - o = (n.run hX).at (n.run hX).q - o + m * v := by
      omega
    rw [e, seg_per per]
    apply seg_congr
    intro i hi
    rw [r ((n.run hX).q + i) (by omega) (by omega) (by unfold Line.Run.at at *; omega)]
    congr 1
    unfold Line.Run.at; omega
  have b' : Break w n.1 (n.run hX).q ((n.run hX).at (n.run hX).q + m * v - o)
      ((n.run hX).σ - 1 - o + m * v) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [per.add_mul]
      have := b.miss
      rwa [show (n.run hX).at (n.run hX).q + m * v - o - ((n.run hX).σ - 1 - o + m * v) =
        (n.run hX).at (n.run hX).q - o - ((n.run hX).σ - 1 - o) by omega]
    · intro x h1 h2
      have := b.hit (x - m * v) (by omega) (by omega)
      rw [show w x = w (x - m * v + m * v) by rw [Int.sub_add_cancel], per.add_mul, this]
      congr 1
      omega
  obtain ⟨n', q', hV, ph, sq, hat, hv, ag, hσ, _⟩ := V.place full n.cur (n.run hX).q_phase
    (k := K) hK (by rw [ek]; unfold Line.Run.at at *; omega) hw b' (by omega)
  have hp : n'.1.p = n.1.p := by rw [← n'.1.length_V, hV, n.1.length_V]
  -- the first phase of the new run
  have hq' : (n'.run hX).q = q' := by
    have c1 : (n'.run hX).q ≤ q' := n'.1.up_le_phase ph sq
    have c2 := (n'.run hX).q_ge
    have c3 : (n.run hX).q < (n.run hX).s + n.1.p := (n.1.up_spec (n.run hX).s).2
    obtain ⟨i, hi⟩ := (n'.run hX).q_phase
    obtain ⟨j, hj⟩ := id ph
    have hpp := n'.1.p_pos
    have : ¬ i < j := by
      intro lt
      have := Int.mul_le_mul_of_nonneg_right (by omega : i + 1 ≤ j) (by omega : (0 : Int) ≤ n'.1.p)
      rw [Int.add_mul, Int.one_mul] at this
      unfold Line.Run.at at *
      omega
    have : ¬ j < i := by
      intro lt
      have := Int.mul_le_mul_of_nonneg_right (by omega : j + 1 ≤ i) (by omega : (0 : Int) ≤ n'.1.p)
      rw [Int.add_mul, Int.one_mul] at this
      omega
    rw [hi, hj, show i = j by omega]
  refine ⟨n', hV, by omega, by rw [hq', hat]; omega, by rw [hq', hv], ag.mono ?_⟩
  rw [hp]
  unfold Line.Run.at at *
  omega

/-- Translation by one lap of the display. -/
theorem shift (V : ClockSight hX z w v o β g) {K : Nat} (hK : O.d ≤ K) {Γ : Gates.Law} (hlo : Γ.lo = K) (hhi : (O.d : Int) ≤ Γ.hi) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) :
    Gates.Shift (tree hX) Γ z (o + β) (o + 5 * v) v
      (move (lapStep S w v g)) := by
  obtain ⟨F, mF⟩ := mv (lapStep S w v g)
  have b0 := V.lo
  have hv := V.late.v_pos
  have cast : ∀ n : C.Dir X, Gates.L (tree hX) Γ n =
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by
    intro n
    show (n.run hX).at (n.run hX).q + Γ.lo * n.1.p = _
    rw [hlo]
    unfold Line.Run.at; omega
  have pos : ∀ n : C.Dir X, (n.run hX).at (n.run hX).q ≤
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) ∧
      (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by
    intro n
    have kp : (0 : Int) ≤ (K : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
    have := (n.run hX).q_ge
    unfold Line.Run.at; omega
  -- the vertex at the first phase of a visible line
  have base : ∀ n : C.Dir X, o + β < (n.run hX).σ →
      Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at ((n.run hX).q + (K : Int) * n.1.p)) →
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) ≤ o + 5 * v →
      n.1.vtx (n.run hX).q = g * S.ev (sg w 0 ((n.run hX).at (n.run hX).q - o)) := by
    intro n hs h hE
    have p := pos n
    exact (V.read n (n.run hX).q_ge (h.mono p.1) (by omega) (by omega)).1
  -- a good line and its translate
  have key : ∀ n : C.Dir X, Gates.Good (tree hX) Γ z (o + β) (o + 5 * v) v n →
      ∃ n' : C.Dir X, move (lapStep S w v g) n = n' ∧ n'.1.V = n.1.V ∧
        (∃ u, Line.Trans (lapStep S w v g) n.1 n'.1 u) ∧
        n'.1.vtx (n'.run hX).q = lapStep S w v g * n.1.vtx (n.run hX).q ∧
        (n'.run hX).σ = (n.run hX).σ + v ∧
        (n'.run hX).at (n'.run hX).q = (n.run hX).at (n.run hX).q + v ∧
        Line.Agree (C.ln X) z.1 n'.e.1
          ((n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) + v) := by
    rintro n ⟨h1, h2, h3⟩
    rw [cast] at h2 h3
    change o + β < (n.run hX).σ at h1
    have p := pos n
    obtain ⟨n', hV, e1, e2, e3, e4⟩ := moved V hK full n 1 h1 (by omega) h2 (by omega) (by omega)
    rw [Int.one_mul] at e1 e2 e3 e4
    have vt : n'.1.vtx (n'.run hX).q = lapStep S w v g * n.1.vtx (n.run hX).q := by
      rw [e3, base n h1 h2 (by omega), ← lapStep_vtx V.late.per g (by omega)]
      congr 3
      omega
    obtain ⟨u, T⟩ := trans_of_vtx mF hV (n.run hX).q_phase (n'.run hX).q_phase vt
    exact ⟨n', move_eq T, hV, ⟨u, T⟩, vt, e1, e2, e4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n c
    obtain ⟨n', e, hV, _, _, e1, e2, e4⟩ := key n c
    rw [e]
    refine ⟨e1, e2, ?_, by rw [cast]; exact e4⟩
    show (n'.1.p : Int) = n.1.p
    rw [← n'.1.length_V, hV, n.1.length_V]
  · intro n h1 h2 h3
    rw [cast] at h2 h3
    change o + β + v < (n.run hX).σ at h1
    have p := pos n
    obtain ⟨n₀, hV, e1, e2, e3, e4⟩ := moved V hK full n (-1) (by omega) (by omega) h2 h3 (by omega)
    rw [Int.neg_mul, Int.one_mul] at e1 e2 e3 e4
    have hp : n₀.1.p = n.1.p := by rw [← n₀.1.length_V, hV, n.1.length_V]
    have vt : n.1.vtx (n.run hX).q = lapStep S w v g * n₀.1.vtx (n₀.run hX).q := by
      rw [e3, base n (by omega) h2 h3, ← lapStep_vtx V.late.per g (by omega)]
      congr 3
      omega
    obtain ⟨u, T⟩ := trans_of_vtx mF hV.symm (n₀.run hX).q_phase (n.run hX).q_phase vt
    have lo0 : (n₀.run hX).at ((n₀.run hX).q + (K : Int) * n₀.1.p) =
        (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) + -v := by
      rw [hp]
      unfold Line.Run.at at *; omega
    refine ⟨n₀, move_eq T, ?_, ?_, ?_⟩
    · show o + β < (n₀.run hX).σ
      omega
    · rw [cast, lo0]; exact e4
    · rw [cast, lo0]; omega
  · intro n m cn cm bm
    obtain ⟨n', en, hV, ⟨u, Tn⟩, vt, _, hat, _⟩ := key n cn
    obtain ⟨m', em, _, ⟨u', Tm⟩, _, _, _, _⟩ := key m cm
    rw [en, em]
    have cutd : (tree hX).cut n (tree hX).d = (n.run hX).at ((n.run hX).q + O.d * n.1.p) := by
      show (n.run hX).at (n.run hX).q + (O.d : Int) * n.1.p = _
      unfold Line.Run.at; omega
    have early : (tree hX).b m < (tree hX).cut m (tree hX).d := (tree hX).early m
    have wpos : ∀ x : C.Dir X, (tree hX).cut x (tree hX).d ≤ Gates.L (tree hX) Γ x := by
      intro x
      apply (tree hX).cut_mono
      show (O.d : Int) ≤ Γ.lo
      omega
    have wn := wpos n
    have wm := wpos m
    have h2 := cn.2.1
    have h3 := cm.2.1
    have ag1 : (tree hX).agree ((tree hX).e ((tree hX).rev m)) ((tree hX).e n)
        ((tree hX).cut n (tree hX).d) := by
      refine (tree hX).trans _ _ _ _ ((tree hX).symm _ _ _ (((tree hX).birth m _).mpr bm)) ?_
      refine (tree hX).trans _ _ _ _ ((tree hX).symm _ _ _ ((tree hX).mono _ _ _ _ h3 (by omega))) ?_
      exact (tree hX).mono _ _ _ _ h2 wn
    have hi1 : (tree hX).cut n (tree hX).d ≤ Gates.H (tree hX) Γ n := by
      apply (tree hX).cut_mono
      show (O.d : Int) ≤ Γ.hi
      omega
    rw [cutd] at ag1 hi1
    have sp := Line.splice_shift (ℓ := C.ln X) (n.run hX) (n'.run hX) hV vt hat ag1
      (Line.Agree.refl _ _ _) hi1
    have s1 := (n'.run hX).stable Tn (Gates.H (tree hX) Γ n + v)
    have s2 := (m'.rev.run hX).stable Tm.rev (Gates.H (tree hX) Γ n + v)
    change Line.Agree _ m'.rev.e.1 (fun j => _ * m.rev.e.1 j) _ at s2
    change Line.Agree _ n'.e.1 (fun j => _ * n.e.1 j) _ at s1
    exact ⟨fun a => (s2.trans (sp.mp a)).trans s1.symm,
      fun a => sp.mpr ((s2.symm.trans a).trans s1)⟩

/-- The translation by one lap of the display keeps the gates that separate two consecutive lines. -/
theorem twin (V : ClockSight hX z w v o β g) {K : Nat} (hK : O.d ≤ K) {A₀ : Gates.Three} (hlo : A₀.law.lo = K) (hhi : (O.d : Int) ≤ A₀.law.hi) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) :
    Gates.Twin (tree hX) A₀ z (o + β) (o + 5 * v) v (move (lapStep S w v g)) := by
  have Sh := shift V hK hlo hhi full mv
  obtain ⟨F, mF⟩ := mv (lapStep S w v g)
  have b0 := V.lo
  have hv := V.late.v_pos
  have cast : ∀ n : C.Dir X, Gates.L (tree hX) A₀.law n =
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by
    intro n
    show (n.run hX).at (n.run hX).q + A₀.law.lo * n.1.p = _
    rw [hlo]
    unfold Line.Run.at; omega
  have pos : ∀ n : C.Dir X, (n.run hX).at (n.run hX).q ≤
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) ∧
      (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by
    intro n
    have kp : (0 : Int) ≤ (K : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
    have := (n.run hX).q_ge
    unfold Line.Run.at; omega
  have base : ∀ n : C.Dir X, o + β < (n.run hX).σ →
      Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at ((n.run hX).q + (K : Int) * n.1.p)) →
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) ≤ o + 5 * v →
      n.1.vtx (n.run hX).q = g * S.ev (sg w 0 ((n.run hX).at (n.run hX).q - o)) := by
    intro n hs h hE
    have p := pos n
    exact (V.read n (n.run hX).q_ge (h.mono p.1) (by omega) (by omega)).1
  have key : ∀ n : C.Dir X, Gates.Good (tree hX) A₀.law z (o + β) (o + 5 * v) v n →
      ∃ n' : C.Dir X, move (lapStep S w v g) n = n' ∧ n'.1.V = n.1.V ∧
        (∃ u, Line.Trans (lapStep S w v g) n.1 n'.1 u) ∧
        n'.1.vtx (n'.run hX).q = lapStep S w v g * n.1.vtx (n.run hX).q ∧
        (n'.run hX).at (n'.run hX).q = (n.run hX).at (n.run hX).q + v := by
    rintro n ⟨h1, h2, h3⟩
    rw [cast] at h2 h3
    change o + β < (n.run hX).σ at h1
    have p := pos n
    obtain ⟨n', hV, e1, e2, e3, e4⟩ := moved V hK full n 1 h1 (by omega) h2 (by omega) (by omega)
    rw [Int.one_mul] at e1 e2 e3 e4
    have vt : n'.1.vtx (n'.run hX).q = lapStep S w v g * n.1.vtx (n.run hX).q := by
      rw [e3, base n h1 h2 (by omega), ← lapStep_vtx V.late.per g (by omega)]
      congr 3
      omega
    obtain ⟨u, T⟩ := trans_of_vtx mF hV (n.run hX).q_phase (n'.run hX).q_phase vt
    exact ⟨n', move_eq T, hV, ⟨u, T⟩, vt, e2⟩
  intro n m cn cm bm k hk sep
  have cutk : (tree hX).cut (move (lapStep S w v g) n) k = (tree hX).cut n k + v := by
    have r := Sh.move n cn
    unfold Clock.Tree.cut
    rw [r.2.1, r.2.2.1]; omega
  obtain ⟨n', en, hV, ⟨u, Tn⟩, vt, hat⟩ := key n cn
  obtain ⟨m', em, _, ⟨u', Tm⟩, _, _⟩ := key m cm
  have cutd : (tree hX).cut n (tree hX).d = (n.run hX).at ((n.run hX).q + O.d * n.1.p) := by
    show (n.run hX).at (n.run hX).q + (O.d : Int) * n.1.p = _
    unfold Line.Run.at; omega
  have dL : ∀ x : C.Dir X, (tree hX).cut x (tree hX).d ≤ Gates.L (tree hX) A₀.law x := fun x => (tree hX).cut_mono x (by show (O.d : Int) ≤ A₀.law.lo; omega)
  have early : (tree hX).b m < (tree hX).cut m (tree hX).d := (tree hX).early m
  have wn := dL n
  have wm := dL m
  have h2 : (tree hX).agree z ((tree hX).e n) (Gates.L (tree hX) A₀.law n) := cn.2.1
  have h3 : (tree hX).agree z ((tree hX).e m) (Gates.L (tree hX) A₀.law m) := cm.2.1
  have front : (tree hX).agree ((tree hX).e m) ((tree hX).e n) ((tree hX).cut n (tree hX).d) :=
    Gates.swap (Gates.down h3 (by omega)) (Gates.down h2 wn)
  have back : (tree hX).agree ((tree hX).e ((tree hX).rev m)) ((tree hX).e n) ((tree hX).cut n (tree hX).d) :=
    Gates.swap (((tree hX).birth m _).mpr bm) front
  have le : (tree hX).cut n (tree hX).d ≤ (tree hX).cut n k := (tree hX).cut_mono n hk
  have side : ∀ x x' : C.Dir X, (∃ u, Line.Trans (lapStep S w v g) x.1 x'.1 u) →
      (tree hX).agree ((tree hX).e x) ((tree hX).e n) ((tree hX).cut n (tree hX).d) →
      ((tree hX).agree ((tree hX).e x) ((tree hX).e n) ((tree hX).cut n k) ↔
        (tree hX).agree ((tree hX).e x') ((tree hX).e n') ((tree hX).cut n k + v)) := by
    rintro x x' ⟨u₁, Tx⟩ ag1
    have le' := le
    rw [cutd] at ag1 le'
    have sp := Line.splice_shift (ℓ := C.ln X) (n.run hX) (n'.run hX) hV vt hat ag1
      (Line.Agree.refl _ _ _) le'
    have s1 := (n'.run hX).stable Tn ((tree hX).cut n k + v)
    have s2 := (x'.run hX).stable Tx ((tree hX).cut n k + v)
    change Line.Agree _ x'.e.1 (fun j => _ * x.e.1 j) _ at s2
    change Line.Agree _ n'.e.1 (fun j => _ * n.e.1 j) _ at s1
    exact ⟨fun a => (s2.trans (sp.mp a)).trans s1.symm,
      fun a => sp.mpr ((s2.symm.trans a).trans s1)⟩
  have f := side m m' ⟨u', Tm⟩ front
  have b := side m.rev m'.rev ⟨_, Tm.rev⟩ back
  unfold Gates.Sep at sep ⊢
  rw [cutk, en, em]
  rcases sep with ⟨x, y⟩ | ⟨x, y⟩
  · exact .inl ⟨f.mp x, fun q => y (b.mpr q)⟩
  · exact .inr ⟨fun q => x (f.mpr q), b.mp y⟩

end Paths.LapD
