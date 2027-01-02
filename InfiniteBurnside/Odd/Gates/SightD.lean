import InfiniteBurnside.Odd.Gates.MoveD
import InfiniteBurnside.Odd.Frame.RootReal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-! # A later lap on the tree of a line, with any number of laps at the lowest gate -/

namespace Paths.LapD
open Scene Clock
open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {w : Int → A} {v : Nat}
  {hX : C.line X} {z : C.Dest X} {o β β' : Int} {g : G}

/-- Five laps that are shown from one end of `X` are seen from both. -/
theorem sees_two (full : C.Full) (hX : C.line X) (L : Late R w v) {x : Line O} (hx : x = C.ln X ∨ x = (C.ln X).rev) {s : Nat → G}
    (h : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x (seg w 0 v) g (s j)) :
    SeesHid R (C.ln X) w v g s ∧ SeesHid R (C.ln X).rev w v g s := by
  have direct : ∀ {ℓ : Line O}, ℓ = x → SeesHid R ℓ w v g s := by
    rintro ℓ rfl
    obtain ⟨j₀, r⟩ := h
    refine ⟨j₀, fun j hj => ⟨0, Seen.direct (L.read_five (r j hj)), ?_⟩⟩
    intro n₀ _ q₀ y c _ bk c0 _ _
    have := bk.lt
    omega
  have turned : ∀ {ℓ : Line O}, ℓ.rev = x → R.Cur ℓ.V → Owns R ℓ.rev → SeesHid R ℓ w v g s := by
    rintro ℓ rfl cu ow
    obtain ⟨j₀, r⟩ := h
    exact ⟨j₀, fun j hj => Seen.reverse_hid L cu ow (L.read_five (r j hj))⟩
  have cur := C.cur X hX
  have cur' : R.Cur (C.ln X).rev.V := by rw [Line.rev_V]; exact R.cur_inv _ cur
  rcases hx with hx | hx
  · exact ⟨direct hx.symm, turned (by rw [Line.rev_rev, hx]) cur' (by rw [Line.rev_rev]; exact owns full hX (.inl rfl))⟩
  · exact ⟨turned hx.symm cur (owns full hX (.inr rfl)), direct hx.symm⟩

/-- A run with `K` laps, `2 d < K`, that starts after two laps is visible one lap earlier. -/
theorem seen (V : ClockSight hX z w v o β g) (hid : Hid R w v β) {K : Nat} (hK : 2 * O.d + 1 ≤ K) (n : C.Dir X)
    (hs : o + 2 * (v : Int) < (n.run hX).σ)
    (h : Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at ((n.run hX).q + (K : Int) * n.1.p)))
    (hE : (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) ≤ o + 5 * v) :
    o + β + v < (n.run hX).σ := by
  apply Int.not_le.mp
  intro le
  have b2 := V.hi
  have vp := V.late.v_pos
  have per := V.late.per
  have hq := (n.run hX).q_ge
  have pp := n.1.p_pos
  have kp : (0 : Int) ≤ (K : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  have s0 : (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by unfold Line.Run.at; omega
  have a1 : (n.run hX).at (n.run hX).q ≤
      (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by unfold Line.Run.at; omega
  have b := V.break_of n (by omega) (h.mono a1) (by omega)
  obtain ⟨_, r, _⟩ := V.read n (x := (n.run hX).q + (K : Int) * n.1.p) (by omega) h hE
    (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = (n.run hX).at (n.run hX).q - o - 2 * v := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (n.run hX).σ - 1 - o - 2 * v := ⟨_, rfl⟩
  have back : ∀ x, w x = w (x + 2 * v) := fun x => (per.add_mul x 2).symm
  -- the letters of the run two laps earlier
  have all : ∀ x, c < x → x < y + K * n.1.p → w x = n.1.lab ((n.run hX).q - (y - x)) := by
    intro x h1 h2
    rw [back]
    by_cases hx : x < y
    · rw [b.hit (x + 2 * v) (by omega) (by omega)]
      congr 1; omega
    · have := r ((n.run hX).q - (y - x)) (by omega) (by omega)
        (by unfold Line.Run.at at *; omega)
      rw [this]
      congr 1
      unfold Line.Run.at at *; omega
  have bk : Break w n.1 (n.run hX).q y c := by
    refine ⟨by have := b.lt; omega, ?_, fun x h1 h2 => all x h1 (by omega)⟩
    rw [back]
    have := b.miss
    rwa [show (n.run hX).at (n.run hX).q - o - ((n.run hX).σ - 1 - o) = y - c by omega,
      show (n.run hX).σ - 1 - o = c + 2 * v by omega] at this
  have e14 : ((2 * O.d * n.1.p : Nat) : Int) + n.1.p ≤ K * n.1.p := by
    have := Nat.mul_le_mul_right n.1.p hK
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [← Int.natCast_mul]; omega
  have hw : seg w y (2 * O.d * n.1.p) = wpow n.1.V (2 * O.d) := by
    rw [← Vis.seg_power n.1 (n.run hX).q_phase (2 * O.d)]
    apply seg_congr
    intro i hi
    rw [all (y + i) (by have := bk.lt; omega) (by omega)]
    congr 1; omega
  have lim := hid n.1 n.cur (n.run hX).q y c (n.run hX).q_phase bk (by omega)
    (by unfold Line.Run.at at *; omega) hw
  -- the break one lap later would be read inside the run
  apply bk.miss
  have p1 := all (c + v) (by omega) (by omega)
  have p2 := all (c + v + n.1.p) (by omega) (by omega)
  have p3 := all (c + n.1.p) (by omega) (by omega)
  have q1 : w (c + v) = w c := per c
  have q2 : w (c + v + n.1.p) = w (c + n.1.p) := by
    rw [show c + v + (n.1.p : Int) = c + n.1.p + v by omega]; exact per _
  have l1 := n.1.per ((n.run hX).q - (y - (c + v)))
  have l2 := n.1.per ((n.run hX).q - (y - c))
  rw [← q1, p1, ← l1, show (n.run hX).q - (y - (c + v)) + (n.1.p : Int) =
    (n.run hX).q - (y - (c + v + n.1.p)) by omega, ← p2, q2, p3,
    show (n.run hX).q - (y - (c + n.1.p)) = (n.run hX).q - (y - c) + n.1.p by omega, l2]

/-- **`Five`, `Shift` and `Twin` for a later line on `Scene.tree`.** -/
theorem old_five (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (hX : C.line X) {V : List A} (hV : O.Lap V) (hlate : ¬ R.Cur V)
    (hocc : ∃ P T, O.Pref (P ++ wpow V O.d ++ T)) {x : Line O} (hx : x = C.ln X ∨ x = (C.ln X).rev) (s t : C.Dest X) (g : G)
    (h1 : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x V g (s.1 j)) (h2 : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → FiveAt x V g (t.1 j))
    (A₀ : Gates.Three) (dd : 2 * (O.d : Int) < A₀.lo) (lh : A₀.lo ≤ A₀.hi) :
    ∃ (o v B : Int) (h : C.Dir X → C.Dir X), Gates.Five (tree hX) A₀.law s o v B ∧ B ≤ o + 2 * v ∧
      Gates.Shift (tree hX) A₀.law s B (o + 5 * v) v h ∧ Gates.Twin (tree hX) A₀ s B (o + 5 * v) v h ∧
      (tree hX).agree s t (o + 5 * v) := by
  obtain ⟨w, hw, hVw⟩ := exists_seq (O.lap_ne V hV)
  have hpos : 0 < V.length := by
    cases V with
    | nil => exact absurd rfl (O.lap_ne _ hV)
    | cons _ _ => exact Nat.succ_pos _
  have L : Late R w V.length := ⟨hpos, hw, by rw [hVw]; exact hV, by rw [hVw]; exact hlate, by rw [hVw]; exact hocc⟩
  obtain ⟨K, hlo⟩ : ∃ K : Nat, A₀.law.lo = K := ⟨A₀.lo.toNat, by show A₀.lo = _; omega⟩
  have hlo' : A₀.lo = K := hlo
  have hK : O.d ≤ K := by omega
  have hhi : (O.d : Int) ≤ A₀.law.hi := by show (O.d : Int) ≤ A₀.hi; omega
  obtain ⟨o, β, loc, hd⟩ := (sees_two full hX L hx (s := s.1) (by rw [hVw]; exact h1)).1.locate L hX s
  have Q := sight_five L full mv loc (fun n a b c => by
      have e : NoClock.lo (tree hX) (ClockSight.waits C X) n = (n.run hX).at ((n.run hX).q + (O.d + 2 * O.e : Nat) * n.1.p) := by
        show (n.run hX).at (n.run hX).q + ((O.d : Int) + 2 * O.e) * n.1.p = _
        rw [show ((O.d + 2 * O.e : Nat) : Int) = (O.d : Int) + 2 * O.e by omega]; unfold Line.Run.at; omega
      rw [e] at b c
      exact ClockSight.seen ⟨L, loc.nonneg, loc.view.β_le, loc.pin⟩ hd n a b c) (free_of loc.branch loc.view.β_le)
  have b2 := loc.view.β_le
  have b0 := loc.nonneg
  have V2 : ClockSight hX s w V.length o β g := ⟨L, b0, b2, loc.pin⟩
  have cut : ∀ n : C.Dir X, Gates.L (tree hX) A₀.law n = (n.run hX).at ((n.run hX).q + (K : Int) * n.1.p) := by
    intro n
    show (n.run hX).at (n.run hX).q + A₀.law.lo * n.1.p = _
    rw [hlo]; unfold Line.Run.at; omega
  refine ⟨o, V.length, o + β, _, ⟨Q.pos, Q.dep, by omega, Q.lap₂, Q.lap₃, Q.lap₄, Q.mark, ?_⟩, by omega,
    shift V2 hK hlo hhi full mv, twin V2 hK hlo hhi full mv, ?_⟩
  · intro n a b c
    rw [cut] at b c
    exact seen V2 hd (by omega) n a b c
  · obtain ⟨j₀, h⟩ := (sees_two full hX L hx (s := t.1) (by rw [hVw]; exact h2)).1
    exact loc.pin.agree L loc.nonneg loc.view.β_le ⟨j₀, fun j hj => by
      obtain ⟨β', a, _⟩ := h j hj
      exact ⟨β', a⟩⟩

end Paths.LapD
