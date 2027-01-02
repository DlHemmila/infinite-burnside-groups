import InfiniteBurnside.Odd.Frame.RootMoves
import InfiniteBurnside.Odd.Frame.Jump
import InfiniteBurnside.Odd.Frame.Burnside.Reading.ChangeEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-!
# Displays read from the opposite end of `X`

`Seen.reverse_hid` and `SeesHid.locate` carry a display from one end of `X` to the other one, with the
conclusion `Hid`: of a run with a visible break before it, fewer than `2 d` laps are hidden from the
other end.
-/
namespace Paths.Scene
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α}
  {w : Int → A} {v : Nat}

open Words (Per)

/-- A current mark on `ℓ` belongs to `ℓ`. -/
def Owns (R : Ranks O) (ℓ : Line O) : Prop :=
  ∀ n₀ : Line O, R.Cur n₀.V → ∀ x, seg ℓ.lab x (O.d * n₀.p) = wpow n₀.V O.d →
    n₀.V = ℓ.V ∧ ℓ.Phase x

/-- Fewer than `2 d` laps of a run with a break before it are hidden. -/
def Hid (R : Ranks O) (w : Int → A) (v : Nat) (β : Int) : Prop :=
  ∀ n₀ : Line O, R.Cur n₀.V → ∀ q₀ y c, n₀.Phase q₀ → Break w n₀ q₀ y c → 0 ≤ c →
    y + ((2 * O.d * n₀.p : Nat) : Int) ≤ 5 * v →
    seg w y (2 * O.d * n₀.p) = wpow n₀.V (2 * O.d) → β < y + ((2 * O.d * n₀.p : Nat) : Int)

def SeesHid (R : Ranks O) (ℓ : Line O) (w : Int → A) (v : Nat) (g : G) (s : Nat → G) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ β, Seen R ℓ w v g (s j) β ∧ Hid R w v β

/-- Two different current lines share no mark. -/
theorem owns (full : C.Full) {Y : α} (lY : C.line Y) {ℓ : Line O} (way : C.Way Y ℓ) :
    Owns R ℓ := by
  intro n₀ hU x h
  have hp : ∃ P T, O.Pref (P ++ wpow n₀.V O.d ++ T) := ⟨_, _, n₀.crossV⟩
  obtain ⟨P, T, hp⟩ := hp
  obtain ⟨Y', n, q, lY', way', hq, hV, hv⟩ := full n₀.V P T hU hp (ℓ.vtx x)
  have pn : n.p = n₀.p := by rw [← n.length_V, hV, n₀.length_V]
  have run : Line.Runs n ℓ q x (O.d * n.p) := by
    refine ⟨hv, ?_⟩
    rw [n.seg_mark hq, hV, pn, h]
  have cn : R.Cur n.V := by rw [hV]; exact hU
  have : ∃ s, Line.Shift n ℓ s := by
    apply Classical.byContradiction
    intro no
    exact R.no_mark_on cn (way.cur lY) (fun s hs => no ⟨s, hs⟩) hq run
  obtain ⟨s, hs⟩ := this
  have e := way_eq lY' lY way' way hs
  subst e
  refine ⟨hV.symm, ?_⟩
  have sh := (run.mono (L' := n.p + n.p) (by
    have := O.two_le n.p; omega)).shift
  obtain ⟨_, u, hu⟩ := R.shift_phase sh
  obtain ⟨k, hk⟩ := hq
  refine ⟨k - u, ?_⟩
  rw [Int.sub_mul]; omega

/-- No forward mark can face the initial stretch read from the opposite end. -/
private theorem no_opposite_mark {ℓ : Line O} {g z : G}
    (hrd : Rd ℓ.rev w v g z 0) :
    ∀ q y, ℓ.Phase q → (v : Int) ≤ y → y + O.d * ℓ.p ≤ 5 * v →
      seg w y (O.d * ℓ.p) = wpow ℓ.V O.d → ℓ.vtx q ≠ g * S.ev (sg w 0 y) := by
  obtain ⟨e', R', ray⟩ := ℓ.rev.exists_ray z
  obtain ⟨i₁, hr⟩ := ray.reads
  obtain ⟨i₂, read⟩ := hrd
  intro q y hq h1 h2 h3 hvq
  have ed : ((O.d * ℓ.p : Nat) : Int) = O.d * ℓ.p := Int.natCast_mul _ _
  have ep : ℓ.rev.p = ℓ.p := ℓ.rev_p
  -- a farther index, where the initial stretch has a whole mark
  let k := i₁ + i₂ + (O.d * ℓ.p + (-e').toNat)
  obtain ⟨lk, fk⟩ := hr k (by omega)
  obtain ⟨Q₁, T₁, f₁, v₁⟩ := read k (by omega)
  have hpk := ℓ.rev.pos_le k
  have hge := ℓ.rev.dp_ge
  have hle : ℓ.rev.pos k + O.d * ℓ.rev.p ≤ e' := by rw [ep]; omega
  have w1 : ℓ.rev.far k z = ℓ.rev.W ++ wpow ℓ.rev.V O.d ++
      (sg ℓ.rev.lab (ℓ.rev.pos k + O.d * ℓ.rev.p) e' ++ R') := by
    rw [fk, sg_split ℓ.rev.lab (by omega : ℓ.rev.pos k ≤ ℓ.rev.pos k + O.d * ℓ.rev.p) hle,
      ℓ.rev.sg_mark (ℓ.rev.phase_pos k)]
    simp only [List.append_assoc]
  have w2 : ℓ.rev.far k z = (Q₁ ++ sg w 0 y) ++ wpow (S.winv ℓ.rev.V) O.d ++
      (sg w (y + (O.d * ℓ.p : Nat)) (5 * v) ++ T₁) := by
    rw [f₁, sg_split w (by omega : 0 ≤ y) (by omega : y ≤ 5 * (v : Int)),
      sg_split w (by omega : y ≤ y + ((O.d * ℓ.p : Nat) : Int)) (by omega), sg_eq_seg, h3,
      ℓ.rev_V, S.winv_winv]
    simp only [List.append_assoc]
  have hp := ℓ.rev.far_pref k z
  rw [w1] at hp
  refine Line.no_opposite (a := ℓ.rev.back k) hp (w1.symm.trans w2) (ℓ.rev.phase_pos k)
    (ℓ.rev_phase hq) rfl ?_
  rw [sg_self, S.ev_nil, mul_one] at v₁
  rw [ℓ.rev_vtx, Int.neg_neg, hvq, S.ev_append, ← v₁]
  group

/-- Transfer a complete display from the opposite end, as in `Seen.reverse`. The proof is
the same, with a bound for the hidden part added at the end. -/
theorem Seen.reverse_hid (L : Late R w v) {ℓ : Line O} (hℓ : R.Cur ℓ.V) (own : Owns R ℓ.rev)
    {g z : G} (hrd : Rd ℓ.rev w v g z 0) : ∃ β, Seen R ℓ w v g z β ∧ Hid R w v β := by
  have hv := L.v_pos
  have hrev : R.Cur ℓ.rev.V := by
    rw [ℓ.rev_V]
    exact R.cur_inv _ hℓ
  obtain ⟨o, i₂, hpl⟩ := Rd.place L hrd (by omega)
  obtain ⟨e', R', hR'⟩ := ℓ.rev.exists_ray z
  obtain ⟨D, T₀, hD, hfree, i₃, hbr⟩ := hR'.rev_branch
  obtain ⟨em, Rm, rm⟩ := ℓ.exists_ray z
  obtain ⟨Dm, Tm, hDm, fr, jm, hbm⟩ := rm.branch
  obtain ⟨im, rr⟩ := rm.reads
  obtain ⟨i₁, hr⟩ := hR'.reads
  obtain ⟨j, hj⟩ : ∃ j, j = i₁ + i₂ + jm + (-o).toNat := ⟨_, rfl⟩
  obtain ⟨li, fi⟩ := hr j (by omega)
  obtain ⟨Q, T, f, lQ, vQ⟩ := hpl j (by omega)
  have hpi := ℓ.rev.pos_le j

  -- the start `b` of the common suffix, as a place of the display
  obtain ⟨I, hI⟩ : ∃ I, I = ℓ.rev.W ++ sg ℓ.rev.lab (ℓ.rev.pos j) e' := ⟨_, rfl⟩
  have lI : (I.length : Int) = ℓ.rev.W.length + (e' - ℓ.rev.pos j) := by
    have := length_sg ℓ.rev.lab li
    rw [hI, List.length_append]
    omega
  let b : Int := I.length + D.length - Q.length
  have eq1 : I ++ (D ++ T₀) = Q ++ (sg w 0 (5 * v) ++ T) := by
    have := fi.symm.trans f
    rw [← hI, hD] at this
    simpa only [List.append_assoc] using this
  -- a current mark after the initial stretch is not in the free part
  have inD : ∀ U, R.Cur U → ∀ y, (v : Int) ≤ y →
      y + ((O.d * U.length : Nat) : Int) ≤ 2 * v →
      seg w y (O.d * U.length) = wpow U O.d → b ≤ y + ((O.d * U.length : Nat) : Int) := by
    intro U hU y hy h2 h3
    have before := L.before hrev (k := 0) (by omega) (by omega) f li fi (by omega)
    have h2' : y + ((O.d * U.length : Nat) : Int) ≤ 5 * v := by omega
    have h1' : 0 ≤ y := by omega
    apply Int.not_lt.mp
    intro hlt
    have e1 : I ++ (D ++ T₀) = (Q ++ sg w 0 y) ++ (wpow U O.d ++
        (sg w (y + ((O.d * U.length : Nat) : Int)) (5 * v) ++ T)) := by
      rw [eq1, sg_split w h1' (by omega : y ≤ 5 * (v : Int)),
        sg_split w (by omega : y ≤ y + ((O.d * U.length : Nat) : Int)) h2', sg_eq_seg, h3]
      simp only [List.append_assoc]
    have l1 := length_sg w h1'
    obtain ⟨M, hM, hM2⟩ := prefix_cut e1 (by rw [List.length_append]; omega)
    have l2 := congrArg List.length hM
    rw [List.length_append, List.length_append] at l2
    have hM3 : (M ++ wpow U O.d) ++
        (sg w (y + ((O.d * U.length : Nat) : Int)) (5 * v) ++ T) = D ++ T₀ := by
      rw [hM2]
      simp only [List.append_assoc]
    obtain ⟨M', hM', _⟩ := prefix_cut hM3 (by
      rw [List.length_append, length_wpow]
      omega)
    exact hfree U (R.cur_lap U hU) M M' hM'
  have hb2 : b ≤ 2 * v := by
    obtain ⟨U, a, hU, ha, hm⟩ := L.mark
    have hm := hm 1
    rw [Int.one_mul] at hm
    have := inD U hU (v + a) (by omega) (by omega) hm
    omega
  -- Read from the longer of the two common suffixes.  This choice
  -- controls marks before the switch on both paths at once.
  obtain ⟨F, K, hK, hK₀, hKm, i₄, hk⟩ : ∃ F K, ℓ.rev.far j z = F ++ K ∧
      T₀.length ≤ K.length ∧ Tm.length ≤ K.length ∧
      ∃ i₄ : Nat, ∀ i, i₄ ≤ i → ∃ P, ℓ.far i z = P ++ K := by
    by_cases hle : Tm.length ≤ T₀.length
    · refine ⟨I ++ D, T₀, ?_, Nat.le_refl _, hle, i₃, fun i hi => (hbr i hi).1⟩
      rw [List.append_assoc, eq1, f, List.append_assoc]
    · obtain ⟨F, hF⟩ := (hbm j (by omega)).1
      refine ⟨F, Tm, hF, by omega, Nat.le_refl _, im, fun i hi => ?_⟩
      obtain ⟨_, fi⟩ := rr i hi
      refine ⟨(ℓ.W ++ sg ℓ.lab (ℓ.pos i) em) ++ Dm, ?_⟩
      rw [fi, hDm, ← List.append_assoc]
  have eqK : F ++ K = Q ++ (sg w 0 (5 * v) ++ T) := by rw [← hK, f, List.append_assoc]
  let t : Int := F.length - (Q.length : Int)
  have tb : t ≤ b := by
    have len := congrArg List.length (eqK.trans eq1.symm)
    simp only [List.length_append] at len
    omega
  let β := max t 0
  have suf : ∃ M, K = M ++ sg w β (5 * v) ++ T ∧ (β = 0 ∨ M = []) := by
    by_cases ht0 : 0 ≤ t
    · have e1 : F ++ K = (Q ++ sg w 0 t) ++ (sg w t (5 * v) ++ T) := by
        rw [eqK, sg_split w ht0 (by omega : t ≤ 5 * (v : Int))]
        simp only [List.append_assoc]
      have l1 := length_sg w ht0
      have h5 := (List.append_inj e1 (by rw [List.length_append]; omega)).2
      have e2 : β = t := by omega
      exact ⟨[], by rw [h5, e2, List.nil_append], .inr rfl⟩
    · obtain ⟨M, _, hM⟩ := prefix_cut eqK (by omega)
      have e2 : β = 0 := by omega
      exact ⟨M, by rw [hM, e2, List.append_assoc], .inl e2⟩
  obtain ⟨M, hM, h0⟩ := suf
  have hβ0 : 0 ≤ β := by omega
  have hβ2 : β ≤ 2 * v := by omega
  -- where the paths end
  have hz : g * S.ev (sg w 0 (5 * v)) * S.ev T = z := by
    have h1 := O.ev_pref ((ℓ.rev.back j)⁻¹ * z)
    have h2 : O.pref ((ℓ.rev.back j)⁻¹ * z) = _ := f
    rw [h2, S.ev_append, S.ev_append] at h1
    rw [sg_self, S.ev_nil, mul_one] at vQ
    rw [← vQ, mul_assoc, mul_assoc, ← mul_assoc (S.ev Q), h1, mul_inv_left]
  have read : ∀ i, i₄ ≤ i → ∃ P, ℓ.far i z = P ++ sg w β (5 * v) ++ T ∧
      ℓ.back i * S.ev P = g * S.ev (sg w 0 β) := by
    intro i hi
    obtain ⟨P, hP⟩ := hk i hi
    refine ⟨P ++ M, by rw [hP, hM]; simp only [List.append_assoc], ?_⟩
    have h1 := O.ev_pref ((ℓ.back i)⁻¹ * z)
    have h2 : O.pref ((ℓ.back i)⁻¹ * z) = _ := hP
    have h3 : S.ev (P ++ M) * (S.ev (sg w β (5 * v)) * S.ev T) = (ℓ.back i)⁻¹ * z := by
      rw [← h1, h2, hM]
      simp only [S.ev_append, mul_assoc]
    apply mul_right_cancel (b := S.ev (sg w β (5 * v)) * S.ev T)
    rw [mul_assoc, h3, mul_inv_left, mul_assoc, ← mul_assoc (S.ev (sg w 0 β)), ← S.ev_append,
      ← sg_split w hβ0 (by omega : β ≤ 5 * (v : Int)), ← mul_assoc, hz]
  refine ⟨β, ⟨?_, hβ0, hβ2, ?_, ?_, ?_⟩, ?hid⟩
  · refine ⟨i₄, fun i hi => ?_⟩
    obtain ⟨P, hP, e⟩ := read i hi
    exact ⟨P, T, hP, e⟩
  · intro U hU y h1 h2 h3
    by_cases hc : y + ((O.d * U.length : Nat) : Int) ≤ 2 * v
    · have := inD U hU y h1 hc h3
      omega
    · omega
  · rcases h0 with r | r
    · exact .inl (by omega)
    right
    rw [hDm] at rm
    refine ⟨em, Dm, Tm, rm, ⟨fr, jm, fun j hj => (hbm j hj).2⟩, i₄, fun i hi => ?_⟩
    obtain ⟨P, hP, e⟩ := read i hi
    refine ⟨P, T, hP, e, ?_⟩
    rw [hM, r, List.nil_append, List.length_append] at hKm
    exact hKm
  · exact fun _ => no_opposite_mark hrd
  case hid =>
    intro n₀ hU q₀ y c hq₀ bk c0 y5 hw
    apply Int.not_le.mp
    intro le
    have lt := bk.lt
    have hd := O.d_pos
    have pp := n₀.p_pos
    have e2d : 2 * O.d * n₀.p = O.d * n₀.p + O.d * n₀.p := by rw [Nat.mul_assoc]; omega
    have lU := n₀.length_V
    have dpos : 0 < O.d * n₀.p := Nat.mul_pos hd pp
    have hb : β ≤ b := by omega
    have hw1 : seg w y (O.d * n₀.p) = wpow n₀.V O.d := by
      have h := hw
      rw [e2d, seg_add, show 2 * O.d = O.d + O.d by omega, wpow_add] at h
      exact (List.append_inj h (by rw [length_seg, length_wpow, lU])).1
    have hw2 : seg w (y + ((O.d * n₀.p : Nat) : Int)) (O.d * n₀.p) = wpow n₀.V O.d := by
      have h := hw
      rw [e2d, seg_add, show 2 * O.d = O.d + O.d by omega, wpow_add] at h
      exact (List.append_inj h (by rw [length_seg, length_wpow, lU])).2
    -- the initial stretch ends before the first mark does
    have first : e' < o + y + ((O.d * n₀.p : Nat) : Int) := by
      apply Int.not_le.mp
      intro big
      have e1 : ℓ.rev.W ++ sg ℓ.rev.lab (ℓ.rev.pos j) e' ++ R' = Q ++ sg w 0 (5 * v) ++ T := by
        rw [← fi, f]
      have lt1 : ∀ x, 0 ≤ x → o + x < e' → x < 5 * (v : Int) → ℓ.rev.lab (o + x) = w x := by
        intro x h0 h1 h2
        have m := mid (u₁ := o + x) (u₂ := x) (k := 1) e1 (by omega) (by omega) h0 (by omega)
          (by omega)
        have m := seg_get m (x := 0) (Int.le_refl _) (by omega)
        rwa [Int.add_zero, Int.add_zero] at m
      have on : seg ℓ.rev.lab (o + y) (O.d * n₀.p) = wpow n₀.V O.d := by
        rw [← hw1]
        apply seg_congr
        intro i hi
        rw [Int.add_assoc]
        exact lt1 (y + i) (by omega) (by omega) (by omega)
      obtain ⟨hV, ph⟩ := own n₀ hU (o + y) on
      apply bk.miss
      rw [← lt1 c c0 (by omega) (by omega)]
      have s1 := ℓ.rev.lab_phase ph (-(y - c))
      have s2 := n₀.lab_phase hq₀ (-(y - c))
      rw [show o + y + -(y - c) = o + c by omega] at s1
      rw [show q₀ + -(y - c) = q₀ - (y - c) by omega] at s2
      rw [s1, s2]
      exact Line.lab_eq hV.symm _
    -- so the second mark lies in the free part
    obtain ⟨y', hy'⟩ : ∃ y', y' = y + ((O.d * n₀.p : Nat) : Int) := ⟨_, rfl⟩
    rw [← hy'] at hw2
    have e1 : I ++ (D ++ T₀) = (Q ++ sg w 0 y') ++ (wpow n₀.V O.d ++
        (sg w (y' + ((O.d * n₀.p : Nat) : Int)) (5 * v) ++ T)) := by
      rw [eq1, sg_split w (by omega : 0 ≤ y') (by omega : y' ≤ 5 * (v : Int)),
        sg_split w (by omega : y' ≤ y' + ((O.d * n₀.p : Nat) : Int)) (by omega), sg_eq_seg, hw2]
      simp only [List.append_assoc]
    have l1 := length_sg w (by omega : 0 ≤ y')
    obtain ⟨M, hM, hM2⟩ := prefix_cut e1 (by rw [List.length_append]; omega)
    have l2 := congrArg List.length hM
    rw [List.length_append, List.length_append] at l2
    have hM3 : (M ++ wpow n₀.V O.d) ++
        (sg w (y' + ((O.d * n₀.p : Nat) : Int)) (5 * v) ++ T) = D ++ T₀ := by
      rw [hM2]
      simp only [List.append_assoc]
    obtain ⟨M', hM', _⟩ := prefix_cut hM3 (by
      rw [List.length_append, length_wpow, lU]
      omega)
    exact hfree n₀.V (R.cur_lap _ hU) M M' hM'

/-- `Sees.locate`, with the bound for the hidden part. -/
theorem SeesHid.locate (L : Late R w v) (hX : C.line X) (s : C.Dest X) {g : G}
    (h : SeesHid R (C.ln X) w v g s.1) : ∃ o β, Located hX s w v o β g ∧ Hid R w v β := by
  obtain ⟨j₀, h⟩ := h
  obtain ⟨e, he⟩ := s.dep hX
  obtain ⟨j₁, hd⟩ := id he
  obtain ⟨β, hs, hid⟩ := h (j₀ + j₁) (by omega)
  obtain ⟨Re, hRe⟩ := hd (j₀ + j₁) (by omega)
  obtain ⟨o, i₀, hpl⟩ := Rd.place L hs.rd hs.β_le
  have hβ := hs.β_le
  have hβ0 := hs.β_nonneg
  have hv := L.v_pos
  have pin : Pinned hX s w v o β g := by
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨β', hz, _⟩ := h j hj
    obtain ⟨i₁, path⟩ := hz.rd
    refine ⟨i₀ + i₁, fun i hi => ?_⟩
    obtain ⟨Q, T, f, len, e⟩ := hpl i (by omega)
    obtain ⟨Q', T', f', e'⟩ := path i (by omega)
    exact ⟨Q, T', L.share hβ0 hβ hz.β_nonneg hz.β_le f e f' e', len, e⟩
  have branch : CleanBranch hX s v o β := by
    rcases hs.early with a | ⟨e', D, K, r, fr, i₁, rr⟩
    · exact .inl a
    right
    have ed : (tree hX).D s = e' :=
      (Dep.unique (s.dep hX).choose_spec he).trans (hRe.unique r).1
    rw [ed]
    refine ⟨_, D, K, r, fr, ?_, ?_⟩
    · obtain ⟨i, hi, li, fi⟩ := r.at (i₀ + i₁)
      obtain ⟨Q, T, f, vQ, lK⟩ := rr i (by omega)
      obtain ⟨Q', _, f', len, vQ'⟩ := hpl i (by omega)
      have shared := L.share hβ0 hβ hβ0 hβ f' vQ' f vQ
      have size := congrArg List.length (shared.symm.trans fi)
      simp only [List.length_append] at size
      have := length_sg (C.ln X).lab li
      omega
    · exact pin.agree L hβ0 hβ ⟨0, fun _ _ => ⟨β, hs⟩⟩
  have safe : FreeStart hX s v o β := by
    intro q hq h1 hB h2
    have hDe : (tree hX).D s = e := Dep.unique (s.dep hX).choose_spec he
    rw [hDe] at h2
    obtain ⟨i₁, hr⟩ := hRe.reads
    let i := i₀ + i₁ + (-o).toNat
    obtain ⟨li, fi⟩ := hr i (by omega)
    obtain ⟨Q, T, f, l, vQ⟩ := hpl i (by omega)
    have hpi := (C.ln X).pos_le i
    by_cases start : β = 0
    · have := L.before (C.cur X hX) (k := 0) (by omega) (by omega) f li fi (by omega)
      have := (C.ln X).dp_ge
      omega
    have h4 := L.before (C.cur X hX) (k := 2) (by omega) (by omega) f li fi (by omega)
    have ed : ((O.d * (C.ln X).p : Nat) : Int) = O.d * (C.ln X).p := Int.natCast_mul _ _
    have hge := (C.ln X).dp_ge
    have h5 := mid (u₁ := q) (u₂ := q - o) (k := O.d * (C.ln X).p) (fi.symm.trans f)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [Vis.seg_power (C.ln X) hq] at h5
    refine hs.off start q (q - o) hq (by omega) (by omega) h5.symm ?_
    -- the vertex
    have h6 : ((C.ln X).W ++ sg (C.ln X).lab ((C.ln X).pos i) q) ++
        (sg (C.ln X).lab q e ++ Re) = (Q ++ sg w β (q - o)) ++ (sg w (q - o) (5 * v) ++ T) := by
      have h7 := fi.symm.trans f
      rw [sg_split (C.ln X).lab (by omega : (C.ln X).pos i ≤ q) (by omega : q ≤ e),
        sg_split w (by omega : β ≤ q - o) (by omega : q - o ≤ 5 * (v : Int))] at h7
      simpa only [List.append_assoc] using h7
    have l1 := length_sg (C.ln X).lab (by omega : (C.ln X).pos i ≤ q)
    have l2 := length_sg w (by omega : β ≤ q - o)
    have h8 := (List.append_inj h6 (by
      rw [List.length_append, List.length_append]
      omega)).1
    have h9 := (C.ln X).vtx_sg (by omega : (C.ln X).pos i ≤ q)
    have h10 : (C.ln X).back i * S.ev ((C.ln X).W ++ sg (C.ln X).lab ((C.ln X).pos i) q) =
        (C.ln X).vtx q := by
      rw [h9, S.ev_append]
      unfold Line.back
      group
    rw [← h10, h8, S.ev_append, ← mul_assoc, vQ, mul_assoc, ← S.ev_append,
      ← sg_split w hβ0 (by omega : β ≤ q - o)]
  have view : Vis hX s w v o β :=
    ⟨hv, L.per, L.lap, L.later, L.occurs, hβ, branch.imp_right Or.inr,
      ⟨g * S.ev (sg w 0 β), pin⟩, hs.seen, fun q hq h1 hB _ => safe q hq h1 hB⟩
  exact ⟨o, β, ⟨hβ0, view, pin, branch, safe⟩, hid⟩

end Paths.Scene
