import Burnside381.Odd.Medium.Ends97
import Burnside381.Odd.Step.Six97
import Burnside381.Odd.Step.Inside

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

/-!
# The medium runs in the pictures of `Odd/Step`

`misled_of`: a left line whose turn ends at a point `c` which it misreads is `Misled`. `no_left` is the picture `noLeft`, `no_left_turn` the picture `noLeftTurn` (6.5).
For (6.5) no count is needed: the line of the turn would read the end of one copy of the run and the letter behind it.
-/

namespace Paths.Scene.Measure
open Words (Per)
open Tight (dst)
open NoReturn (Separated)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : Observer C}
  {a b c t u z : Point C} {w : Int → A} {v : Nat} {P D U : List A} {k : Nat} {x s y h : Int}

/-- Two starts of one line on one path. -/
theorem same_word {g y y' : G} {n : Line O} {q : Int} {i j : Nat} {H H' : List A} (hi : O.d ≤ i) (hj : O.d ≤ j) (s₁ : Str O g y n q i H) (s₂ : Str O g y' n q j H') :
    H = H' := by
  have form : ∀ {t : G} {i : Nat} {H : List A}, O.d ≤ i → Str O g t n q i H → ∃ E, O.Pref (H ++ wpow n.V O.d ++ E) := by
    intro t i H hi st
    obtain ⟨T, e⟩ := st.word
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    have p := O.pref_pref (g⁻¹ * t)
    rw [e, wpow_add] at p
    exact ⟨wpow n.V r ++ T, by simpa only [List.append_assoc] using p⟩
  obtain ⟨E, p⟩ := form hi s₁
  obtain ⟨E', p'⟩ := form hj s₂
  exact Old.Pref.eq_before n.lapV p p' (mul_left_cancel (s₁.src.symm.trans s₂.src))

/-- The laps on `a → c` begin where the line of `X` begins, in front of the laps on `a → b`. -/
theorem run_to_c [Narrow O] (d : O.d = 6) {n : Line O} {q : Int} {m : Nat} {H : List A} (hm : 6 ≤ m) (st : Str O (C.pt a.1) (C.pt b.1) n q m H)
    (far : (n = C.ln X.1 ∧ raw X a + 40 ≤ raw X c) ∨ (n = (C.ln X.1).rev ∧ raw X c + 40 ≤ raw X a)) :
    ∃ q' H', Str O (C.pt a.1) (C.pt c.1) n q' 36 H' ∧ H'.length ≤ H.length := by
  have s6 := st.mono (show O.d ≤ m by omega)
  obtain ⟨T, wd⟩ := s6.word
  have bl : n.Block (C.pt a.1) (C.pt b.1) q O.d := ⟨_, _, by rw [wd, List.append_assoc], Line.end_of s6.phase wd s6.src⟩
  obtain ⟨r, A₀, ra⟩ := n.rev.exists_ray (C.pt a.1)
  obtain ⟨e, B₀, rb⟩ := n.exists_ray (C.pt b.1)
  obtain ⟨f, C₀, rc⟩ := n.exists_ray (C.pt c.1)
  obtain ⟨lo, hi⟩ := (Line.block_iff ra rb st.phase).mp bl
  have np := n.p_pos
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = n.up (-r) * n.p := ⟨_, rfl⟩
  have ph₀ : n.Phase q₀ := ⟨_, hq₀⟩
  have sp := n.up_spec (-r)
  have le : q₀ ≤ q := by rw [hq₀]; exact n.up_le_phase st.phase lo
  have dp : ∀ {m : Line O} {x : G} {i : Int} {W : List A}, m.IsRay x i W → Dep m (fun _ => x) i := fun h => ⟨0, fun _ _ => ⟨_, h⟩⟩
  -- 36 laps fit
  have room : q₀ + (36 : Nat) * n.p ≤ f := by
    rcases far with ⟨rfl, far⟩ | ⟨rfl, far⟩
    · obtain ⟨i, I, ri⟩ := (C.ln X.1).exists_ray (C.pt a.1)
      have wd := Narrow.three _ _ _ _ (dp ri) (dp ra)
      have e1 : raw X a = (C.ln X.1).up i := by unfold raw; rw [(point_dep X a).unique (dp ri)]
      have e2 : raw X c = (C.ln X.1).up f := by unfold raw; rw [(point_dep X c).unique (dp rc)]
      have s2 := (C.ln X.1).up_spec f
      unfold Line.width at wd
      have m1 := Int.mul_le_mul_of_nonneg_right (show (C.ln X.1).up (-r) + 37 ≤ (C.ln X.1).up f by omega) (show (0 : Int) ≤ (C.ln X.1).p by omega)
      rw [Int.add_mul] at m1
      omega
    · rw [Line.rev_rev] at ra
      obtain ⟨i, I, ri⟩ := (C.ln X.1).exists_ray (C.pt c.1)
      have wd := Narrow.three _ _ _ _ (dp ri) (dp rc)
      have e1 : raw X a = (C.ln X.1).up r := by unfold raw; rw [(point_dep X a).unique (dp ra)]
      have e2 : raw X c = (C.ln X.1).up i := by unfold raw; rw [(point_dep X c).unique (dp ri)]
      have s2 := (C.ln X.1).up_spec r
      have s3 := (C.ln X.1).up_spec (-f)
      unfold Line.width at wd
      rw [Line.rev_p] at *
      have m1 := Int.mul_le_mul_of_nonneg_right (show (C.ln X.1).up (-f) + 37 ≤ (C.ln X.1).up r by omega) (show (0 : Int) ≤ (C.ln X.1).p by omega)
      rw [Int.add_mul] at m1
      have k1 : (C.ln X.1).rev.up (-r) < 2 - (C.ln X.1).up r := by
        apply Int.lt_of_mul_lt_mul_right (a := ((C.ln X.1).p : Int)) _ (by omega)
        rw [Int.sub_mul]; omega
      have k2 := Int.mul_le_mul_of_nonneg_right (show (C.ln X.1).rev.up (-r) ≤ 1 - (C.ln X.1).up r by omega) (show (0 : Int) ≤ (C.ln X.1).p by omega)
      rw [Int.sub_mul, Int.one_mul] at k2
      omega
  have bc := Line.bridge ra rc ph₀ (by omega) room (show O.d ≤ 36 by omega)
  obtain ⟨H', sc⟩ := Str.of_shows (a := C.pt a.1) ⟨ph₀, 0, fun _ _ => bc⟩
  refine ⟨q₀, H', sc, ?_⟩
  -- the start on `a → b`
  obtain ⟨j, hj⟩ : ∃ j : Nat, q = q₀ + j * n.p := by
    obtain ⟨x₁, h₁⟩ := ph₀
    obtain ⟨x₂, h₂⟩ := id st.phase
    have : x₁ ≤ x₂ := Int.le_of_mul_le_mul_right (by omega : x₁ * (n.p : Int) ≤ x₂ * n.p) (by omega)
    exact ⟨(x₂ - x₁).toNat, by rw [show (((x₂ - x₁).toNat : Nat) : Int) = x₂ - x₁ by omega, Int.sub_mul]; omega⟩
  have bb := Line.bridge ra rb ph₀ (by omega) (k := j + O.d) (by rw [Int.natCast_add, Int.add_mul]; omega) (by omega)
  obtain ⟨H₀, sb⟩ := Str.of_shows (a := C.pt a.1) ⟨ph₀, 0, fun _ _ => bb⟩
  have e₀ : H' = H₀ := same_word (by omega) (by omega) sc sb
  obtain ⟨T₀, w₀⟩ := sb.word
  have late : Str O (C.pt a.1) (C.pt b.1) n q O.d (H₀ ++ wpow n.V j) := by
    refine ⟨st.phase, ⟨T₀, by rw [w₀, wpow_add]; simp only [List.append_assoc]⟩, ?_⟩
    have := n.vtx_sg (by have : (0 : Int) ≤ (j : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
                         omega : q₀ ≤ q₀ + (j : Int) * n.p)
    rw [n.sg_phase ph₀ j rfl, ← hj, sb.src, mul_assoc, ← S.ev_append] at this
    exact this
  have := same_word (show O.d ≤ m by omega) (Nat.le_refl _) st late
  rw [e₀, this, List.length_append]; omega

/-- The prices do not depend on how the lowest gate is written. -/
theorem policy_lap [Ungapped O] (d : 6 ≤ O.d) {l l' : Nat} (e : l = l') (h : 3 * O.d ≤ l + 2) (h' : 3 * O.d ≤ l' + 2) :
    (LapD.policy C l d h).lap = (LapD.policy C l' d h').lap := by subst e; rfl

/-- **A left line with a turn that ends at a misread point.** -/
theorem misled_of [Ungapped O] [Narrow O] (K : Policy C) (d : O.d = 6) (eK : K.lap = (policy97 C d).lap) (hh : 48 ≤ h) (l : LeftLine 26 a b P X)
    (q : (views111 K).Spent h a b X c) : Misled C d X a b c P := by
  obtain ⟨n, o, H, way, st, low⟩ := l
  have far : h < dst (K.lap X.1 a.1) (K.lap X.1 c.1) := q.far
  have off : (K.lap X.1 a.1 < K.lap X.1 b.1 ∧ K.lap X.1 b.1 < K.lap X.1 c.1) ∨ (K.lap X.1 c.1 < K.lap X.1 b.1 ∧ K.lap X.1 b.1 < K.lap X.1 a.1) := q.off
  have ca := point_cost10 K X a
  have cb := point_cost10 K X b
  have cc := point_cost10 K X c
  obtain ⟨o1, o2⟩ := ordered (X := X) (show O.d ≤ 26 by omega) st
  have side : (n = C.ln X.1 ∧ raw X a + 40 ≤ raw X c) ∨ (n = (C.ln X.1).rev ∧ raw X c + 40 ≤ raw X a) := by
    unfold dst at far
    rcases way with e | e
    · have := o1 e; exact .inl ⟨e, by omega⟩
    · have := o2 e; exact .inr ⟨e, by omega⟩
  obtain ⟨q', H', st', le⟩ := run_to_c (X := X) d (by decide) st side
  refine ⟨n, q', H', way, st', by omega, ?_⟩
  rw [← eK]; omega

/-- The run of largest period, in the copy whose first letter lies in the third lap. -/
theorem third_spot {g g' : G} (T : Stage R g g' P w v D) (run : ∃ U t, RoundRun97 R w v U 16 t) :
    ∃ U k x s y, Spot R w v U k x s y ∧ 2 * (v : Int) < x ∧ y < 4 * v := by
  have L := T.late
  have vp := L.v_pos
  obtain ⟨U, k, s₁, pk⟩ := peak run T.cap
  obtain ⟨x₁, y₁, sp₁⟩ := pk.spot
  have u0 := sp₁.pos
  have sz := sp₁.size
  have fits := sp₁.fits
  have k16 := Nat.mul_le_mul_right U.length sp₁.size
  obtain ⟨j, j1, j2⟩ := nextTurn97 (2 * v + 1 - x₁) v vp
  refine ⟨U, k, _, _, _, sp₁.shift L.per j, by omega, ?_⟩
  have sp := sp₁.shift L.per j
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  apply Int.lt_of_not_ge
  intro bad
  refine lap_no_border97 (w := w) (s := 3 * v) (k := v) (i := v - U.length) R (by rw [L.lap_at]; exact L.lap) (by omega) (by omega) ?_
  apply seg_congr
  intro i hi
  rw [sp.per (3 * v + i) (by omega) (by omega)]
  congr 1; omega

theorem spot_block {g g' : G} (T : Stage R g g' P w v D) (sp : Spot R w v U k x s y) (x0 : 0 < x) (y6 : y ≤ 6 * v) {sn : Nat} (hsn : (sn : Int) = s) (i : Nat) (hi : i + 6 ≤ k) :
    Six6 O w v U (sn + i * U.length) := by
  have yl := sp.yl
  have e := Nat.mul_le_mul_right U.length hi
  rw [Nat.add_mul] at e
  refine ⟨R.cur_lap U sp.cur, by omega, ?_⟩
  have := sp.part (i := i) (j := 6) hi
  rw [← this]; congr 1; omega

/-- **(6.1) from the right**, in the places seen from the left: `c → b` does not contain the last 11 laps of the copy. -/
theorem right_out [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) (right : Misled C d Z b a c (S.winv D)) {sn : Nat} (hsn : (sn : Int) = s) :
    ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) (6 * v - (sn + (k - 16) * U.length + 5 * U.length)) := by
  have sz := sp.size
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have spr := (sp.reverse).shift (reversed_late T.late).per 6
  have lw := S.length_winv U
  have ek : k * U.length = (k - 16) * U.length + 16 * U.length := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨L₀, q, H, way, st, low, ne⟩ := right
  exact one_side_left fr d full mv T.flip spr (by omega) (by omega) way st low ne (by rw [lw]; omega)

/-- **The picture `noLeft`:** the start `u` shows at most the first copy, so it is not misread from the right. -/
theorem no_left [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) (left : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (v + 1))
    (right : Misled C d Z b a u (S.winv D)) : False := by
  have sz := sp.size
  have xs := sp.xs
  have vp := T.late.v_pos
  obtain ⟨sn, hsn⟩ : ∃ sn : Nat, (sn : Int) = s := ⟨s.toNat, by omega⟩
  have out := right_out fr d full mv T sp x2 y4 right hsn
  exact left (((T.either fr d (spot_block T sp (by omega) (by omega) hsn (k - 16) (by omega)) (C.pt u.1)).resolve_right out).mono (by omega))

/-- **(6.5), the picture `noLeftTurn`.** -/
theorem no_left_turn [Ungapped O] (fr : Framed O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) (left : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (v + 1))
    (right : Misled C d Z b a c (S.winv D)) (ends : BridgeEnds R (C.pt a.1) (C.pt b.1) (C.pt u.1) (C.pt c.1)) : False := by
  have L := T.late
  have sz := sp.size
  have u0 := sp.pos
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have vp := L.v_pos
  obtain ⟨sn, hsn⟩ : ∃ sn : Nat, (sn : Int) = s := ⟨s.toNat, by omega⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Nat, (s₁ : Int) = s + -1 * v := ⟨(s + -1 * v).toNat, by omega⟩
  have sp1 := sp.shift L.per (-1)
  have out := right_out fr d full mv T sp x2 y4 right hsn
  obtain ⟨n, cn, e1, e2⟩ := ends
  have rem : Remote2 O n (C.pt a.1) (C.pt b.1) (C.pt u.1) (C.pt c.1) := ⟨e1, e2⟩
  have m := spot_block T sp1 (by omega) (by omega) hs₁ 0 (by omega)
  have q := spot_block T sp (by omega) (by omega) hsn (k - 16) (by omega)
  have f1 := m.fit
  have f2 := q.fit
  have ek : k * U.length = (k - 16) * U.length + 16 * U.length := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨δ, on⟩ := T.reads fr d (n := n) m q (by omega) (rem.left T (by omega) fun h => left (h.mono (by omega))) (rem.right T (by omega) out)
  exact sp1.clash_right d cn (i := 5) (by omega) (fun j h1 h2 => on j (by omega) (by omega))

end Paths.Scene.Measure
