import InfiniteBurnside.Odd.Medium.Left97
import InfiniteBurnside.Odd.Short.RayContact

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

/-!
# (6.2) and (6.3): the medium runs, with one point between the left and the right side

`Misled X a b c P`: the observer `X` has 34 laps on `a → c`, they begin at the beginning `P` of the strip or before, and it reads b and c differently.
`left_part`: then, if c shows the first lap of the run `B*`, but not lap 11, there is the line of `left_line`. All three positions of the deciding end are covered.
`medium`: no point is misread from both sides, if the longest run of the strip has 15 to 24 laps.
-/

namespace Paths.Scene.Measure
open Words (Per)
open Clock
open NoReturn (Separated)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X : Observer C}
  {a b c : Point C} {w : Int → A} {v : Nat} {P D U : List A} {β m k : Nat} {o x s y : Int} {g : G}

local notation "𝕋" => tree X.property
local notation "Λ" => Gates.law97.law

/-- The first copy is visible: its line, where b leaves `X`, and the periods of the lines that run on. -/
theorem visible_row [Ungapped O] (d : O.d = 6) (full : C.Full)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) (V : ClockSight X.2 (address X b) w v o β g) (vis : β ≤ x - 2 * v - 1) :
    ∃ n₂ : C.Dir X.1, (𝕋).p n₂ = U.length ∧ (𝕋).cut n₂ 9 = o + s - 2 * v + 9 * U.length ∧
      (𝕋).D (address X b) ≤ o + s - 2 * v + 10 * U.length ∧
      ∀ R, R ≠ n₂ → (𝕋).agree (address X b) ((𝕋).e R) (Gates.L 𝕋 Λ R) → Gates.L 𝕋 Λ R ≤ o + 5 * v →
        (𝕋).agree (address X b) ((𝕋).e R) (o + s - 2 * v + 9 * U.length) → (𝕋).p R ≤ U.length := by
  have per := V.late.per
  have vp := V.late.v_pos
  have u0 := sp.pos
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k16 := Nat.mul_le_mul_right U.length sp.size
  have sp2 := sp.shift per (-2)
  obtain ⟨n₂, hV₂, ha₂, hσ₂, _, on₂⟩ := sp2.dir V d full (by omega) (by omega)
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p : Int) = _; rw [← n₂.1.length_V, hV₂]
  have cut : ∀ i : Int, (𝕋).cut n₂ i = o + (s + -2 * v) + i * U.length := by intro i; unfold Tree.cut; rw [ha₂, p₂]
  have d6 := d97 (C := C) d X.2
  refine ⟨n₂, p₂, by rw [cut]; omega, ?_, ?_⟩
  · have off : (𝕋).D ((𝕋).e n₂) < (𝕋).cut n₂ (𝕋).d := (𝕋).off n₂
    rw [d6, cut] at off
    have := (𝕋).dep _ _ _ ((𝕋).symm _ _ _ on₂) (show (𝕋).D ((𝕋).e n₂) < _ by omega)
    omega
  · intro R nR onR le q
    have lo : o + β ≤ (𝕋).a R := by
      apply Int.le_of_not_gt
      intro lt
      have st := (𝕋).start R
      have s2 := (𝕋).start n₂
      refine (𝕋).only n₂ R (o + s - 2 * v + 9 * U.length) 0 (Ne.symm nR) (Gates.swap (Gates.down on₂ (by omega)) q) (Int.le_refl _) (by omega) ?_
      have := cut 6
      unfold Tree.cut at this
      rw [d6, Int.zero_add]; omega
    have := window_big V R onR d le lo sp.longest
    show (R.1.p : Int) ≤ _
    omega

/-- `X` reads b and c differently, and 34 of its laps lie on `a → c`, beginning in front of the strip. -/
def Misled (C : Scene R α) [Ungapped O] (d : O.d = 6) (X : Observer C) (a b c : Point C) (P : List A) : Prop :=
  ∃ (L₀ : Line O) (q : Int) (H : List A), C.Way X.1 L₀ ∧ Str O (C.pt a.1) (C.pt c.1) L₀ q 34 H ∧ H.length ≤ P.length ∧
    (policy97 C d).lap X.1 b.1 ≠ (policy97 C d).lap X.1 c.1

/-- **The line on which the misread point parts, for every position of the deciding end.** -/
theorem left_part [Ungapped O] (fr : Framed O) (sep : Separated O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) (mis : Misled C d X a b c P)
    {M N : Nat} (hM : (M : Int) = s + U.length) (hN : (N : Int) = s + 11 * U.length)
    (one : Rch O (C.pt a.1) P w (C.pt c.1) M) (out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) N) :
    ∃ n : C.Dir X.1, Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) M n.1 := by
  obtain ⟨L₀, q, H, way, st, low, ne⟩ := mis
  have L := T.late
  have base := T.base
  have per := L.per
  have vp := L.v_pos
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k16 := Nat.mul_le_mul_right U.length sp.size
  have p0 := L₀.p_pos
  have ne := value_ne d ne
  have sp2 := sp.shift per (-2)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Nat, (s₀ : Int) = s + -2 * v := ⟨(s + -2 * v).toNat, by omega⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Nat, e₀ = s₀ + k * U.length := ⟨_, rfl⟩
  have reach_c : Rch O (C.pt a.1) P w (C.pt c.1) e₀ := one.mono (by omega)
  have stop : (H.length : Int) + ((34 * L₀.p : Nat) : Int) < P.length + (s + -2 * v) + ((6 * U.length : Nat) : Int) := by
    apply Int.lt_of_not_ge
    intro le
    exact sp2.clash d (way.cur X.2) fun i h1 h2 => onWord st (one.mono (show e₀ ≤ M by omega)) (by omega) (by omega) (by omega) (by omega)
  -- the run of the observer lies on every path that shows the first copy
  have mvst : ∀ {y : G} {m : Nat} {T' : List A}, O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T') → e₀ ≤ m → Str O (C.pt a.1) y L₀ q 34 H := by
    intro y m T' wy le
    exact st.move reach_c ((show Rch O (C.pt a.1) P w y m from ⟨T', wy⟩).mono le) (by omega)
  have stb := mvst base (by omega)
  have near_b := view_near d stb low base
  rcases way with way | way
  · -- the deciding end lies on the side of a
    subst way
    obtain ⟨o, V⟩ := near_b.sight L (by omega)
    obtain ⟨n₂, p₂, at₂, low', small⟩ := visible_row d full sp x2 y4 V (by omega)
    exact left_line d full T sp x2 y4 (by omega) V (fun y m T' wy le => view_near d (mvst wy (by omega)) low wy) n₂ p₂ (r₂ := 9) (by decide) at₂ low' small
      (fun hin => third_visible fr d full mv sp x2 y4 V (by omega) hin) ne hM hN one out
  · have rl : L₀.rev = C.ln X.1 := by rw [way, Line.rev_rev]
    have cl : R.Cur L₀.V := by
      have := (show C.Way X.1 L₀ from .inr way).cur X.2; exact this
    have sees : ∀ y m T', O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T') → s - 2 * v + ((k * U.length : Nat) : Int) ≤ m →
        View (C.ln X.1) (C.pt a.1 * S.ev P) w (s₀ + 9 * U.length) m T' y := by
      intro y m T' wy le
      have := view_far fr d full cl sp2 (by omega) hs₀ (mvst wy (by omega)) low wy (by omega)
      rwa [rl] at this
    have far_b := sees (C.pt b.1) (6 * v) D base (by omega)
    have near := near_b
    rw [way] at near
    have hb : s₀ + 9 * U.length ≤ 2 * v := by omega
    obtain ⟨o, V⟩ := far_b.sight L hb
    by_cases hid : ∃ r : Nat, (r : Int) = x - 2 * v - 1 ∧ View (C.ln X.1) (C.pt a.1 * S.ev P) w r (6 * v) D (C.pt b.1)
    · obtain ⟨r, hr, vr⟩ := hid
      obtain ⟨o', V'⟩ := vr.sight L (by omega)
      have := same_place L V V' far_b vr hb (by omega)
      rw [← this] at V'
      obtain ⟨n₂, p₂, at₂, low', small⟩ := visible_row d full sp x2 y4 V' (by omega)
      exact left_line d full T sp x2 y4 (by omega) V sees n₂ p₂ (r₂ := 9) (by decide) at₂ low' small
        (fun hin => third_visible fr d full mv sp x2 y4 V' (by omega) hin) ne hM hN one out
    · obtain ⟨f, fV, fk, fP, _⟩ := sp2.tile d full base hs₀ (by omega)
      have nx := away d (.inr way) sp2 (by omega) hs₀ stb low (by omega) f fV fk fP
      let n₂ : C.Dir X.1 := ⟨f.B.L, f.X.1, f.X.2, distinct nx, f.way⟩
      have vt : f.B.L.vtx f.B.q = C.pt a.1 * S.ev P * S.ev (sg w 0 (s - 2 * v)) := by
        rw [f.B.src, fP, S.ev_append, ← mul_assoc, ← sg_eq_seg, Int.zero_add, hs₀]
        congr 3
      have hid' : ∀ r : Nat, (r : Int) = x - 2 * v - 1 → ¬ View (C.ln X.1) (C.pt a.1 * S.ev P) w r (6 * v) D (C.pt b.1) := fun r hr vr => hid ⟨r, hr, vr⟩
      obtain ⟨i, at₂, on₂, only⟩ := hidden_only fr d full mv sp x2 y4 (by omega) V near far_b hid' n₂ fV (q₂ := f.B.q) f.B.phase vt
      have p₂ : (𝕋).p n₂ = U.length := by show (f.B.L.p : Int) = _; rw [← f.B.L.length_V, fV]
      have lapU : seg w ((s₀ + 9 * U.length : Nat) : Int) U.length = U := by
        have := sp2.part (i := 9) (j := 1) (by omega)
        rw [Nat.one_mul, show wpow U 1 = U by simp [wpow]] at this
        rw [show ((s₀ + 9 * U.length : Nat) : Int) = s + -2 * v + ((9 * U.length : Nat) : Int) by omega]; exact this
      have out_b := exit_low (X := X) (a := a) (b := b) sep L (L := L₀) (k := 34) (by omega) rl stb base V far_b hb sp.cur lapU (by omega)
      refine left_line d full T sp x2 y4 (by omega) V sees n₂ p₂ (r₂ := i) (by omega) (by rw [at₂]; omega) (by omega) ?_
        (fun hin => third_hidden fr d full mv sp x2 y4 (by omega) V near far_b hid' n₂ fV (q₂ := f.B.q) f.B.phase vt hin) ne hM hN one out
      intro R nR onR le _
      have sR := only R onR le nR
      have aR := (𝕋).start R
      have := window_big V R onR d le (by omega) sp.longest
      show (R.1.p : Int) ≤ _
      omega

/-- A condition on the beginning of the ways to the far points of a line holds in the end, or fails in the end. -/
theorem settle (n : Line O) (a : G) (W : List A) :
    (∃ p : Nat, ∀ i, p ≤ i → W <+: O.pref (a⁻¹ * n.back i)) ∨ ∃ p : Nat, ∀ i, p ≤ i → ¬ W <+: O.pref (a⁻¹ * n.back i) := by
  obtain ⟨p, h⟩ := stable_tail97 n a (S.winv W)
  have e : ∀ i, (W <+: O.pref (a⁻¹ * n.back i)) ↔ S.winv W <:+ n.far i a := by
    intro i
    have : n.far i a = S.winv (O.pref (a⁻¹ * n.back i)) := by unfold Line.far; rw [reflect O a (n.back i)]
    rw [this]; exact Tile.inv_end.symm
  by_cases c : S.winv W <:+ n.far p a
  · exact .inl ⟨p, fun i hi => (e i).mpr ((h i hi).mpr c)⟩
  · exact .inr ⟨p, fun i hi x => c ((h i hi).mp ((e i).mp x))⟩

theorem rch_front {a y : G} {m : Nat} : Rch O a P w y m ↔ P ++ seg w 0 m <+: O.pref (a⁻¹ * y) :=
  ⟨fun ⟨T, e⟩ => ⟨T, by rw [e]; simp only [List.append_assoc]⟩, fun ⟨T, e⟩ => ⟨T, by rw [← e]; simp only [List.append_assoc]⟩⟩

/-- The line of the left side is seen from the back end of the line of the right side. -/
theorem parts_shows [Ungapped O] (d : O.d = 6) {a b c : G} (T : Stage R a b P w v D) {n n' : Line O} {M N : Nat} (cn : R.Cur n.V) (pt : Parts O w v P a b c M n)
    (out : ¬ Rch O a P w c N) (hN : N ≤ 6 * v) (sees : ∃ p : Nat, ∀ i, p ≤ i → Rch O a P w (n'.back i) N) : ∃ q, Line.Shows n'.back n q 6 c := by
  obtain ⟨_, q, H, st, six⟩ := pt
  obtain ⟨Tg, wg⟩ := st.word
  let f : Tile O a c := ⟨n, q, 15, H, Tg, st.phase, wg, st.src⟩
  obtain ⟨p, sees⟩ := sees
  have hde : O.d = O.e + 1 := rfl
  have cl : f.closes n'.back 6 := by
    refine ⟨p, fun i hi => (f.split93 R d cn (by exact Nat.le_refl _) (j:=6) rfl (n'.back i)).resolve_left ?_⟩
    intro fr6
    have fr6 : H ++ wpow n.V 6 <+: O.pref (a⁻¹ * n'.back i) := fr6
    have to := rch_front.mp (sees i hi)
    rcases List.prefix_or_prefix_of_prefix fr6 to with h | h
    · exact six (h.trans (rch_front.mp (T.reach.mono hN)))
    · apply out
      apply rch_front.mpr
      refine (h.trans ?_)
      exact f.less (show 6 ≤ 15 by decide) f.front_base
  exact ⟨_, f.through cl f.front_base (Nat.le_refl 15) (show 6 ≤ 15 by decide) (m := 6) (Nat.le_refl (15 + 6)) (by omega)⟩

/-- Remaining boundary in (6.3). The opposite orientation is obtained by reversal. -/
def Edge93 (C : Scene R α) [Ungapped O] (d : O.d = 6) : Prop :=
  ∀ {a b c : Point C} {X Z : Observer C} {w : Int → A} {v : Nat} {P D U : List A} {x s y : Int} {r : Nat},
  Stage R (C.pt a.1) (C.pt b.1) P w v D → Spot R w v U 15 x s y →
  2 * (v : Int) < x → y < 4 * v → Misled C d X a b c P → Misled C d Z b a c (S.winv D) →
  (r : Int) = s + 10 * U.length → ¬ Rch O (C.pt a.1) P w (C.pt c.1) r

/-- **Medium runs.** Let `a → b` contain six copies of a later lap whose longest run has 15 to 24 laps. Then no point is misread by an observer from the left and by one from the right. -/
theorem medium [Ungapped O] (fr : Framed O) (sep : Separated O) (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (edge : Edge93 C d)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (run : ∃ U t, RoundRun97 R w v U 15 t) {X Z : Observer C}
    (left : Misled C d X a b c P) (right : Misled C d Z b a c (S.winv D)) : False := by
  have L := T.late
  have vp := L.v_pos
  have per := L.per
  obtain ⟨U, k, s₁, pk⟩ := peak run T.cap
  obtain ⟨x₁, y₁, sp₁⟩ := pk.spot
  have u0 := sp₁.pos
  have sz := sp₁.size
  have fits := sp₁.fits
  have k16 := Nat.mul_le_mul_right U.length sp₁.size
  -- the copy whose first letter lies in the third lap
  obtain ⟨j, j1, j2⟩ := nextTurn97 (2 * v + 1 - x₁) v vp
  have sp := sp₁.shift per j
  obtain ⟨x, hx⟩ : ∃ x, x = x₁ + j * v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = s₁ + j * v := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = y₁ + j * v := ⟨_, rfl⟩
  rw [← hx, ← hs, ← hy] at sp
  have x2 : 2 * (v : Int) < x := by omega
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have y4 : y < 4 * v := by
    apply Int.lt_of_not_ge
    intro bad
    refine lap_no_border97 (w := w) (s := 3 * v) (k := v) (i := v - U.length) R (by rw [L.lap_at]; exact L.lap) (by omega) (by omega) ?_
    apply seg_congr
    intro i hi
    rw [sp.per (3 * v + i) (by omega) (by omega)]
    congr 1; omega
  obtain ⟨sn, hsn⟩ : ∃ sn : Nat, (sn : Int) = s := ⟨s.toNat, by omega⟩
  have lw := S.length_winv U
  have block : ∀ i, i + 6 ≤ k → Six6 O w v U (sn + i * U.length) := by
    intro i hi
    have e := Nat.mul_le_mul_right U.length hi
    rw [Nat.add_mul] at e
    refine ⟨R.cur_lap U sp.cur, by omega, ?_⟩
    have := sp.part (i := i) (j := 6) hi
    rw [← this]; congr 1; omega
  -- the mirror image
  have spr := (sp.reverse).shift (reversed_late L).per 6
  obtain ⟨s', hs'⟩ : ∃ s' : Int, s' = -(s + ((k * U.length : Nat) : Int)) + 6 * v := ⟨_, rfl⟩
  rw [← hs'] at spr
  obtain ⟨M, hM⟩ : ∃ M : Nat, M = sn + U.length := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Nat, N = sn + 11 * U.length := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M' : Nat, (M' : Int) = s' + U.length := ⟨(s' + U.length).toNat, by omega⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Nat, (N' : Int) = s' + 11 * U.length := ⟨(s' + 11 * U.length).toNat, by omega⟩

  have ek : k * U.length = (k - 1) * U.length + U.length := by
    conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have outL : ¬ Rch O (C.pt a.1) P w (C.pt c.1) N := by
    obtain ⟨L₀, q, H, way, st, low, ne⟩ := left
    exact one_side_left fr d full mv T sp x2 y4 way st low ne (by omega)
  have outR : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) N' := by
    obtain ⟨L₀, q, H, way, st, low, ne⟩ := right
    exact one_side_left fr d full mv T.flip spr (by omega) (by omega) way st low ne (by rw [lw]; omega)
  let l := min N (sn + (k - 6) * U.length + U.length)
  let r := min N' (6 * v - (sn + 5 * U.length))
  have l1 : l ≤ N := Nat.min_le_left _ _
  have r1 : r ≤ N' := Nat.min_le_left _ _
  have l2 : l ≤ sn + (k - 6) * U.length + U.length := Nat.min_le_right _ _
  have r2 : r ≤ 6 * v - (sn + 5 * U.length) := Nat.min_le_right _ _
  have e6 : (k - 6) * U.length + 5 * U.length = (k - 1) * U.length := by rw [← Nat.add_mul]; congr 1; omega
  have both : ¬ Rch O (C.pt a.1) P w (C.pt c.1) l ∧ ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) r := by
    by_cases k15 : k = 15
    · subst k
      have a' : Misled C d X a b c (S.winv (S.winv P)) := by rw [S.winv_winv]; exact left
      exact ⟨edge T sp x2 y4 left right (by simp only [l, Nat.min_def]; split <;> omega),
        edge T.flip spr (by omega) (by omega) right a' (by rw [lw]; simp only [r, Nat.min_def]; split <;> omega)⟩
    · have pos := Nat.mul_le_mul_right U.length (show 16 ≤ k by omega)
      exact ⟨fun g => outL (g.mono (by unfold l; omega)), fun g => outR (g.mono (by unfold r; omega))⟩
  have oneR : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) M' :=
    ((T.either fr d (block (k-6) (by omega)) (C.pt c.1)).resolve_left (fun h => both.1 (h.mono l2))).mono (by omega)
  have oneL : Rch O (C.pt a.1) P w (C.pt c.1) M :=
    ((T.either fr d (block 0 (by omega)) (C.pt c.1)).resolve_right (fun h => both.2 (h.mono (by omega)))).mono (by omega)
  obtain ⟨n, pn⟩ := left_part (X := X) fr sep d full mv T sp x2 y4 left (M := M) (N := N) (by omega) (by omega) oneL outL
  obtain ⟨n', pn'⟩ := left_part (X := Z) fr sep d full mv T.flip spr (by omega) (by omega) right (M := M') (N := N') (by rw [lw]; omega) (by rw [lw]; omega) oneR outR
  -- the back ends in the long run
  have endL : ∃ p : Nat, ∀ i, p ≤ i → ¬ Rch O (C.pt a.1) P w (n.1.back i) M := by
    rcases settle (O := O) n.1 (C.pt a.1) (P ++ seg w 0 M) with ⟨p, h⟩ | ⟨p, h⟩
    · exact absurd ⟨p, fun i hi => rch_front.mpr (h i hi)⟩ pn.1
    · exact ⟨p, fun i hi x => h i hi (rch_front.mp x)⟩
  have endR : ∃ p : Nat, ∀ i, p ≤ i → ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (n'.1.back i) M' := by
    rcases settle (O := O) n'.1 (C.pt b.1) (S.winv D ++ seg (rv S.bar w) 0 M') with ⟨p, h⟩ | ⟨p, h⟩
    · exact absurd ⟨p, fun i hi => rch_front.mpr (h i hi)⟩ pn'.1
    · exact ⟨p, fun i hi x => h i hi (rch_front.mp x)⟩
  have sR : ∃ p : Nat, ∀ i, p ≤ i → Rch O (C.pt a.1) P w (n'.1.back i) l := by
    obtain ⟨p, h⟩ := endR
    refine ⟨p, fun i hi => ((T.either fr d (block (k - 6) (by omega)) (n'.1.back i)).resolve_right fun x => h i hi (x.mono ?_)).mono ?_⟩ <;> omega
  have sL : ∃ p : Nat, ∀ i, p ≤ i → Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (n.1.back i) r := by
    obtain ⟨p, h⟩ := endL
    refine ⟨p, fun i hi => ((T.either fr d (block 0 (by omega)) (n.1.back i)).resolve_left fun x => h i hi (x.mono ?_)).mono ?_⟩ <;> omega
  obtain ⟨q₁, sh⟩ := parts_shows d T n.cur pn both.1 (by omega) sR
  obtain ⟨q₂, sh'⟩ := parts_shows d T.flip n'.cur pn' both.2 (by omega) sL
  rw [← d] at sh sh'
  have same : n.1 = n'.1 := Scene.directed_contact (L := n) (M := n') sh sh'
  -- the two back ends are one
  obtain ⟨p, h⟩ := endL
  obtain ⟨p', h'⟩ := endR
  rw [← same] at h'
  rcases T.either fr d (block 0 (by omega)) (n.1.back (p + p')) with x | x
  · exact h _ (by omega) (x.mono (by omega))
  · exact h' _ (by omega) (x.mono (by omega))

end Paths.Scene.Measure
