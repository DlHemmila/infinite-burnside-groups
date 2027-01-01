import Burnside381.Odd.Medium.Work97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

/-!
# (6.4): a line between the two observers, seen by both

`Y` has 17 laps on `a → b`, and its front end leaves `b → a` before the last 11 laps of the copy of the run. `B₂` is the copy in front.

* `late_start`: the laps of `Y` begin behind lap `k - 6` of `B₂`.
* `stand`: the far points of a line `X` and the point `a` leave `Y` at the same place, if `a → Y` shows six laps of `B₂`, `a → X` not the first one, and `Y → a` leaves `Y` before it
  comes to lap 6. So the part from `Y` up to lap 6 of `B₂` is common.
* `sight_a`: this holds for both ends of `Y`. For the back end (O) is used. So the sight of `X` on `Y` is the departure of `a`, without any error.
-/

namespace Paths.Scene.Measure
open Words (Per)
open Tight (dst)
open NoReturn (Separated)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : Observer C}
  {a b c t u z : Point C} {w : Int → A} {v : Nat} {P D U : List A} {k : Nat} {x s y h : Int} {g g' : G}

/-- From far back on a line its laps are not met again on the way to its own back end. -/
theorem no_run_back {n : Line O} {q : Int} {i : Nat} {H : List A} (hi : O.d ≤ i) (st : Str O g g' n q i H) :
    ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ H ++ wpow n.V i <+: O.pref (g⁻¹ * n.back l) := by
  let f := tileOf st
  obtain ⟨l₀, cl⟩ := f.homeR97 (show O.d ≤ i from hi)
  refine ⟨l₀, fun l hl fr => ?_⟩
  obtain ⟨E, F, e1, _⟩ := f.cross (cl l hl) (show f.front i (n.back l) from fr) (Nat.le_refl i) (Nat.le_refl i) (m := O.d) (by show i + O.d ≤ i + i; omega) (Nat.le_refl _)
  have e1 : O.pref ((n.back l)⁻¹ * n.back l) = E ++ wpow f.L.V O.d ++ F := e1
  rw [show (n.back l)⁻¹ * n.back l = 1 by group, O.pref_one] at e1
  have := congrArg List.length e1
  rw [List.length_append, List.length_append, length_wpow, f.L.length_V] at this
  have m := Nat.mul_pos O.d_pos f.L.p_pos
  simp only [List.length_nil] at this
  omega

/-- A line whose front end shows the strip through the end of a copy of the run begins behind lap `k - 6` of this copy. -/
theorem late_start (d : O.d = 6) (sp : Spot R w v U k x s y) {s₁ N : Nat} (hs : (s₁ : Int) = s) (yN : y < N) {m : Line O} (cm : R.Cur m.V)
    (plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O g P w (m.rev.back l) N) {q : Int} {i : Nat} {H : List A} (hi : 6 ≤ i) (st : Str O g g' m q i H) :
    P.length + s₁ + (k - 6) * U.length < H.length := by
  apply Nat.lt_of_not_ge
  intro low
  obtain ⟨l₀, plus⟩ := plus
  obtain ⟨T, wd⟩ := (st.mono (show O.d ≤ i by omega)).word
  obtain ⟨j₁, hj⟩ := Line.to_end st.phase wd st.src (P.length + N)
  obtain ⟨r, r1, _, _, pr⟩ := hj (j₁ + l₀) (by omega)
  have st' : Str O g (m.rev.back (j₁ + l₀)) m q r H := ⟨st.phase, ⟨_, pr⟩, st.src⟩
  have rp : r ≤ r * m.p := Nat.le_mul_of_pos_right r m.p_pos
  have sz := sp.size
  exact sp.clash_right d cm (i := k - 6) (by omega) fun j h1 h2 => onWord st' (plus _ (by omega)) (by omega) (by omega) (by omega) (by omega)

/-- **The far points of `X` leave the line where `a` does.** -/
theorem stand (fr : Framed O) (d : O.d = 6) (full : C.Full) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U k x s y) {s₁ : Nat} (hs : (s₁ : Int) = s)
    (fit : s₁ + k * U.length ≤ 6 * v) {M : Line O} {xs : Nat → G} {e e' : Int} {A₁ : List A} (ra : M.IsRay (C.pt a.1) e A₁) (dx : Dep M xs e')
    (toM : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O (C.pt a.1) P w (M.back l) (s₁ + 6 * U.length))
    (noX : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ¬ Rch O (C.pt a.1) P w (xs j) (s₁ + U.length)) (long : P.length + s₁ + 5 * U.length < A₁.length) : e = e' := by
  have sz := sp.size
  have k6 := Nat.mul_le_mul_right U.length (show 6 ≤ k by omega)
  have hde : O.d = O.e + 1 := rfl
  obtain ⟨l₀, toM⟩ := toM
  obtain ⟨j₀, noX⟩ := noX
  obtain ⟨j₁, dx⟩ := dx
  obtain ⟨Rj, rx⟩ := dx (j₀ + j₁) (by omega)
  have noX := noX (j₀ + j₁) (by omega)
  obtain ⟨l, hl, ⟨le1, f1⟩, ⟨le2, f2⟩⟩ := ra.at₂ rx l₀
  obtain ⟨f, fV, fk, fP, _⟩ := sp.tile d full T.base hs fit
  have pU : f.B.L.p = U.length := by rw [← f.B.L.length_V, fV]
  have lP : f.B.P.length = P.length + s₁ := by rw [fP, List.length_append, length_seg]
  have st6 := f.B.str.mono (show 6 ≤ f.B.k by omega)
  have st6 := st6.move (T.reach.mono (show s₁ + 6 * U.length ≤ 6 * v by omega)) (toM l hl) (by rw [lP, pU]; omega)
  obtain ⟨T', wd⟩ := st6.word
  let f6 : Tile O (C.pt a.1) (M.back l) := ⟨f.B.L, f.B.q, 6, f.B.P, T', f.B.phase, wd, f.B.src⟩
  have rear := (f6.split fr (i := 1) (j := 1) (by decide) (by decide) (by show 1 + 1 + O.e ≤ 6 + 1; omega) (xs (j₀ + j₁))).resolve_left (by
    rintro ⟨T₂, e2⟩
    apply noX
    have e2 : (f.B.P ++ wpow f.B.L.V 1) ++ T₂ = O.pref ((C.pt a.1)⁻¹ * xs (j₀ + j₁)) := e2
    have one : seg w s₁ U.length = U := by
      have := sp.part (i := 0) (j := 1) (by omega)
      rw [Nat.one_mul, show wpow U 1 = U by simp [wpow]] at this
      have e0 : s + ((0 * U.length : Nat) : Int) = s₁ := by omega
      rwa [e0] at this
    refine ⟨T₂, ?_⟩
    rw [← e2, fP, fV, show wpow U 1 = U by simp [wpow], seg_add, Int.zero_add, one]; simp only [List.append_assoc])
  obtain ⟨E, hE⟩ := rear
  have hE : E ++ (wpow f.B.L.V 1 ++ T') = O.pref ((xs (j₀ + j₁))⁻¹ * M.back l) := hE
  have ga : M.far l (C.pt a.1) = S.winv (wpow f.B.L.V 1 ++ T') ++ S.winv (f.B.P ++ wpow f.B.L.V 5) := by
    unfold Line.far
    rw [reflect O (C.pt a.1) (M.back l), wd, ← S.winv_append, show (6 : Nat) = 5 + 1 from rfl, wpow_add]
    simp only [List.append_assoc]
  have gx : M.far l (xs (j₀ + j₁)) = S.winv (wpow f.B.L.V 1 ++ T') ++ S.winv E := by
    unfold Line.far
    rw [reflect O (xs (j₀ + j₁)) (M.back l), ← hE, S.winv_append]
  have h1 := f1.symm.trans ga
  have h2 := f2.symm.trans gx
  rw [List.append_assoc] at h1 h2
  have ls := length_sg M.lab le1
  have size := congrArg List.length h1
  simp only [List.length_append, S.length_winv, length_wpow, f.B.L.length_V, pU, lP] at size
  obtain ⟨K, hK, hr⟩ := prefix_cut h1 (by simp only [S.length_winv, List.length_append, length_wpow, f.B.L.length_V, pU]; omega)
  have h2' : sg M.lab (M.pos l) e' ++ Rj = K ++ S.winv E := by
    rw [hK, List.append_assoc] at h2
    exact List.append_cancel_left h2
  have lK := congrArg List.length hK
  simp only [List.length_append, S.length_winv, length_wpow, f.B.L.length_V, pU] at lK
  exact same_departure le1 le2 ra.stop rx.stop hr h2' (by omega)

/-- The ends of a left line do not show the first lap of a run that ends behind the first copy. -/
theorem left_ends (d : O.d = 6) {x' : G} (T : Stage R g x' P w v D) {N : Nat} (vN : v ≤ N) (N6 : N ≤ 6 * v) {n : Line O} (cn : R.Cur n.V) {q : Int} {i : Nat} {H : List A}
    (hi : 6 ≤ i) (st : Str O g x' n q i H) (low : H.length ≤ P.length) :
    (∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O g P w (n.back l) N) ∧ ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O g P w (n.rev.back l) N := by
  have L := T.late
  have s6 := st.mono (show O.d ≤ i by omega)
  constructor
  · obtain ⟨l₀, no⟩ := no_run_back (Nat.le_refl _) s6
    refine ⟨l₀, fun l hl r => no l hl ?_⟩
    have stop : H.length + O.d * n.p ≤ P.length + N := by
      apply Nat.le_of_not_gt
      intro gt
      exact not_copy L cn 0 (δ := q + P.length - H.length) fun j h1 h2 => onWord s6 (T.reach.mono N6) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T', e⟩ := (s6.move (T.reach.mono N6) r stop).word
    exact ⟨T', by rw [e]; simp only [List.append_assoc]⟩
  · obtain ⟨T', wd⟩ := s6.word
    obtain ⟨j₁, hj⟩ := Line.to_end s6.phase wd s6.src (P.length + v)
    refine ⟨j₁, fun l hl r => ?_⟩
    obtain ⟨m, r1, _, _, pr⟩ := hj l hl
    have st' : Str O g (n.rev.back l) n q m H := ⟨s6.phase, ⟨_, pr⟩, s6.src⟩
    have rp : m ≤ m * n.p := Nat.le_mul_of_pos_right m n.p_pos
    exact not_copy L cn 0 (δ := q + P.length - H.length) fun j h1 h2 => onWord st' r (by omega) (by omega) (by omega) (by omega)

/-- Seen from the front end, `a` leaves the line behind lap 5 of the copy. -/
theorem plus_long (d : O.d = 6) (sp : Spot R w v U k x s y) {s₁ N : Nat} (hs : (s₁ : Int) = s) (yN : y < N) {m : Line O} (cm : R.Cur m.V) {a : G}
    (plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O a P w (m.rev.back l) N) {r : Int} {A₁ : List A} (ra : m.rev.IsRay a r A₁) :
    P.length + s₁ + 5 * U.length < A₁.length := by
  apply Nat.lt_of_not_ge
  intro low
  have sz := sp.size
  have k11 := Nat.mul_le_mul_right U.length (show 5 ≤ k - 6 by omega)
  obtain ⟨l₀, plus⟩ := plus
  obtain ⟨l, hl, le, f⟩ := ra.at (l₀ + P.length + N + r.natAbs)
  obtain ⟨T', e⟩ := plus l (by omega)
  have far := m.rev.pos_le l
  have eq : P ++ sg w 0 (0 + ((N : Nat) : Int)) ++ T' = S.winv A₁ ++ sg m.lab (-r) (-(m.rev.pos l)) ++ S.winv m.rev.W := by
    have h1 : O.pref (a⁻¹ * m.rev.back l) = S.winv (m.rev.far l a) := by unfold Line.far; rw [reflect O (m.rev.back l) a]
    rw [f, e] at h1
    rw [sg_eq_seg, List.append_assoc, h1, S.winv_append, S.winv_append, show m.rev.lab = rv S.bar m.lab from rfl, sg_rv, S.winv_winv]
    simp only [List.append_assoc]
  have lA := S.length_winv A₁
  refine sp.clash_right d cm (i := k - 6) (δ := -r + P.length - A₁.length) (by omega) fun j h1 h2 => ?_
  have mm := mid (u₁ := j) (u₂ := j + (-r + P.length - A₁.length)) (k := 1) eq (by omega) (by omega) (by omega) (by omega) (by omega)
  have := seg_get mm (x := 0) (Int.le_refl _) (by omega)
  rwa [Int.add_zero, Int.add_zero] at this

/-- The back end shows the first six laps of the copy. -/
theorem minus_reach (fr : Framed O) (d : O.d = 6) {b : G} (T : Stage R g b P w v D) (sp : Spot R w v U k x s y) {s₁ N : Nat} (hs : (s₁ : Int) = s) (x0 : 0 < x)
    (fit : s₁ + k * U.length ≤ 6 * v) (y6 : y < 6 * v) (yN : y < N) {m : Line O} (cm : R.Cur m.V) (plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O g P w (m.rev.back l) N)
    {q : Int} {i : Nat} {H : List A} (hi : 6 ≤ i) (st : Str O g b m q i H) : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O g P w (m.back l) (s₁ + 6 * U.length) := by
  have sz := sp.size
  have s6 := st.mono (show O.d ≤ i by omega)
  have late := late_start d sp hs yN cm plus hi st
  have k10 := Nat.mul_le_mul_right U.length (show 10 ≤ k - 6 by omega)
  have ek6 : k * U.length = (k - 6) * U.length + 6 * U.length := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨F, wd⟩ := s6.word
  obtain ⟨e, Rb, rb⟩ := m.exists_ray b
  have pr := O.pref_pref (g⁻¹ * b)
  rw [wd, ← List.append_assoc] at pr
  obtain ⟨he, hF⟩ := rb.of_mark pr s6.phase (Line.end_of s6.phase wd s6.src)
  have dp : (0 : Int) ≤ O.d * m.p := Int.mul_nonneg (by omega) (by omega)
  have lF := congrArg List.length hF
  rw [List.length_append] at lF
  have lsF := length_sg m.lab he
  have total := congrArg List.length (wd.symm.trans T.base)
  simp only [List.length_append, length_wpow, length_seg, m.length_V] at total
  have ed : ((O.d * m.p : Nat) : Int) = (O.d : Int) * m.p := Int.natCast_mul _ _
  obtain ⟨l₁, reads⟩ := rb.reads
  refine ⟨l₁ + q.natAbs + P.length + H.length + 6 * v, fun l hl => ?_⟩
  apply Classical.byContradiction
  intro no
  have bk := spot_block T sp x0 (by omega) hs 5 (by omega)
  have rt := (T.either fr d bk (m.back l)).resolve_left fun h => no (h.mono (by omega))
  obtain ⟨E, view⟩ := T.toRight (p := s₁ + 5 * U.length + 5 * U.length) (by omega) rt
  obtain ⟨le, f⟩ := reads l (by omega)
  have far := m.pos_le l
  have ls := length_sg m.lab le
  have eq : E ++ sg w ((s₁ + 5 * U.length + 5 * U.length : Nat) : Int) (((s₁ + 5 * U.length + 5 * U.length : Nat) : Int) + ((6 * v - (s₁ + 5 * U.length + 5 * U.length) : Nat) : Int)) ++ D =
      m.W ++ sg m.lab (m.pos l) e ++ Rb := by
    rw [sg_eq_seg, List.append_assoc]; exact view.symm.trans f
  have size := congrArg List.length (view.symm.trans f)
  simp only [List.length_append, length_seg] at size
  -- the letters up to the sixth lap, and those behind
  have first : ∀ j : Int, ((s₁ + 5 * U.length + 5 * U.length : Nat) : Int) ≤ j → j ≤ y → j < H.length - P.length + O.d * m.p → w j = m.lab (j + (q + P.length - H.length)) := by
    intro j h1 h2 h3
    have mm := mid (u₁ := j) (u₂ := j + (q + P.length - H.length)) (k := 1) eq h1 (by omega) (by omega) (by omega) (by omega)
    have := seg_get mm (x := 0) (Int.le_refl _) (by omega)
    rwa [Int.add_zero, Int.add_zero] at this
  obtain ⟨l₀, plus⟩ := plus
  obtain ⟨j₁, hj⟩ := Line.to_end s6.phase wd s6.src (P.length + N)
  obtain ⟨r, r1, _, _, pr'⟩ := hj (j₁ + l₀) (by omega)
  have st' : Str O g (m.rev.back (j₁ + l₀)) m q r H := ⟨st.phase, ⟨_, pr'⟩, st.src⟩
  have rp : r ≤ r * m.p := Nat.le_mul_of_pos_right r m.p_pos
  refine sp.clash_right d cm (i := k - 6) (δ := q + P.length - H.length) (by omega) fun j h1 h2 => ?_
  by_cases c : j < H.length - P.length + O.d * m.p
  · exact first j (by omega) h2 c
  · exact onWord st' (plus _ (by omega)) (by omega) (by omega) (by omega) (by omega)

/-- Seen from the back end, `a` leaves the line behind lap 5 of the copy. Here (O) is used. -/
theorem minus_long (sep : Separated O) (d : O.d = 6) {a b : G} (T : Stage R a b P w v D) (sp : Spot R w v U k x s y) {s₁ : Nat} (hs : (s₁ : Int) = s)
    (fit : s₁ + k * U.length ≤ 6 * v) {m : Line O} {q : Int} {i : Nat} {H : List A} (hi : 6 ≤ i) (st : Str O a b m q i H)
    (toM : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O a P w (m.back l) (s₁ + 6 * U.length)) {e : Int} {A₁ : List A} (ra : m.IsRay a e A₁) :
    P.length + s₁ + 5 * U.length < A₁.length := by
  apply Nat.lt_of_not_ge
  intro low
  have sz := sp.size
  have k6 := Nat.mul_le_mul_right U.length (show 6 ≤ k by omega)
  obtain ⟨l₀, toM⟩ := toM
  have s6 := st.mono (show O.d ≤ i by omega)
  obtain ⟨F, wd⟩ := s6.word
  obtain ⟨f, Rb, rb⟩ := m.exists_ray b
  obtain ⟨r, A₀, ra'⟩ := m.rev.exists_ray a
  obtain ⟨lo, hi'⟩ := (Line.block_iff ra' rb st.phase).mp ⟨_, _, by rw [wd, List.append_assoc], Line.end_of s6.phase wd s6.src⟩
  have ef : e ≤ f := by
    apply Int.le_of_not_gt
    intro gt
    obtain ⟨E, E', e1, _⟩ := (Line.block_iff ra' ra st.phase).mpr ⟨lo, by omega⟩
    rw [show a⁻¹ * a = 1 by group, O.pref_one] at e1
    have := congrArg List.length e1
    rw [List.length_append, List.length_append, length_wpow, m.length_V] at this
    have := Nat.mul_pos O.d_pos m.p_pos
    simp only [List.length_nil] at *
    omega
  obtain ⟨l, hl, ⟨le1, f1⟩, ⟨le2, f2⟩⟩ := ra.at₂ rb l₀
  obtain ⟨T', e'⟩ := toM l hl
  have lapU : seg w ((s₁ + 5 * U.length : Nat) : Int) U.length = U := by
    have := sp.part (i := 5) (j := 1) (by omega)
    rw [Nat.one_mul, show wpow U 1 = U by simp [wpow]] at this
    have e0 : s + ((5 * U.length : Nat) : Int) = ((s₁ + 5 * U.length : Nat) : Int) := by omega
    rwa [e0] at this
  obtain ⟨Z₀, hZ⟩ : ∃ Z₀, Z₀ = P ++ seg w 0 (s₁ + 5 * U.length) := ⟨_, rfl⟩
  have lZ : Z₀.length = P.length + (s₁ + 5 * U.length) := by rw [hZ, List.length_append, length_seg]
  have toy : O.pref (a⁻¹ * m.back l) = Z₀ ++ U ++ T' := by
    rw [e', show s₁ + 6 * U.length = (s₁ + 5 * U.length) + U.length by omega, seg_add, Int.zero_add, lapU, hZ]; simp only [List.append_assoc]
  have tob : O.pref (a⁻¹ * b) = Z₀ ++ U ++ (seg w ((s₁ + 6 * U.length : Nat) : Int) (6 * v - (s₁ + 6 * U.length)) ++ D) := by
    rw [T.base]
    conv => lhs; rw [show 6 * v = (s₁ + 5 * U.length) + (U.length + (6 * v - (s₁ + 6 * U.length))) by omega]
    rw [seg_add w 0 (s₁ + 5 * U.length), Int.zero_add, seg_add w _ U.length, lapU, hZ,
      show ((s₁ + 5 * U.length : Nat) : Int) + (U.length : Int) = ((s₁ + 6 * U.length : Nat) : Int) by omega]
    simp only [List.append_assoc]
  have ga : m.far l a = (S.winv T' ++ S.winv U) ++ S.winv Z₀ := by
    unfold Line.far
    rw [reflect O a (m.back l), toy, S.winv_append, S.winv_append, List.append_assoc]
  obtain ⟨K, hK, _⟩ := prefix_cut (ga.symm.trans f1) (by
    have := congrArg List.length (ga.symm.trans f1)
    simp only [List.length_append, S.length_winv] at this ⊢
    omega)
  have gb : O.pref ((m.back l)⁻¹ * b) = S.winv T' ++ S.winv U ++ (K ++ (sg m.lab e f ++ Rb)) := by
    have : m.far l b = _ := f2
    rw [sg_split m.lab le1 ef, ← List.append_assoc m.W, hK] at this
    show m.far l b = _
    rw [this]; simp only [List.append_assoc]
  have back : O.pref (b⁻¹ * m.back l) = S.winv (K ++ (sg m.lab e f ++ Rb)) ++ U ++ T' := by
    rw [reflect O (m.back l) b, gb, S.winv_append, S.winv_append (S.winv T'), S.winv_winv, S.winv_winv, List.append_assoc]
  refine sep (R.cur_lap U sp.cur) back tob ?_
  have v1 := O.ev_pref (b⁻¹ * m.back l)
  have v2 := O.ev_pref (a⁻¹ * m.back l)
  rw [back, S.ev_append, S.ev_append] at v1
  rw [toy, S.ev_append, S.ev_append] at v2
  apply mul_right_cancel (b := S.ev U * S.ev T')
  rw [← mul_assoc, ← mul_assoc, mul_assoc b, mul_assoc b, v1, mul_inv_left, mul_assoc a, mul_assoc a, v2, mul_inv_left]

/-- **The sight of a left line on `Y` is the departure of `a`.** -/
theorem sight_a [Ungapped O] (fr : Framed O) (sep : Separated O) (d : O.d = 6) (full : C.Full) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {sn : Nat} (hsn : (sn : Int) = s) {i : Nat} (hi : 12 ≤ i) (left : LeftLine i a b P X) {m : Line O}
    (wm : C.Way Y.1 m) {q : Int} {H : List A} (st : Str O (C.pt a.1) (C.pt b.1) m q 17 H) (ex : Shared m (C.pt a.1) (C.pt b.1) (C.pt t.1))
    (out : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt t.1) (6 * v - (sn + (k - 16) * U.length + 5 * U.length))) : sight Y X = raw Y a := by
  have L := T.late
  have sz := sp.size
  have u0 := sp.pos
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have vp := L.v_pos
  have ek : k * U.length = (k - 16) * U.length + 16 * U.length := by rw [← Nat.add_mul]; congr 1; omega
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : Nat, (s₁ : Int) = s + -1 * v := ⟨(s + -1 * v).toNat, by omega⟩
  have sp1 := sp.shift L.per (-1)
  have cm := wm.cur Y.2
  have bq := spot_block T sp (by omega) (by omega) hsn (k - 16) (by omega)
  have fq := bq.fit
  -- the front end shows the strip through the second copy
  have plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O (C.pt a.1) P w (m.rev.back l) (sn + (k - 16) * U.length + U.length) := by
    obtain ⟨l₀, e⟩ := ex.swap.eventual
    refine ⟨l₀, fun l hl => (T.either fr d bq (m.rev.back l)).resolve_right fun bad => out ?_⟩
    exact rch_front.mpr ((e l hl _ (rch_front.mp (T.flip.reach.mono (by omega)))).mpr (rch_front.mp bad))
  have yN : y + -1 * (v : Int) < ((sn + (k - 16) * U.length + U.length : Nat) : Int) := by omega
  have fit1 : s₁ + k * U.length ≤ 6 * v := by omega
  -- the ends of X
  obtain ⟨n₀, q₀, H₀, w₀, st₀, low⟩ := left
  have ends := left_ends d T (N := s₁ + U.length) (by omega) (by omega) (w₀.cur X.2) (by omega : 6 ≤ i) st₀ low
  have noX : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ¬ Rch O (C.pt a.1) P w ((C.ln X.1).back j) (s₁ + U.length) := by
    rcases w₀ with e | e
    · rw [← e]; exact ends.1
    · have := ends.2; rw [e, Line.rev_rev] at this; exact this
  have ne : Y ≠ X := by
    intro e
    subst e
    have l1 := late_start d sp1 hs₁ yN cm plus (by decide : 6 ≤ 17) st
    obtain ⟨o1, o2⟩ := ordered (X := Y) (show O.d ≤ 17 by omega) st
    obtain ⟨o3, o4⟩ := ordered (X := Y) (show O.d ≤ i by omega) st₀
    have same : n₀ = m := by
      rcases w₀ with e | e <;> rcases wm with e' | e'
      · rw [e, e']
      · have := o3 e; have := o2 e'; omega
      · have := o4 e; have := o1 e'; omega
      · rw [e, e']
    subst same
    have := late_start d sp1 hs₁ yN cm plus (by omega : 6 ≤ i) st₀
    omega
  have dx := line_dep ne
  obtain ⟨j₀, da⟩ := point_dep Y a
  obtain ⟨A₁, ra⟩ := da j₀ (Nat.le_refl _)
  have ra : (C.ln Y.1).IsRay (C.pt a.1) (atPoint Y a) A₁ := ra
  have key : atPoint Y a = atLine Y X := by
    have k65 := Nat.mul_le_mul_right U.length (show 6 ≤ k by omega)
    rcases wm with e | e
    · have toM := minus_reach fr d T sp1 hs₁ (by omega) fit1 (by omega) yN cm plus (by decide : 6 ≤ 17) st
      have long := minus_long sep d T sp1 hs₁ fit1 (by decide : 6 ≤ 17) st toM (by rw [e]; exact ra)
      rw [e] at toM
      exact stand fr d full T sp1 hs₁ fit1 ra dx toM noX long
    · have r : m.rev = C.ln Y.1 := by rw [e, Line.rev_rev]
      have long := plus_long d sp1 hs₁ yN cm plus (by rw [r]; exact ra)
      have toM : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O (C.pt a.1) P w ((C.ln Y.1).back l) (s₁ + 6 * U.length) := by
        obtain ⟨l₀, h⟩ := plus
        exact ⟨l₀, fun l hl => by rw [← r]; exact (h l hl).mono (by omega)⟩
      exact stand fr d full T sp1 hs₁ fit1 ra dx toM noX long
  unfold sight raw
  rw [key]

end Paths.Scene.Measure
