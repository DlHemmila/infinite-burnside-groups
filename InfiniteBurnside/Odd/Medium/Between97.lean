import InfiniteBurnside.Odd.Medium.Width93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

/-! (6.4). Only the forward end of the intermediate line is needed.
The other departure is within four by the overlap lemma. -/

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

/-- The deciding end of a left observer misses the sixth lap in the first copy. -/
theorem miss_first6 (d : O.d = 6) {b' : G} (T : Stage R (C.pt a.1) b' P w v D)
    (sp : Spot R w v U k x s y) (x0 : 0 < x) {r : Nat} (hr : (r : Int) = s) (fit : r + 6 * U.length ≤ 6 * v)
    (left : LeftLine 25 a b P X) (be : b' = C.pt b.1) :
    ∃ l₀ : Nat, ∀ l, l₀ ≤ l → ¬ Rch O (C.pt a.1) P w ((C.ln X.1).back l) (r + 6 * U.length) := by
  subst b'
  obtain ⟨n,q,H,way,st,low⟩ := left
  have cl := way.cur X.2
  have s6 := st.mono (show O.d ≤ 25 by omega)
  rcases way with e | e
  · obtain ⟨l₀, h⟩ := no_run_back (Nat.le_refl _) s6
    rw [← e]
    refine ⟨l₀, fun l hl ag => h l hl ?_⟩
    have stop : H.length + O.d * n.p ≤ P.length + (r + 6 * U.length) := by
      apply Nat.le_of_not_gt
      intro gt
      exact sp.clash d cl fun j lo hi => onWord s6 (T.reach.mono fit) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T', w⟩ := (s6.move (T.reach.mono fit) ag stop).word
    exact ⟨T', by rw [w, List.append_assoc]⟩
  · obtain ⟨E, wd⟩ := s6.word
    obtain ⟨l₀, h⟩ := Line.to_end s6.phase wd s6.src (P.length + 6*v)
    have eq : n.rev = C.ln X.1 := by rw [e,Line.rev_rev]
    rw [← eq]
    refine ⟨l₀, fun l hl ag => ?_⟩
    obtain ⟨i, hi, _, _, f⟩ := h l hl
    have st' : Str O (C.pt a.1) (n.rev.back l) n q i H := ⟨st.phase, ⟨_, f⟩, st.src⟩
    have pi := Nat.le_mul_of_pos_right i n.p_pos
    exact sp.clash d cl fun j lo hi => onWord st' ag (by omega) (by omega) (by omega) (by omega)

/-- Reaching the first six laps of the second copy prevents any
current line from already following the strip before that copy. -/
theorem through_first (d : O.d = 6) (sp : Spot R w v U k x s y) {N : Nat}
    (x0 : 0 < x) (endpt : s + 6 * U.length ≤ (N:Int)) {m : Line O} (cm : R.Cur m.V) {a : G}
    (plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O a P w (m.rev.back l) N) {r : Int} {A₁ : List A} (ra : m.rev.IsRay a r A₁) :
    (P.length : Int) + (x-1) < A₁.length := by
  apply Int.lt_of_not_ge
  intro low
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
  refine sp.clash d cm (δ := -r + P.length - A₁.length) fun j h1 h2 => ?_
  have mm := mid (u₁ := j) (u₂ := j + (-r + P.length - A₁.length)) (k := 1) eq (by omega) (by omega) (by omega) (by omega) (by omega)
  have := seg_get mm (x := 0) (Int.le_refl _) (by omega)
  rwa [Int.add_zero, Int.add_zero] at this

theorem sight_a [Ungapped O] [Narrow O] (fr : Framed O) (sep : Separated O) (d : O.d = 6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) {sn : Nat} (hsn : (sn : Int) = s)
    (left : LeftLine 25 a b P X) {m : Line O} (ne : Y ≠ X) (wm : C.Way Y.1 m)
    (ex : Shared m (C.pt a.1) (C.pt b.1) (C.pt t.1))
    (out : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt t.1) (6 * v - (sn + 4 * U.length))) :
    dst (sight Y X) (raw Y a) ≤ 4 := by
  have sz := sp.size
  have p0 := sp.pos
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl
  have len := Nat.mul_le_mul_right U.length sp.size
  have vp := T.late.v_pos
  obtain ⟨r,hr⟩ : ∃ r : Nat, (r:Int) = s + -2 * v := ⟨(s-2*v).toNat, by omega⟩
  obtain ⟨r',hr'⟩ : ∃ r' : Nat, (r':Int) = s + -1 * v := ⟨(s-v).toNat, by omega⟩
  have sp₀ := sp.shift T.late.per (-2)
  have sp₁ := sp.shift T.late.per (-1)
  have bk := spot_block T sp₁ (by omega) (by omega) hr' 5 (by omega)
  have plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O (C.pt a.1) P w (m.rev.back l) (r' + 5 * U.length + U.length) := by
    obtain ⟨l₀, e⟩ := ex.swap.eventual
    refine ⟨l₀, fun l hl => (T.either fr d bk (m.rev.back l)).resolve_right fun bad => out ?_⟩
    have : 6 * v - (sn + 4 * U.length) ≤ 6 * v - (r' + 5 * U.length + 5 * U.length) := by omega
    exact rch_front.mpr ((e l hl _ (rch_front.mp (T.flip.reach.mono (by omega)))).mpr (rch_front.mp (bad.mono this)))
  have first := spot_block T sp₀ (by omega) (by omega) hr 5 (by omega)
  have noX := miss_first6 d T sp₀ (by omega) hr (by omega) left rfl
  rw [show r + 6 * U.length = r + 5 * U.length + U.length by omega] at noX
  have toM : Visits m.rev (C.pt a.1) P w (r + 5 * U.length + 6 * U.length) := by
    obtain ⟨l₀,h⟩ := plus
    exact Visits.of_eventual ⟨l₀, fun i hi => (h i hi).mono (by omega)⟩
  have cm := wm.cur Y.2
  have key : ∀ {e e'}, Dep m.rev (fun _ => C.pt a.1) e → Dep m.rev (C.ln X.1).back e' → e = e' := by
    rintro e e' ⟨j,h⟩ dx
    obtain ⟨A₁, ra⟩ := h j (Nat.le_refl _)
    have long := through_first d sp₁ (by omega) (by omega) cm plus ra
    exact stand6 fr d first ra dx toM noX (by omega)
  have de := point_dep Y a
  have dx := line_dep ne
  rcases wm with h | h
  · subst m
    obtain ⟨f, df⟩ := Policy.opposite_dep Y.2 (point_ne a Y) (.inl ⟨a.2, rfl⟩)
    obtain ⟨f', df'⟩ := Policy.opposite_dep Y.2 (distinct ne.symm) (Coord.back_at X.2)
    rw [key df df'] at df
    exact up_diff4 sep dx df' de df
  · rw [h, Line.rev_rev] at key
    unfold sight raw
    rw [key de dx]; unfold dst; omega

end Paths.Scene.Measure
