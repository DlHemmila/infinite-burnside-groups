import InfiniteBurnside.Odd.Step.BaseLaps
import InfiniteBurnside.Odd.Step.NoLeft
import InfiniteBurnside.Odd.Frame.Outside
import InfiniteBurnside.Odd.Frame.Error10

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# A kept copy passes every long run from outside

`W` is a later lap without a run of `k` laps, and `a → b` shows some copies of `W`. If a line has departures `k + 4` or more
apart, then `k` of its laps lie on `a → b`, not inside the copies. If they start before the copies, then `u`, which
keeps the first copy, leaves the line together with `b`.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b u z : Point C} {w : Int → A} {v m : Nat} {P D : List A}

/-- Letters of a stretch on a path that shows `w`. -/
theorem onWord {g z : G} {L : Line O} {q : Int} {n m : Nat} {H : List A} (st : Str O g z L q n H)
    (hr : Rch O g P w z m) {i : Int} (i0 : 0 ≤ i) (im : i < m) (lo : (H.length : Int) ≤ P.length + i)
    (hi : P.length + i < H.length + ((n * L.p : Nat) : Int)) :
    w i = L.lab (i + (q + P.length - H.length)) := by
  have := st.letters hr (x := i) (l := 1) i0 (by omega) lo (by omega)
  have := seg_get this (x := 0) (Int.le_refl _) (by omega)
  rw [Int.add_zero, Int.add_zero] at this
  rw [← this]; congr 1; omega

/-- The place where a word leaves the letters of a line is fixed by a common beginning that reaches past it. -/
theorem same_departure {lab : Int → A} {s e e' : Int} {R₁ R₂ K X₁ X₂ : List A} (h₁ : s ≤ e) (h₂ : s ≤ e')
    (stop₁ : ∀ x T, R₁ = x :: T → x ≠ lab e) (stop₂ : ∀ x T, R₂ = x :: T → x ≠ lab e')
    (f₁ : sg lab s e ++ R₁ = K ++ X₁) (f₂ : sg lab s e' ++ R₂ = K ++ X₂) (long : e - s < K.length) : e = e' := by
  have key : ∀ {e e' : Int} {R₁ R₂ X₁ X₂ : List A}, s ≤ e → e < e' → (∀ x T, R₁ = x :: T → x ≠ lab e) →
      sg lab s e ++ R₁ = K ++ X₁ → sg lab s e' ++ R₂ = K ++ X₂ → e - s < K.length → False := by
    intro e e' R₁ R₂ X₁ X₂ h lt stop f₁ f₂ long
    have l := length_sg lab h
    obtain ⟨M, hK, hR⟩ := prefix_cut f₁ (by omega)
    cases M with
    | nil => rw [hK, List.append_nil] at long; omega
    | cons y M =>
      apply stop y _ hR
      have one : sg lab e (e + 1) = [lab e] := by
        have := sg_eq_seg lab e 1
        rw [show e + ((1 : Nat) : Int) = e + 1 by omega] at this
        rw [this]; rfl
      rw [sg_split lab h (by omega : e ≤ e'), sg_split lab (by omega : e ≤ e + 1) (by omega : e + 1 ≤ e'), one, hK] at f₂
      simp only [List.append_assoc] at f₂
      have := List.append_cancel_left f₂
      exact (List.cons.inj this).1.symm
  rcases Int.lt_trichotomy e e' with lt | eq | lt
  · exact (key h₁ lt stop₁ f₁ f₂ long).elim
  · exact eq
  · exact (key h₂ lt stop₂ f₂ f₁ (by omega)).elim

/-- A long run that starts before the later laps is left by `b` and by a target that keeps the first copy at the same place. -/
theorem kept_departure (L : Late R w v) {n : Line O} {g x y : G} {q : Int} {k : Nat} {H : List A}
    (cur : R.Cur n.V) (k7 : O.d ≤ k) (st : Str O g x n q k H) (low : H.length ≤ P.length)
    (rx : Rch O g P w x v) (ry : Rch O g P w y v) :
    ∃ e, Dep n (fun _ => x) e ∧ Dep n (fun _ => y) e := by
  have p0 := n.p_pos
  -- a line does not contain the whole first copy
  have no : ∀ {δ : Int}, (∀ i : Int, 0 ≤ i → i < v → w i = n.lab (i + δ)) → False := by
    intro δ on
    apply L.not_on cur 0 δ
    rw [Int.zero_mul]
    apply seg_congr
    intro i hi
    rw [Int.zero_add, on i (by omega) (by omega)]; congr 1; omega
  have stop : H.length + k * n.p < P.length + v := by
    apply Nat.lt_of_not_ge
    intro le
    exact no fun i h0 h1 => onWord st rx h0 h1 (by omega) (by omega)
  have sty : Str O g y n q k H := st.move rx ry (by omega)
  -- both paths, behind the `k` laps
  have tail : ∀ {t : G}, Str O g t n q k H → Rch O g P w t v → ∃ e U K T, n.IsRay t e U ∧ q + k * n.p ≤ e ∧
      H ++ wpow n.V k ++ K = P ++ seg w 0 v ∧ sg n.lab (q + k * n.p) e ++ U = K ++ T := by
    intro t st r
    obtain ⟨E, f⟩ := st.word
    obtain ⟨T, f'⟩ := r
    obtain ⟨e, U, ray⟩ := n.exists_ray t
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le k7
    have e7 : wpow n.V (O.d + j) = wpow n.V O.d ++ wpow n.V j := by rw [← wpow_add]
    have hp := O.pref_pref (g⁻¹ * t)
    have f2 : O.pref (g⁻¹ * t) = H ++ (wpow n.V O.d ++ (wpow n.V j ++ E)) := by
      rw [f, e7]; simp only [List.append_assoc]
    rw [f2, ← List.append_assoc] at hp
    obtain ⟨le, tl⟩ := ray.of_mark hp st.phase (Line.end_of st.phase f2 st.src)
    have ek : q + ((O.d + j : Nat) : Int) * n.p = q + O.d * n.p + j * n.p := by
      rw [Int.natCast_add, Int.add_mul]; omega
    have jp : (0 : Int) ≤ (j : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
    have sj := n.sg_phase (st.phase.add O.d) j rfl
    -- the ray passes all `k` laps
    have far : q + O.d * n.p + j * n.p ≤ e := by
      apply Int.le_of_not_gt
      intro lt
      have eq : wpow n.V j ++ E = sg n.lab (q + O.d * n.p) e ++ U := tl
      rw [← sj, sg_split n.lab le (Int.le_of_lt lt), List.append_assoc] at eq
      have eq := List.append_cancel_left eq
      have one : sg n.lab e (q + O.d * n.p + j * n.p) = n.lab e :: sg n.lab (e + 1) (q + O.d * n.p + j * n.p) := by
        rw [sg_split n.lab (by omega : e ≤ e + 1) (by omega : e + 1 ≤ q + O.d * n.p + j * n.p)]
        have := sg_eq_seg n.lab e 1
        rw [show e + ((1 : Nat) : Int) = e + 1 by omega] at this
        rw [this]; rfl
      rw [one, List.cons_append] at eq
      exact ray.stop _ _ eq.symm rfl
    have hE : E = sg n.lab (q + O.d * n.p + j * n.p) e ++ U := by
      have eq : wpow n.V j ++ E = sg n.lab (q + O.d * n.p) e ++ U := tl
      rw [sg_split n.lab (by omega : q + O.d * n.p ≤ q + O.d * n.p + j * n.p) far, sj, List.append_assoc] at eq
      exact List.append_cancel_left eq
    have cut : (H ++ wpow n.V (O.d + j)) ++ E = (P ++ seg w 0 v) ++ T := by
      rw [List.append_assoc, ← f, f', List.append_assoc]
    obtain ⟨K, k1, k2⟩ := prefix_cut cut (by
      rw [List.length_append, List.length_append, length_wpow, length_seg, n.length_V]; omega)
    exact ⟨e, U, K, T, ray, by rw [ek]; exact far, k1.symm, by rw [ek, ← hE]; exact k2⟩
  obtain ⟨e, U, K, T, ray, le, h1, h2⟩ := tail st rx
  obtain ⟨e', U', K', T', ray', le', h1', h2'⟩ := tail sty ry
  have KK : K = K' := List.append_cancel_left (h1.trans h1'.symm)
  subst KK
  have lK := congrArg List.length h1
  simp only [List.length_append, length_wpow, length_seg, n.length_V] at lK
  have ek : ((k * n.p : Nat) : Int) = (k : Int) * n.p := Int.natCast_mul _ _
  -- the end `x` leaves the line inside the first copy
  have long : e - (q + k * n.p) < K.length := by
    apply Int.lt_of_not_ge
    intro ge
    have lk : ((k : Nat) : Int) * n.p ≤ (k : Int) * n.p := Int.le_refl _
    have l1 := length_sg n.lab le
    refine no (δ := q + P.length - H.length) fun i i0 iv => ?_
    by_cases c : (P.length : Int) + i < H.length + ((k * n.p : Nat) : Int)
    · exact onWord st rx i0 iv (by omega) c
    · -- a letter behind the `k` laps
      have k3 : H ++ wpow n.V k ++ (sg n.lab (q + k * n.p) e ++ U) = P ++ sg w 0 (0 + (v : Int)) ++ T := by
        rw [h2, ← List.append_assoc, h1, sg_eq_seg]
      rw [← List.append_assoc] at k3
      have mm := mid (u₁ := i + (q + P.length - H.length)) (u₂ := i) (k := 1) k3 (by omega) (by omega) i0 (by omega)
        (by simp only [List.length_append, length_wpow, n.length_V]; omega)
      have := seg_get mm (x := 0) (Int.le_refl _) (by omega)
      rw [Int.add_zero, Int.add_zero] at this
      exact this.symm
  have ee := same_departure le le' ray.stop ray'.stop h2 h2' long
  subst ee
  exact ⟨e, ⟨0, fun _ _ => ⟨_, ray⟩⟩, ⟨0, fun _ _ => ⟨_, ray'⟩⟩⟩

/-- Equal departures at one end of the observer: at most `d + 3` apart in the other reading. -/
theorem close_raw [Narrow O] {n : Line O} {e : Int} (way : C.Way X.1 n)
    (ha : Dep n (fun _ => C.pt a.1) e) (hb : Dep n (fun _ => C.pt b.1) e) : dst (raw X a) (raw X b) ≤ O.d + 3 := by
  rcases way with rfl | rfl
  · have h1 := (point_dep X a).unique ha
    have h2 := (point_dep X b).unique hb
    unfold raw; rw [h1, h2]; unfold dst; omega
  · have key : ∀ {x : Point C}, Dep (C.ln X.1).rev (fun _ => C.pt x.1) e →
        (C.ln X.1).up (-e) - 3 ≤ raw X x ∧ raw X x ≤ (C.ln X.1).up (-e) + O.d := by
      intro x hx
      have w := Narrow.three _ _ _ _ (point_dep X x) hx
      obtain ⟨i, h⟩ := point_dep X x
      obtain ⟨j, g⟩ := hx
      obtain ⟨_, u⟩ := h (i + j) (by omega)
      obtain ⟨_, v⟩ := g (i + j) (by omega)
      have s := Line.self_bound u v
      unfold Line.width at w
      unfold raw; omega
    have h1 := key ha
    have h2 := key hb
    unfold dst; omega

/-- `k + 4` laps between the departures: `k` laps on the base. -/
theorem wide_laps [Narrow O] {k : Nat} (hk : O.d ≤ k) (wide : k + 4 ≤ dst (raw X a) (raw X b)) :
    ∃ n q H, C.Way X.1 n ∧ Str O (C.pt a.1) (C.pt b.1) n q k H := by
  unfold dst at wide
  by_cases c : raw X a + (k + 4) ≤ raw X b
  · have bl := block3 (X := X) (a := a) (b := b) (k := k) (i := raw X a + 3) (by omega) (Int.le_refl _) (by omega)
    obtain ⟨H, st⟩ := Str.of_shows (a := C.pt a.1) ⟨⟨_, rfl⟩, 0, fun _ _ => bl⟩
    exact ⟨_, _, H, .inl rfl, st⟩
  · have bl := block3 (X := X) (a := b) (b := a) (k := k) (i := raw X b + 3) (by omega) (Int.le_refl _) (by omega)
    have ph : (C.ln X.1).Phase ((raw X b + 3) * (C.ln X.1).p) := ⟨_, rfl⟩
    obtain ⟨H, st⟩ := Str.of_shows (a := C.pt a.1) ⟨(C.ln X.1).rev_phase (ph.add (k : Int)), 0, fun _ _ => bl.flip ph⟩
    exact ⟨_, _, H, .inr rfl, st⟩

/-- Reversed copies. -/
theorem rv_copies (per : Words.Per w v) (n : Nat) :
    S.winv (seg w (((m * v : Nat) : Int) - n) n) = seg (rv S.bar w) 0 n := by
  rw [seg_rv]
  congr 1
  have := seg_per per (-0 - (n : Int)) m n
  rw [← this]; congr 1; rw [Int.natCast_mul]; omega

/-- **The geometric input of (6.7).** -/
theorem kept_ends [Narrow O] {k : Nat} (hk : O.d ≤ k) (L : Late R w v) (cap : Short R w k) (m1 : 1 ≤ m)
    (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D))
    (hu : Rch O (C.pt a.1) P w (C.pt u.1) v) (hz : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) v)
    (wide : k + 4 ≤ dst (raw X a) (raw X b)) :
    dst (raw X u) (raw X b) ≤ O.d + 3 ∨ dst (raw X z) (raw X a) ≤ O.d + 3 := by
  obtain ⟨n, q, H, way, st⟩ := wide_laps hk wide
  have cur := way.cur X.2
  have vm : v ≤ m * v := Nat.le_mul_of_pos_left v m1
  have rb : Rch O (C.pt a.1) P w (C.pt b.1) (m * v) := ⟨D, base⟩
  by_cases low : H.length ≤ P.length
  · left
    obtain ⟨e, h1, h2⟩ := kept_departure L cur hk st low (rb.mono vm) hu
    exact close_raw way h2 h1
  right
  obtain ⟨q', H', st', len⟩ := st.back
  have baser : O.pref ((C.pt b.1)⁻¹ * C.pt a.1) = S.winv D ++ (seg (rv S.bar w) 0 (m * v) ++ S.winv P) := by
    rw [reflect O, base, S.winv_append, S.winv_append, List.append_assoc]
    congr 2
    rw [← rv_copies (S := S) (m := m) L.per (m * v)]; congr 2; omega
  have total := congrArg List.length base
  simp only [List.length_append, length_seg] at total
  -- the `k` laps are not inside the copies
  have low' : H'.length ≤ (S.winv D).length := by
    rw [S.length_winv]
    apply Nat.le_of_not_gt
    intro gt
    apply cap n.V cur ((H.length : Int) - P.length)
    have := st.letters rb (x := (H.length : Int) - P.length) (l := k * n.p) (by omega) (by omega) (by omega) (by omega)
    rw [n.length_V, ← this, show q + ((P.length : Int) + ((H.length : Int) - P.length) - H.length) = q by omega, ← sg_eq_seg]
    exact n.sg_phase st.phase k (by omega)
  have ra : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt a.1) (m * v) := ⟨_, baser⟩
  have cur' : R.Cur n.rev.V := by rw [n.rev_V]; exact R.cur_inv _ cur
  obtain ⟨e, h1, h2⟩ := kept_departure (reversed_late L) cur' hk st' low' (ra.mono vm) hz
  exact close_raw way.rev h2 h1

end Paths.Scene.Measure
