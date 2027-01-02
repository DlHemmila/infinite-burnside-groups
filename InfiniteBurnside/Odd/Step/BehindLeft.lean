import InfiniteBurnside.Odd.Step.OnlyInside
import InfiniteBurnside.Odd.Step.Strip
import InfiniteBurnside.Odd.Frame.Crossless

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# docs/odd.md, (6.7), the part about the paths

`X` is a left line, `Y` a line with `g` laps on `a → b` which is not a left line. If `b → c` runs along `X` towards `a` for `d` laps, then `a` and `c` leave `Y` at
the same place. So their prices on `Y` are at most `d + 3` apart.
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {n m L : Line O} {x y z b : G} {q t e r : Int} {k g : Nat}
  {H P Q T U V : List A}

/-- A run may be read from the first whole lap behind the place where the source meets the line. This lap does not depend on the target. -/
theorem Str.early (ray : n.rev.IsRay x e U) (hk : O.d ≤ k) (st : Str O x y n q k H) :
    ∃ j : Nat, q = n.up (-e) * n.p + j * n.p ∧ H.length = (S.winv U ++ sg n.lab (-e) (n.up (-e) * n.p)).length + j * n.p ∧
      Str O x y n (n.up (-e) * n.p) (j + k) (S.winv U ++ sg n.lab (-e) (n.up (-e) * n.p)) := by
  obtain ⟨T, word⟩ := st.word
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have pr := O.pref_pref (x⁻¹ * y)
  have w2 : O.pref (x⁻¹ * y) = H ++ wpow n.V O.d ++ (wpow n.V i ++ T) := by
    rw [word, wpow_add]; simp only [List.append_assoc]
  rw [w2] at pr
  obtain ⟨lo, eq⟩ := ray.before_mark pr st.phase (by rw [st.src]; group)
  let q₁ := n.up (-e) * (n.p : Int)
  have h1 : -e ≤ q₁ := (n.up_spec (-e)).1
  have h2 : q₁ ≤ q := n.up_le_phase st.phase lo
  have p0 := n.p_pos
  obtain ⟨c, hc⟩ := st.phase
  obtain ⟨j, hj⟩ : ∃ j : Nat, (j : Int) = c - n.up (-e) := ⟨(c - n.up (-e)).toNat, by
    have : n.up (-e) ≤ c := by
      apply Int.le_of_not_gt
      intro lt
      have := Int.mul_lt_mul_of_pos_right lt (show (0 : Int) < n.p by omega)
      unfold q₁ at h2; omega
    omega⟩
  have qj : q = q₁ + j * n.p := by unfold q₁; rw [hj, Int.sub_mul, hc]; omega
  have phase₁ : n.Phase q₁ := n.phase_up _
  have cut : H = (S.winv U ++ sg n.lab (-e) (n.up (-e) * (n.p : Int))) ++ wpow n.V j := by
    change H = (S.winv U ++ sg n.lab (-e) q₁) ++ wpow n.V j
    rw [eq, sg_split n.lab h1 h2, n.sg_phase phase₁ j qj, List.append_assoc]
  refine ⟨j, qj, ?_, phase₁, ⟨T, ?_⟩, ?_⟩
  · have l := congrArg List.length cut
    rw [List.length_append, length_wpow, n.length_V] at l
    exact l
  · rw [word, cut, wpow_add n.V j (O.d + i)]; simp only [List.append_assoc]
  · have s := st.src
    rw [cut, S.ev_append, ← mul_assoc, n.vtx_sg h2, n.sg_phase phase₁ j qj] at s
    exact mul_right_cancel s

namespace Line

private theorem pref_of {w : List A} {g : G} (h : O.pref g = w) : O.Pref w := h ▸ O.pref_pref g

/-- If the way from `x` to `z` leaves the line inside the common beginning of `x → z` and `x → y`, both targets leave it there. -/
theorem after_exit (r : L.IsRay z e V) (bl : L.Block x z q O.d) (ph : L.Phase q)
    (h : O.pref (x⁻¹ * z) = P ++ T) (k : O.pref (x⁻¹ * y) = P ++ Q) (past : T.length < V.length) : NoReturn.Same L z y := by
  obtain ⟨B, D, f, v⟩ := bl
  obtain ⟨le, rest⟩ := r.of_mark (pref_of f) ph v
  let t := q + (O.d : Int) * L.p
  let J := sg L.lab t e
  have hh : (B ++ wpow L.V O.d ++ J) ++ V = P ++ T := by
    rw [List.append_assoc, ← show D = J ++ V from rest, ← f, h]
  obtain ⟨U, eq, eq'⟩ := suffix_cut hh (Nat.le_of_lt past)
  cases U with
  | nil => simp only [List.nil_append] at eq; rw [eq] at past; omega
  | cons c U =>
    have off := r.stop c (U ++ T) eq
    have d : O.pref (x⁻¹ * y) = B ++ wpow L.V O.d ++ (J ++ c :: (U ++ Q)) := by
      rw [k, eq']; simp only [List.append_assoc, List.cons_append]
    have step := O.ev_pref (x⁻¹ * z)
    rw [f, S.ev_append] at step
    have va : L.vtx t = x * S.ev (B ++ wpow L.V O.d) := by
      apply mul_right_cancel (b := S.ev D)
      rw [show L.vtx t * S.ev D = z from v, mul_assoc, step]; group
    have vb : L.vtx t * S.ev (J ++ c :: (U ++ Q)) = y := by
      rw [va, mul_assoc, ← S.ev_append, ← d, O.ev_pref]; group
    obtain ⟨f', R', r'⟩ := L.exists_ray y
    obtain ⟨le', cmp⟩ := r'.of_mark (pref_of d) ph vb
    have equal : e = f' := by
      rcases Int.lt_trichotomy e f' with less | same | more
      · obtain ⟨D', hd⟩ := sg_append_eq cmp le less
        exact (off (List.cons.inj hd).1).elim
      · exact same
      · obtain ⟨D', hd⟩ := sg_append_eq cmp.symm le' more
        exact (r'.stop _ _ hd rfl).elim
    exact ⟨e, V, R', r, equal.symm ▸ r'⟩

/-- The way from `x` to `z` between its two exits from the line. -/
theorem between_exits (bl : L.Block x z q O.d) (ph : L.Phase q) (src : L.rev.IsRay x r U) (tgt : L.IsRay z e V) :
    -r ≤ q ∧ O.pref (x⁻¹ * z) = S.winv U ++ sg L.lab (-r) e ++ V ∧ L.vtx (-r) = x * S.ev (S.winv U) ∧ -r ≤ e := by
  obtain ⟨B, D, f, v⟩ := bl
  have step := O.ev_pref (x⁻¹ * z)
  rw [f, S.ev_append, S.ev_append] at step
  have len : q ≤ q + O.d * (L.p : Int) := by
    have := Int.mul_nonneg (Int.natCast_nonneg O.d) (Int.natCast_nonneg L.p)
    omega
  have va : L.vtx q = x * S.ev B := by
    rw [L.vtx_sg len, L.sg_phase ph O.d rfl] at v
    apply mul_right_cancel (b := S.ev (wpow L.V O.d) * S.ev D)
    rw [← mul_assoc, v, mul_assoc, ← mul_assoc (S.ev B), step]; group
  obtain ⟨lo, head⟩ := src.before_mark (pref_of f) ph (by rw [va]; group)
  obtain ⟨hi, tail⟩ := tgt.of_mark (pref_of f) ph v
  refine ⟨lo, ?_, ?_, by omega⟩
  · rw [f, head, tail, sg_split L.lab lo (Int.le_trans len hi), sg_split L.lab len hi, L.sg_phase ph O.d rfl]
    simp only [List.append_assoc]
  · rw [L.vtx_sg lo, head, S.ev_append, ← mul_assoc] at va
    exact mul_right_cancel va

/-- The part of a way on one line does not contain `d` laps of another one. -/
theorem not_covered (dif : n.Differ m) (cn : R.Cur n.V) (cm : R.Cur m.V) (x' : Str O x z n q O.d P) (bl : m.Block x z t O.d) (ph : m.Phase t)
    (src : m.rev.IsRay x r U) (tgt : m.IsRay z e V) (lo : U.length ≤ P.length)
    (hi : P.length + O.d * n.p + V.length ≤ (O.pref (x⁻¹ * z)).length) : False := by
  obtain ⟨_, word, start, re⟩ := between_exits bl ph src tgt
  obtain ⟨T, w'⟩ := x'.word
  have l1 := congrArg List.length word
  have len := length_sg m.lab re
  rw [List.length_append, List.length_append, S.length_winv] at l1
  rw [l1] at hi
  have pw := n.sg_phase x'.phase O.d rfl
  have eq : S.winv U ++ sg m.lab (-r) e ++ V = P ++ sg n.lab q (q + O.d * n.p) ++ T := by
    rw [← word, w', pw, List.append_assoc]
  have em : ((O.d * n.p : Nat) : Int) = O.d * n.p := Int.natCast_mul _ _
  let c := -r + (P.length - U.length)
  have run := mid (u₁ := c) (u₂ := q) (k := O.d * n.p) eq (by unfold c; omega) (by unfold c; omega) (Int.le_refl _) (by omega)
    (by rw [S.length_winv]; unfold c; omega)
  apply R.no_mark_on cn cm dif.1 x'.phase (c' := c)
  refine ⟨?_, run.symm⟩
  have rc : -r ≤ c := by unfold c; omega
  have ce : c ≤ e := by unfold c; omega
  have cut : (S.winv U ++ sg m.lab (-r) c) ++ (sg m.lab c e ++ V) = P ++ (wpow n.V O.d ++ T) := by
    rw [← w', word, sg_split m.lab rc ce]; simp only [List.append_assoc]
  have lc := length_sg m.lab rc
  have head := (List.append_inj cut (by rw [List.length_append, S.length_winv]; unfold c at lc ⊢; omega)).1
  rw [m.vtx_sg rc, start, mul_assoc, ← S.ev_append, head, x'.src]

end Line

namespace Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel] {α : Type} {C : Scene R α} {X Y : Observer C} {a b' c u : Point C} {w : Int → A} {v : Nat} {D : List A}

/-- **Behind a left line.** -/
theorem LeftLine.behind (hg : O.d ≤ g) {K : List A} (ne : X ≠ Y) (wx : C.Way X.1 n) (wy : C.Way Y.1 m)
    (sx : Str O (C.pt a.1) (C.pt b'.1) n q g H) (low : H.length ≤ P.length)
    (sy : Str O (C.pt a.1) (C.pt b'.1) m t g K) (high : P.length < K.length)
    (sc : ∃ q' H', Str O (C.pt b'.1) (C.pt c.1) n.rev q' O.d H') : NoReturn.Same m.rev (C.pt a.1) (C.pt c.1) := by
  obtain ⟨qx, Hx, sx', lx⟩ := sx.back
  obtain ⟨qy, Hy, sy', ly⟩ := sy.back
  obtain ⟨qc, Hc, sc⟩ := sc
  obtain ⟨e, U, ray⟩ := n.rev.rev.exists_ray (C.pt b'.1)
  obtain ⟨j, _, h1, s1⟩ := sx'.early ray hg
  obtain ⟨i, _, _, s2⟩ := sc.early ray (Nat.le_refl _)
  let P₁ := S.winv U ++ sg n.rev.lab (-e) (n.rev.up (-e) * n.rev.p)
  have cx : R.Cur n.rev.V := wx.rev.cur X.2
  have cy : R.Cur m.rev.V := wy.rev.cur Y.2
  have dif : n.rev.Differ m.rev := ways_diff wx.rev wy.rev X.2 Y.2 (distinct ne)
  have s1d := s1.mono (show O.d ≤ j + g by omega)
  have s2d := s2.mono (show O.d ≤ i + O.d by omega)
  obtain ⟨T, w1⟩ := s1d.word
  obtain ⟨Q, w2⟩ := s2d.word
  -- `Y`, seen from `b`
  have syd := sy'.mono hg
  obtain ⟨Ty, wy'⟩ := syd.word
  have bl : m.rev.Block (C.pt b'.1) (C.pt a.1) qy O.d := ⟨Hy, Ty, by rw [wy', List.append_assoc], Line.end_of syd.phase wy' syd.src⟩
  obtain ⟨f, V, tgt⟩ := m.rev.exists_ray (C.pt a.1)
  obtain ⟨r, U', src⟩ := m.rev.rev.exists_ray (C.pt b'.1)
  by_cases past : T.length < V.length
  · exact Line.after_exit (P := P₁ ++ wpow n.rev.V O.d) (T := T) (Q := Q) tgt bl syd.phase (by rw [w1]; exact (List.append_assoc _ _ _).symm) (by rw [w2]; exact (List.append_assoc _ _ _).symm) past
  exfalso
  have tot : (O.pref ((C.pt b'.1)⁻¹ * C.pt a.1)).length = P₁.length + (O.d * n.rev.p + T.length) := by
    rw [w1, List.length_append, List.length_append (as := wpow _ _), length_wpow, n.rev.length_V]
  by_cases lo : U'.length ≤ P₁.length
  · exact Line.not_covered dif cx cy s1d bl syd.phase src tgt lo (by
      change P₁.length + _ + _ ≤ _
      omega)
  -- the laps of `Y` would lie on `X`
  have start : U'.length ≤ Hy.length := by
    obtain ⟨h0, word, _, h3⟩ := Line.between_exits bl syd.phase src tgt
    have pr := O.pref_pref ((C.pt b'.1)⁻¹ * C.pt a.1)
    rw [wy', ← List.append_assoc] at pr
    obtain ⟨_, eq⟩ := src.before_mark pr syd.phase (by rw [syd.src]; group)
    rw [eq, List.length_append, S.length_winv]; omega
  have gp : g * n.rev.p + O.d * m.rev.p ≤ g * n.rev.p + g * m.rev.p := Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _
  have expand : (j + g) * n.rev.p = j * n.rev.p + g * n.rev.p := Nat.add_mul _ _ _
  refine Str.uncovered dif.symm cy cx syd s1 ?_ ?_
  · change P₁.length ≤ _; omega
  · change _ ≤ P₁.length + _
    change Hx.length = P₁.length + _ at h1
    rw [Line.rev_p] at *
    rw [Line.rev_p] at *
    omega

end Scene.Measure
end Paths
