import Burnside381.Odd.Frame.Burnside.Clock.Paths
import Burnside381.Odd.Frame.Burnside.Basis.ThueMorse
import Burnside381.Odd.Frame.Burnside.Clock.Trace

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}

namespace Line
/-- The entry on the terminal line can also be read from that line's
backward end. In particular the cut is uniform in the two far indices. -/
theorem Run.flip (ρ : Run ℓ m.rev) (i : Nat) (hi : ρ.i₁ ≤ i) :
    m.IsRay (ℓ.back i) (-ρ.s) (S.winv (ρ.U i)) := by
  constructor
  · obtain ⟨P, x, hx, ne⟩ := ρ.last i hi
    intro y Q hy
    rw [hx, S.winv_append, S.winv_singleton, List.cons_append, List.nil_append] at hy
    injection hy with h1 _
    rw [← h1]
    intro g
    apply ne
    rw [m.rev_lab, show -(ρ.s - 1) - 1 = -ρ.s by omega, ← g, S.bar_bar]
  refine ⟨ρ.j₁, fun j hj => ?_⟩
  obtain ⟨l, h⟩ := ρ.word i j hi hj
  rw [rev_pos] at l h
  rw [rev_rev] at h
  refine ⟨by omega, ?_⟩
  rw [far_swap, h, S.winv_append, S.winv_append, rev_Z, rev_sg,
    S.winv_winv, S.winv_winv, Int.neg_neg, List.append_assoc]

theorem Run.flip_dep (ρ : Run ℓ m.rev) (d : Dep m ℓ.back h) : h = -ρ.s :=
  Dep.unique d ⟨ρ.i₁, fun i hi => ⟨_, ρ.flip i hi⟩⟩

/-- At a strict branch the shared part is on the initial line. -/
theorem branch_stop {a b : G} {i : Nat} {U V P T W : List A} {h f : Int}
    (l : m.pos i ≤ h) (r : m.pos i ≤ f) (ne : h ≠ f)
    (u : m.IsRay a h U) (v : m.IsRay b f V)
    (eq : m.W ++ sg m.lab (m.pos i) h ++ U = P ++ T)
    (eq' : m.W ++ sg m.lab (m.pos i) f ++ V = P ++ W) :
    P.length ≤ (m.W ++ sg m.lab (m.pos i) h).length := by
  rcases Int.lt_or_gt_of_ne ne with lt | lt
  · exact stop_len eq eq' u.stop l lt
  have l₁ := stop_len eq' eq v.stop r lt
  have := length_sg m.lab l
  have := length_sg m.lab r
  simp only [List.length_append] at l₁ ⊢
  omega

/-- A low reading forces the terminal run to start before the displayed lap.
Only the distinctness of the raw departures is used on the other line. -/
theorem Run.low (ρ : Run ℓ m.rev) (deep : Deep O.pref O.d ℓ.V)
    (ds : Dep ℓ s e) (dk : Dep ℓ m.back k) (dt : Dep m s f)
    (ne : f ≠ -ρ.s) {q : Int} (hq : ℓ.Phase q) (eq : e ≤ q) (qk : q + O.e * ℓ.p ≤ k) :
    ρ.σ ≤ q + O.e * ℓ.p := by
  obtain ⟨k₀, u⟩ := ds
  obtain ⟨k₁, v⟩ := dt
  obtain ⟨R₁, hr⟩ := u (k₀ + k₁) (by omega)
  obtain ⟨R₂, ht⟩ := v (k₀ + k₁) (by omega)
  obtain ⟨j₀, b⟩ := dk
  obtain ⟨j, hj, r, fr⟩ := ht.at (j₀ + ρ.j₁)
  obtain ⟨R', hd⟩ := b j (by omega)
  obtain ⟨L, hl⟩ := hr.ahead hd deep hq eq qk
  let E := q + O.e * ℓ.p
  let tail := sg ℓ.lab E k ++ R'
  obtain ⟨i, hi, p, fa⟩ := hd.at (ρ.i₁ + (-E).toNat)
  have t : ℓ.pos i ≤ E := by have := ℓ.pos_le i; omega
  have fa' : ℓ.far i (m.back j) = (ℓ.W ++ sg ℓ.lab (ℓ.pos i) E) ++ tail := by
    unfold tail
    rw [fa, sg_split ℓ.lab t qk]; simp only [List.append_assoc]
  have fr' : m.far j (s (k₀ + k₁)) = S.winv tail ++ S.winv (L ++ [ℓ.lab (-1)]) := by
    have h0 : O.pref ((s (k₀ + k₁))⁻¹ * m.back j) = (L ++ [ℓ.lab (-1)]) ++ tail := by
      rw [hl, List.append_assoc]; rfl
    unfold far
    rw [← S.winv_append, ← h0, ← O.pref_inv]
    simp only [mul_inv_rev, inv_inv]
  obtain ⟨l, hw⟩ := ρ.word i j (by omega) (by omega)
  rw [rev_pos] at l hw
  rw [rev_rev] at hw
  have hw' : m.far j (ℓ.back i) = m.W ++ sg m.lab (m.pos j) (-ρ.s) ++ S.winv (ρ.U i) := by
    rw [far_swap, hw, S.winv_append, S.winv_append, rev_Z, rev_sg,
      S.winv_winv, S.winv_winv, Int.neg_neg, List.append_assoc]
  have eq' : m.W ++ sg m.lab (m.pos j) (-ρ.s) ++ S.winv (ρ.U i) =
      S.winv tail ++ S.winv (ℓ.W ++ sg ℓ.lab (ℓ.pos i) E) := by
    rw [← hw', far_swap, fa', S.winv_append]
  have bound := branch_stop (m := m) (i := j) (by omega : m.pos j ≤ -ρ.s) r (Ne.symm ne)
    (ρ.flip i (by omega)) ht eq' (fr.symm.trans fr')
  have len := congrArg List.length eq'
  simp only [List.length_append, S.length_winv] at len bound
  have := length_sg ℓ.lab t
  have := ρ.len i (by omega)
  unfold E at *
  omega

theorem Run.coarse_overlap (ρ : Run ℓ m) (dk : Dep ℓ m.rev.back k)
    {q : Int} (s0 : ρ.σ ≤ q) (end0 : q + ℓ.p ≤ k) :
    ∃ η, ℓ.Runs m q η ℓ.p := by
  obtain ⟨j₀, hj⟩ := dk
  let c := ρ.s + (q - ρ.σ)
  have f : ρ.s ≤ c := by unfold c; omega
  let j := j₀ + ρ.j₁ + (c + ℓ.p).toNat
  obtain ⟨D, hd⟩ := hj j (by unfold j; omega)
  obtain ⟨i, hi, p, fa⟩ := hd.at (ρ.i₁ + (-q).toNat)
  have t : ℓ.pos i ≤ q := by have := ℓ.pos_le i; omega
  obtain ⟨l, hw⟩ := ρ.word i j (by omega) (by unfold j; omega)
  have hj0 : c + ℓ.p≤ -m.pos j := by have := m.pos_le j; unfold j at *; omega
  have eq := fa.symm.trans hw
  have hl := ρ.len i (by omega)
  refine ⟨c, ?_, mid eq t end0 f hj0 ?_⟩
  · have aux := eq
    rw [sg_split ℓ.lab t (by omega : q ≤ k), sg_split m.lab f (by omega : c≤ -m.pos j),
      ← List.append_assoc, ← List.append_assoc (as := ρ.U i)] at aux
    rw [List.append_assoc (as := ℓ.W ++ sg ℓ.lab (ℓ.pos i) q),
      List.append_assoc (as := ρ.U i ++ sg m.lab ρ.s c)] at aux
    have hp := (List.append_inj aux (by
      rw [List.length_append (as := ℓ.W), List.length_append (as := ρ.U i)]
      have := length_sg ℓ.lab t
      have := length_sg m.lab f
      unfold c at *; omega)).1
    rw [←ρ.src_at (i := i) (by omega) f, ← hp, S.ev_append, ← mul_assoc]
    have base : ℓ.back i * S.ev ℓ.W = ℓ.vtx (ℓ.pos i) := by unfold back; group
    rw [base, ℓ.vtx_sg t]
  · unfold c; omega

/-- Distinct lines can share any number of complete, phase-aligned laps
of the first line only while the stretch is shorter than one lap of the
second. A nonintegral last lap would give a border. -/
theorem lap_span (R : Ranks O) {q c' : Int} (hq : ℓ.Phase q)
    (hne : ∀ e, ¬ Shift ℓ m e) {k : Nat} (hr : Runs ℓ m q c' (k * ℓ.p)) :
    k * ℓ.p < m.p := by
  cases k with
  | zero => rw [Nat.zero_mul]; exact m.p_pos
  | succ k =>
    rw [Nat.succ_mul] at hr ⊢
    have early : k * ℓ.p < m.p := by
      apply Nat.lt_of_not_ge
      intro le
      exact hne _ (hr.mono (by omega : ℓ.p + m.p ≤ k * ℓ.p + ℓ.p)).shift
    apply Nat.lt_of_not_ge
    intro le
    by_cases eq : m.p = k * ℓ.p + ℓ.p
    · have per : Words.Per ℓ.lab (m.p : Int) := by
        intro i
        rw [eq, ← Nat.succ_mul, Int.natCast_mul]
        exact ℓ.per.add_mul _ _
      have all := same_period m.p_pos (per_shift per q) (per_shift m.per c')
        (fun x h0 h1 => seg_get hr.2 h0 (by omega))
      exact hne _ (show Runs ℓ m q c' (ℓ.p + m.p) from
        ⟨hr.1, seg_congr (fun j _ => all j)⟩).shift
    let r := m.p - k * ℓ.p
    let b := ℓ.p - r
    have decomp : m.p = k * ℓ.p + r := by unfold r; omega
    have pos : 0 < r := by omega
    have len : r < ℓ.p := by omega
    have V : ℓ.V = seg ℓ.lab q ℓ.p := by
      have h := Scene.Vis.seg_power ℓ hq 1
      rw [Nat.one_mul, wpow_succ, wpow_zero, List.append_nil] at h
      exact h.symm
    have border : seg ℓ.lab (q + r) b = seg ℓ.lab q b := by
      have tail : seg ℓ.lab (q + m.p) b = seg ℓ.lab (q + r) b := by
        rw [show q + m.p = q + r + (k : Int) * ℓ.p by rw [decomp, Int.natCast_add, Int.natCast_mul]; omega]
        exact seg_per ℓ.per _ _ _
      rw [← tail]
      apply seg_congr
      intro j hj
      rw [Int.add_assoc, seg_get hr.2 (by omega : 0 ≤ (m.p : Int) + j) (by unfold b at hj; omega),
        seg_get hr.2 (by omega : 0 ≤ (j : Int)) (by unfold b at hj; omega),
        show c' + ((m.p : Int) + j) = c' + j + m.p by omega, m.per]
    have pre : ℓ.V = seg ℓ.lab q b ++ seg ℓ.lab (q + b) r := by
      rw [V, ← seg_add, show b + r = ℓ.p by unfold b; omega]
    have suf : ℓ.V = seg ℓ.lab q r ++ seg ℓ.lab q b := by
      rw [V, ← border, ← seg_add, show r + b = ℓ.p by unfold b; omega]
    exact R.unbordered ℓ.V ℓ.lapV _ _ _ (seg_ne_nil _ _ (by unfold b; omega))
      (seg_ne_nil _ _ pos) pre suf

theorem shorter (R : Ranks O) {q c' : Int} (hq : ℓ.Phase q)
    (hne : ∀ e, ¬ Shift ℓ m e) (hr : Runs ℓ m q c' ℓ.p)
    (hp : m.p ≤ ℓ.p) : False := by
  exact Nat.not_lt.mpr hp (by simpa using lap_span R hq hne (k := 1) (by simpa))

end Line

namespace Scene
open Clock

/-- Each whole lap beyond the entry cost gives another aligned lap
in the intersection. The second period strictly exceeds their total. -/
theorem spread_run {m : Line O} {j : Nat} (pos : 0 < j)
    (lX : C.line X) (dm : Line.Differ (C.ln X) m)
    (dk : Dep (C.ln X) m.back k) (dg : Dep (C.ln X) m.rev.back f)
    (gap : (O.e + (j : Int)) * (200 * (C.ln X).p) + (C.ln X).p ≤
      (C.ln X).kap 200 f - (C.ln X).kap 200 k) :
    j * (C.ln X).p < m.p ∧ ∃ q t, (C.ln X).Phase q ∧
      Line.Runs (C.ln X) m q t (j * (C.ln X).p) := by
  obtain ⟨e₁, R₁, j₁, _, h₁⟩ := dm.ray_end
  obtain ⟨e₂, R₂, j₂, _, h₂⟩ := dm.rev_right.ray_end
  have h1 : k = e₁ := Dep.unique dk ⟨j₁, fun j hj => ⟨_, h₁ j hj⟩⟩
  have h2 : f = e₂ := Dep.unique dg ⟨j₂, fun j hj => ⟨_, h₂ j hj⟩⟩
  subst e₁ e₂
  obtain ⟨q, hq, eq, qk⟩ := (C.ln X).laps_of_cost (d := 200) (k := O.e + (j : Int)) (by omega) gap
  rw [Int.add_mul] at qk
  obtain ⟨c, run⟩ := Line.run_between pos (C.deep X lX) h₁ h₂ hq eq (by omega)
  exact ⟨Line.lap_span R (hq.add O.e) dm.1 run, _, c, hq.add O.e, run⟩

theorem spread_longer (lX : C.line X) (lY : C.line Y)
    (ne : X ≠ Y) (dk : Dep (C.ln X) (C.ln Y).back k)
    (dg : Dep (C.ln X) (C.ln Y).rev.back f)
    (gap : 200 * (O.d * (C.ln X).p) + (C.ln X).p ≤ (C.ln X).kap 200 f - (C.ln X).kap 200 k) :
    (C.ln X).p < (C.ln Y).p := by
  simpa using (spread_run (j := 1) (by decide) lX (C.differ _ _ lX lY ne) dk dg
    (by rw [O.d_mul] at gap; rw [Int.add_mul, Int.mul_left_comm]; omega)).1

end Scene
end Paths
