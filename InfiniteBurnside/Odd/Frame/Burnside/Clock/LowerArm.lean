import InfiniteBurnside.Odd.Frame.Burnside.Clock.Paths
import InfiniteBurnside.Odd.Frame.Burnside.Basis.ThueMorse
import InfiniteBurnside.Odd.Frame.Burnside.Clock.Trace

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

end Paths
