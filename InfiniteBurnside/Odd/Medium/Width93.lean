import InfiniteBurnside.Odd.Medium.MarkSight95

/-! (O) cuts the possible overlap of two departures to less than one
whole phased lap. Together with Narrow, one exact sight from the opposite
end controls the sight from the deciding end to within four. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace Paths.Scene.Measure
variable [ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A}
    {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X Y : Observer C}
    {m : Line O} {t : Nat → G} {e r : Int}

theorem up_overlap (sep : NoReturn.Separated O) (hi : Dep m t e) (lo : Dep m.rev t r) :
    m.up e ≤ m.up (-r) + 1 := by
  apply Int.le_of_not_gt
  intro gt
  let q := m.up (-r) * (m.p : Int)
  have ph : m.Phase q := ⟨_,rfl⟩
  have le : -r ≤ q := (m.up_spec (-r)).1
  have h : q + m.p ≤ e := by
    apply Int.le_of_not_gt
    intro lt
    apply Int.not_le_of_gt gt
    rw [Line.up_iff, Int.add_mul, Int.one_mul]
    exact Int.le_of_lt lt
  obtain ⟨i, fi⟩ := hi
  obtain ⟨j, fj⟩ := lo
  let a := t (i+j)
  obtain ⟨B, b⟩ := fi (i+j) (by omega)
  obtain ⟨D, d⟩ := fj (i+j) (by omega)
  obtain ⟨u,hu,_,bu⟩ := b.at (-q).toNat
  obtain ⟨v,hv,_,dv⟩ := d.at (q + m.p).toNat
  have l : m.pos u ≤ q := by have := m.pos_le u; omega
  have g : q + m.p ≤ -(m.rev.pos v) := by have := m.rev.pos_le v; omega
  have p : sg m.lab q (q + m.p) = m.V := by
    rw [m.sg_phase ph 1 (by simp), wpow_succ, wpow_zero, List.append_nil]
  have left : O.pref ((m.back u)⁻¹ * a) = (m.W ++ sg m.lab (m.pos u) q) ++ m.V ++ (sg m.lab (q + m.p) e ++ B) := by
    rw [sg_split m.lab l (by omega : q ≤ e), sg_split m.lab (by omega : q ≤ q + m.p) h, p] at bu
    simpa only [a, Line.far, List.append_assoc] using bu
  have right : O.pref (a⁻¹ * m.rev.back v) = (S.winv D ++ sg m.lab (-r) q) ++ m.V ++ (sg m.lab (q + m.p) (-(m.rev.pos v)) ++ S.winv m.rev.W) := by
    rw [reflect O (m.rev.back v) a]
    change S.winv (m.rev.far v (t (i+j))) = _
    rw [dv, m.rev_sg, S.winv_append, S.winv_append, S.winv_winv,
      sg_split m.lab le (by omega : q ≤ -(m.rev.pos v)), sg_split m.lab (by omega : q ≤ q + m.p) g,p]
    simp only [List.append_assoc]
  apply sep m.lapV right left
  have src : m.back u * S.ev (m.W ++ sg m.lab (m.pos u) q) = m.vtx q := by
    rw [Line.back, S.ev_append, m.vtx_sg l]; group
  rw [src]
  have w := O.ev_pref (a⁻¹ * m.rev.back v)
  rw [right, S.ev_append, S.ev_append, ← p, S.ev_append (sg _ _ _), m.ev_sg g, m.ev_sg (by omega : q ≤ q + m.p)] at w
  unfold Line.back at w
  rw [m.rev_vtx, S.ev_winv] at w
  generalize S.ev (S.winv D ++ sg m.lab (-r) q) = z at *
  apply mul_right_cancel (b := (m.vtx q)⁻¹ * (m.vtx (q + m.p)) * ((m.vtx (q + m.p))⁻¹ * m.vtx (-(m.rev.pos v)) * (S.ev m.rev.W)⁻¹))
  rw [mul_assoc a, ← mul_assoc z, w]; group

theorem up_diff4 [W : Narrow O] (sep : NoReturn.Separated O)
    {e' : Int} {t' : Nat → G}
    (hi : Dep m t e) (lo : Dep m.rev t r)
    (hi' : Dep m t' e') (lo' : Dep m.rev t' r) :
    Tight.dst (m.up e) (m.up e') ≤ 4 := by
  have w := W.three _ _ _ _ hi lo
  have w' := W.three _ _ _ _ hi' lo'
  have := up_overlap sep hi lo
  have := up_overlap sep hi' lo'
  unfold Line.width at *
  unfold Tight.dst; omega

end Paths.Scene.Measure
