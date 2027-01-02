import InfiniteBurnside.Even.Slide

/-! At a path of least energy carrying a specified segment, a half-turn
or greater forces a long current subsegment of the specified segment itself. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {a b : G} {X : Ln S}

theorem far96
    (gap : (2 * n : ℤ) ≤ (rot R hn).p (.inr X) (.inl b) - (rot R hn).p (.inr X) (.inl a)) :
    ∃ c, seg (rp X) c (96 * per (rp X)) <:+: S.path a b := by
  have hf := rp_cur X
  have hp := hf.1.pos
  have h : 480 ≤ rq (vv (rp X) (.pt b) - (origins S).choose X) (per (rp X)) -
      rq (vv (rp X) (.pt a) - (origins S).choose X) (per (rp X)) :=
    le_trans (by omega : (480:ℤ) ≤ 2 * n) gap
  have far : 478 * per (rp X) < vv (rp X) (.pt b) - vv (rp X) (.pt a) := by
    have e := rq_far hf.1.pos h
    rw [show (480 - 2 : ℤ) = 478 by decide] at e
    omega
  have oa : Off (rp X) (.pt a) := ⟨trivial,trivial⟩
  have ob : Off (rp X) (.pt b) := ⟨trivial,trivial⟩
  have dim := far_run R (x := .pt a) (z := .pt b) hf trivial trivial oa ob far
  have long : 96 * (per (rp X) : ℤ) ≤ Lv (rp X) (.pt b) - Rv (rp X) (.pt a) := by
    rw [sub_mul] at dim
    omega
  obtain ⟨c,onF,_⟩ := run_of R (u := .pt a) (v := .pt b) hf.1 trivial trivial trivial oa ob (by omega)
  refine ⟨Rv (rp X) (.pt a),pl_infix (c := Rv (rp X) (.pt a)-c) ?_ ?_⟩
  · intro e
    have l := congrArg List.length e
    rw [length_seg,List.length_nil] at l
    omega
  intro i hi
  rw [length_seg] at hi
  rw [seg_get _ _ _ _ hi, onF _ (by omega) (by omega)]
  congr 2
  omega

theorem one_tick (X : Ln S) (a : G) :
    (rot R hn).p (.inr X) (.inl (sh (rp X)*a)) = (rot R hn).p (.inr X) (.inl a) + 4 := by
  have hf := rp_cur X
  have eq : mv (sh (rp X)) (-(per (rp X) : ℤ)) (rp X) = rp X := by
    funext j
    rw [mv_apply,hf.1.sh_spec]; congr 1; omega
  have h := vv_mv R hf (z := .pt a) trivial ⟨trivial,trivial⟩ (sh (rp X)) (-(per (rp X):ℤ))
  rw [eq] at h
  change vv (rp X) (.pt (sh (rp X)*a)) = _ at h
  change rq (vv (rp X) (.pt (sh (rp X)*a)) - (origins S).choose X) _ =
      rq (vv (rp X) (.pt a) - (origins S).choose X) _ + 4
  rw [h,show vv (rp X) (.pt a) - 4 * -(per (rp X):ℤ) - (origins S).choose X =
      vv (rp X) (.pt a) - (origins S).choose X + 4 * (per (rp X) * (1:ℤ)) by ring,
      rq_add _ _ hf.1.pos, mul_one]

noncomputable abbrev cost (x y : G) := (rot R hn).E (.inl x) (.inl y)

theorem slide_less
    (gap : (2 * n : ℤ) ≤ (rot R hn).p (.inr X) (.inl b) - (rot R hn).p (.inr X) (.inl a)) :
    cost R hn (sh (rp X)*a) b < cost R hn a b ∧
    cost R hn a ((sh (rp X))⁻¹*b) < cost R hn a b := by
  have hx : (rot R hn).L (.inr X) := ⟨X,rfl⟩
  have hg : sh (rp X) • (Sum.inr X : OO S) = .inr X := by
    have := mkL_shift (rp_cur X) 1
    rw [mkL_rp,pow_one] at this
    exact congrArg Sum.inr this
  have e := (rot R hn).E_smul (sh (rp X)) (.inl a) (.inr X)
  rw [hg] at e
  change (rot R hn).E (.inl (sh (rp X)*a)) (.inr X) = _ at e
  have eq := one_tick R hn X a
  have far : 239 < (rot R hn).d (.inr X) (.inl a) (.inl b) := by unfold Rot.d; omega
  have far' : 239 < (rot R hn).d (.inr X) (.inl (sh (rp X)*a)) (.inl b) := by unfold Rot.d; omega
  have dec : cost R hn (sh (rp X)*a) b < cost R hn a b := by
    unfold cost
    rw [(rot R hn).E_split hx (by simp) (by simp) far',
        (rot R hn).E_split hx (by simp) (by simp) far, e]
    unfold Rot.d; omega
  have back : cost R hn (sh (rp X)*a) b = cost R hn a ((sh (rp X))⁻¹*b) := by
    have l : cost R hn (sh (rp X)*a) (sh (rp X)*((sh (rp X))⁻¹*b)) = cost R hn a ((sh (rp X))⁻¹*b) :=
      (rot R hn).E_smul (sh (rp X)) (.inl a) (.inl ((sh (rp X))⁻¹*b))
    rwa [mul_inv_cancel_left] at l
  exact ⟨dec,back ▸ dec⟩

theorem small_clear {w : List S.E} (small : NoLong S w) (hit : w <:+: S.path a b)
    (least : ∀ u v, w <:+: S.path u v → cost R hn a b ≤ cost R hn u v) (X : Ln S) :
    (rot R hn).p (.inr X) (.inl b) - (rot R hn).p (.inr X) (.inl a) < (2 * n : ℤ) := by
  by_contra! gap
  obtain ⟨c,e⟩ := far96 R hn gap
  have d := slide_less R hn gap
  rcases slide R small hit (rp_cur X) e with t|t
  · exact (not_lt_of_ge (least _ _ t)) d.1
  · exact (not_lt_of_ge (least _ _ t)) d.2

/-- We are free to change both witnesses of occurrence. No quotient
representative of an endpoint is required to stay fixed. -/
theorem clearance {w : List S.E} (small : NoLong S w) (hit : w <:+: S.path a b) :
    ∃ u v, w <:+: S.path u v ∧ ∀ X : Ln S, (rot R hn).d (.inr X) (.inl u) (.inl v) < 2 * n := by
  let P := fun l : ℕ => ∃ u v, w <:+: S.path u v ∧ cost R hn u v = l
  have ex : ∃ l, P l := ⟨_,a,b,hit,rfl⟩
  obtain ⟨l,⟨u,v,t,rfl⟩,low⟩ := leastNat ex
  have min0 : ∀ x y, w <:+: S.path x y → cost R hn u v ≤ cost R hn x y :=
    fun x y b => low _ ⟨x,y,b,rfl⟩
  have t' : rl w <:+: S.path v u := by rw [S.rev_path]; exact infix_rl t
  have min1 : ∀ x y, rl w <:+: S.path x y → cost R hn v u ≤ cost R hn x y := by
    intro x y h
    have h' := infix_rl h
    rw [rl_rl] at h'
    have a' : w <:+: S.path y x := by rw [S.rev_path]; exact h'
    unfold cost
    rw [Rot.E_comm,(rot R hn).E_comm (.inl x) (.inl y)]
    exact min0 _ _ a'
  refine ⟨u,v,t,?_⟩
  intro X
  have one := small_clear R hn small t min0 X
  have two := small_clear R hn small.rev t' min1 X
  unfold Rot.d
  omega
end EB
