import InfiniteBurnside.Even.Section
/-! In the first quotient the old group is torsion-free. The
stabilizer of a line upstairs consists of integral shifts alone. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {X : Ln S} {u : G}

def TFree (G : Type) [Group G] : Prop := ∀ u : G, IsOfFinOrder u → u = 1

theorem TFree.finite {F : Subgroup G} (tf : TFree G) (fin : Finite F)
    {u : G} (hu : u ∈ F) : u = 1 := by
  obtain ⟨m,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨u,hu⟩ : F))
  exact tf _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,congrArg Subtype.val e⟩)

theorem TFree.shift {f : ℤ → S.E} (tf : TFree G) (hf : Lin S f)
    {d : ℤ} (move : ∀ i, u • f i = f (i+d)) : ∃ j : ℤ, u = sh f ^ j := by
  obtain ⟨j,rfl⟩ := shift_dvd hf move
  refine ⟨j,inv_mul_eq_one.mp ?_ |>.symm⟩
  apply tf.finite (finite_fixOn S f (I := fun _ => True) (a := 0) trivial)
  intro i _
  rw [mul_smul,inv_smul_eq_iff,move,hf.sh_zpow,mul_comm]

theorem TFree.line {u : G} (tf : TFree G) (hu : u • X = X) : ∃ j : ℤ, u = sh (rp X) ^ j := by
  have sl := rp_smul u X
  rw [hu] at sl
  obtain ⟨k,e|e⟩ := sl
  · apply tf.shift (rp_cur X).1 (d := -k)
    intro i
    have h := congrFun e (i + -k)
    simp only [shf_apply,Pi.smul_apply,neg_add_cancel_right] at h
    exact h.symm
  · have turn (i : ℤ) : u • rp X i = S.inv (rp X (-1-(i+k))) := by
      have h := congrFun e (-1-(i+k))
      simp only [shf_apply,rvl_apply,Pi.smul_apply] at h
      rw [show -1 - (-1 - (i+k) + k) = i by omega] at h
      rw [h,S.inv_inv]
    have sq : u ^ 2 = 1 := by
      apply tf.finite (finite_fixOn S (rp X) (I := fun _ => True) (a := 0) trivial)
      intro i _
      rw [pow_two,mul_smul,turn,S.smul_inv,turn,S.inv_inv]
      congr 1; omega
    exact ⟨0,by rw [zpow_zero];exact tf u (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,sq⟩)⟩

theorem shift_stays (X : Ln S) (j : ℤ) : sh (rp X) ^ j • X = X := by
  have h : sh (rp X) ^ j • mkL (rp X) (rp_cur X) = mkL (rp X) (rp_cur X) := by
    rw [smul_mkL]
    apply (mkL_eq _ _).mpr
    apply SL.symm
    refine ⟨j * per (rp X),Or.inl ?_⟩
    funext q
    exact (rp_cur X).1.sh_zpow j q
  rwa [mkL_rp] at h

/-- Translation readings for arbitrary integral powers of the primitive shift. -/
theorem shift_reading (X : Ln S) (j : ℤ) (z : OO S) (hz : z ≠ .inr X) :
    (rot R hn).p (.inr X) (sh (rp X) ^ j • z) = (rot R hn).p (.inr X) z + 4*j := by
  have hX := rp_cur X
  have hp := hX.1.pos
  have e0 : mv (sh (rp X) ^ j) (-(j * per (rp X))) (rp X) = rp X := by
    funext q
    rw [mv_apply,hX.1.sh_zpow]; congr 1; ring
  have e1 := vv_toO R hX (sh (rp X) ^ j) z (fun U hU h => hz (by
    have h1 : sh (rp X) ^ j • U = X := by
      rw [← mkL_rp U, smul_mkL]
      exact ((mkL_eq _ _).mpr h.symm).trans (mkL_rp X)
    rw [hU,smul_left_cancel _ (h1.trans (shift_stays X j).symm)]))
  have e2 := vv_mv R hX (toO_ck z) (off_ne hz) (sh (rp X) ^ j) (-(j * per (rp X)))
  rw [e0] at e2
  show rq _ _ = rq _ _ + _
  rw [e1,e2,show vv (rp X) (toO z) - 4 * -(j * per (rp X)) - (origins S).choose X =
    vv (rp X) (toO z) - (origins S).choose X + 4 * (per (rp X) * j) by ring,rq_add _ _ hp]

/-- Uniqueness is in the quotient of the set of lines by the filling kernel. -/
theorem one_circle (tf : TFree G) {z : QQ R hn} (ne : z ≠ 1)
    {Y : Ln S} (hX : AtCircle R hn X z) (hY : AtCircle R hn Y z) :
    ∃ δ ∈ KD R hn, δ • Y = X := by
  obtain ⟨u,rfl,fix⟩ := hX
  obtain ⟨v,eq,fy⟩ := hY
  obtain ⟨δ,mem,rfl⟩ := (Orb.qeq _).mp eq.symm
  obtain ⟨j,rfl⟩ := tf.line fix
  by_contra bad
  have away : (rot R hn).Nq (.inr X) (.inr Y) :=
    fun d hd e => bad ⟨d,hd,Sum.inr.inj e⟩
  obtain ⟨k,hk⟩ := (rot R hn).rot_uniq ⟨X,rfl⟩ (congrArg Sum.inr fix)
    (shift_reading R hn X j) mem (congrArg Sum.inr fy) away
  apply ne
  apply (kernel_one R hn).mpr
  rw [hk,zpow_mul,zpow_natCast]
  exact (KD R hn).zpow_mem (current_mem R hn (rp_cur X)) _
end EB
