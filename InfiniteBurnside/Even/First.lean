import InfiniteBurnside.Even.Cyclic
/-! The first filling has particularly rigid fusion. Two elements of
a finite subgroup conjugate anywhere in the quotient must be equal. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {X : Ln S}

theorem AtCircle.comm {a b : QQ R hn} (tf : TFree G)
    (u : AtCircle R hn X a) (v : AtCircle R hn X b) : Commute a b := by
  obtain ⟨g,rfl,hg⟩ := u
  obtain ⟨w,rfl,hw⟩ := v
  obtain ⟨i,rfl⟩ := tf.line hg
  obtain ⟨j,rfl⟩ := tf.line hw
  exact ((Commute.refl (sh (rp X))).zpow_zpow i j).map (QuotientGroup.mk' _)

/-- A transporter of a single nonidentity element has to preserve
the circle. There is no normalizer assumption. -/
theorem transporter (tf : TFree G) {w t : QQ R hn} (ne : w ≠ 1)
    (m : AtCircle R hn X w) (h : AtCircle R hn X (t⁻¹*w*t)) : AtCircle R hn X t := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨v,hv,fix⟩ := h
  have mt : AtCircle R hn (u • X) w := by
    refine ⟨u*v*u⁻¹,?_,?_⟩
    · change QuotientGroup.mk' (KD R hn) (u*v*u⁻¹) = w
      change QuotientGroup.mk' (KD R hn) v = (QuotientGroup.mk' (KD R hn) u)⁻¹ * w * _ at hv
      rw [map_mul,map_mul,map_inv,hv]
      simp [mul_assoc]
    · rw [mul_smul,inv_smul_smul,mul_smul,fix]
  obtain ⟨δ,d,r⟩ := one_circle R hn tf ne m mt
  exact ⟨δ*u,((Orb.qeq (KD R hn)).mpr ⟨δ,d,rfl⟩).symm,by rw [mul_smul,r]⟩

theorem trivial_fusion (tf : TFree G) {K : Subgroup (QQ R hn)} (fin : Finite K)
    {w t : QQ R hn} (m : w ∈ K) (h : t⁻¹*w*t ∈ K) : Commute w t := by
  by_cases zero : w = 1
  · rw [zero]; exact Commute.one_left _
  rcases finite_or_circle R hn K fin with ⟨F,hF⟩|⟨X,hX⟩
  · obtain ⟨u,mem,rfl⟩ := hF.2.2.1 _ m
    exact (zero (by rw [tf.finite hF.1 mem];rfl)).elim
  · exact AtCircle.comm R hn tf (hX w m) (transporter R hn tf zero (hX w m) (hX _ h))

theorem first_finite_input (tf : TFree G) : FiniteInput (QQ R hn) n where
  orbit := by
    intro K fin t w h j
    have m := h 0 (by decide)
    have z := h 1 (by decide)
    simp only [pow_zero,pow_one,inv_one,one_mul,mul_one] at m z
    have c := (trivial_fusion R hn tf fin m z).zpow_right j
    rw [mul_assoc,c.eq,inv_mul_cancel_left]
    exact m
  model := by
    intro K fin t h
    refine ⟨1,one_pow n,?_⟩
    intro w m
    have e : (t⁻¹)⁻¹*w*t⁻¹ ∈ K := by rw [inv_inv];exact (h w).mp m
    have c := trivial_fusion R hn tf fin m e
    have p : w ^ n = 1 := by
      rcases finite_or_circle R hn K fin with ⟨F,hF⟩|⟨X,hX⟩
      · obtain ⟨u,mem,rfl⟩ := hF.2.2.1 _ m
        rw [tf.finite hF.1 mem]
        exact one_pow n
      · obtain ⟨u,rfl,fix⟩ := hX w m
        obtain ⟨i,rfl⟩ := tf.line fix
        exact current_killed R hn (rp_cur X) ((rp_cur X).1.sh_zpow i)
    rw [mul_one,one_mul,inv_one,mul_one,mul_assoc,c.eq,mul_inv_cancel_left]
    exact ⟨p,rfl⟩

theorem Base.freeTF : TFree EPaths.Free.FG :=
  fun _ h => Base.noFinite h.finite_zpowers.to_subtype (Subgroup.mem_zpowers _)

end EB
