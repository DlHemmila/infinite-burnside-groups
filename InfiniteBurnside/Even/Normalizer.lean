import InfiniteBurnside.Even.TwoCircles
/-! An infinite order element cannot normalize a finite subgroup
which fails to lift. This works at every rank. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem AtCircle.finite_order {X : Ln S} {z : QQ R hn} (mem : AtCircle R hn X z) :
    IsOfFinOrder z := by
  obtain ⟨u,rfl,hu⟩ := mem
  have sl := rp_smul u X
  rw [hu] at sl
  apply isOfFinOrder_iff_pow_eq_one.mpr
  obtain ⟨k,e|e⟩ := sl
  · refine ⟨n,by omega,current_killed R hn (rp_cur X) (s := -k) ?_⟩
    intro i
    have a := congrFun e (i + -k)
    simp only [shf_apply,Pi.smul_apply,neg_add_cancel_right] at a
    exact a.symm
  · have turn (i : ℤ) : u • rp X i = S.inv (rp X (-1-(i+k))) := by
      have a := congrFun e (-1-(i+k))
      simp only [shf_apply,rvl_apply,Pi.smul_apply] at a
      rw [show -1 - (-1 - (i+k) + k) = i by omega] at a
      rw [a,S.inv_inv]
    refine ⟨2*n,by omega,?_⟩
    change (QuotientGroup.mk' (KD R hn) u)^(2*n) = 1
    rw [pow_mul,← map_pow]
    apply current_killed R hn (rp_cur X) (s := 0)
    intro i
    rw [pow_two,mul_smul,turn,S.smul_inv,turn,S.inv_inv]
    congr 1; omega

theorem circle_shift {w t : QQ R hn} {X : Ln S} (u : G)
    (e : (u : QQ R hn) = t) (h : AtCircle R hn X (t⁻¹*w*t)) :
    AtCircle R hn (u • X) w := by
  subst t
  obtain ⟨v,hv,fix⟩ := h
  refine ⟨u*v*u⁻¹,?_,?_⟩
  · change QuotientGroup.mk' (KD R hn) (u*v*u⁻¹) = w
    change QuotientGroup.mk' (KD R hn) v = (QuotientGroup.mk' (KD R hn) u)⁻¹ * w * _ at hv
    rw [map_mul,map_mul,map_inv,hv]
    simp [mul_assoc]
  · rw [mul_smul,inv_smul_smul,mul_smul,fix]

/-- Even a common subgroup of the two circle stabilizers lifts. -/
theorem overlap_lifts {K : Subgroup (QQ R hn)} (fin : Finite K) {t : QQ R hn}
    (inf : ¬IsOfFinOrder t) {X : Ln S}
    (left : ∀ w ∈ K, AtCircle R hn X w)
    (right : ∀ w ∈ K, AtCircle R hn X (t⁻¹*w*t)) :
    ∃ F, LiftOf R hn K F := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨δ,d,h,_⟩ := (rot R hn).exists_tight (.inr X) (.inr (u • X))
  have e : (↑(δ*u) : QQ R hn) = (u : QQ R hn) :=
    ((Orb.qeq (KD R hn)).mpr ⟨δ,d,rfl⟩).symm
  have ne : (δ*u) • X ≠ X :=
    fun fix => inf (AtCircle.finite_order R hn (X := X) ⟨δ*u,e,fix⟩)
  refine two_circle_lift R hn fin ne ?_ left (fun w m => circle_shift R hn _ e (right w m))
  rw [mul_smul]
  exact h

theorem normalizer_lifts {K : Subgroup (QQ R hn)} (fin : Finite K) {t : QQ R hn}
    (inf : ¬IsOfFinOrder t) (norm : ∀ k, k ∈ K ↔ t*k*t⁻¹ ∈ K) :
    ∃ F, LiftOf R hn K F := by
  rcases finite_or_circle R hn K fin with h|⟨X,h⟩
  · exact h
  apply overlap_lifts R hn fin inf h
  intro w mem
  apply h
  apply (norm _).mpr
  rw [show t * (t⁻¹ * w * t) * t⁻¹ = w by group]
  exact mem
end EB
