import InfiniteBurnside.Even.SmallOrbits
import InfiniteBurnside.Even.Normalizer
/-! Transport a simultaneous conjugacy on any finite list in one
lift back to the old group. Link the abstract conjugacy theorem
to the half-turn condition and the small-point induction. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

theorem partial_fusion (hh : (rot R hn).Half) (sm : SmallOrbits S)
    {F : Subgroup G} (fin : Finite F) {ι : Type} (a b : ι → G)
    (fa : ∀ i, a i ∈ F) (fb : ∀ i, b i ∈ F) (t : QQ R hn)
    (eq : ∀ i, t * (a i : QQ R hn) * t⁻¹ = (b i : QQ R hn)) :
    ∃ c : G, ∀ i, c * a i * c⁻¹ = b i := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨y,near⟩ := sm F fin
  let z : OO S := .inl y
  have free : ∀ u : G, u • z = z → u = 1 := fun u h =>
    mul_right_cancel (show u*y = 1*y by rw [one_mul];exact Sum.inl.inj h)
  have pt : ¬(rot R hn).L z := by rintro ⟨X,e⟩; unfold z at e; cases e
  have gp : ¬(rot R hn).L (g • z) := fun h =>
    pt (((rot R hn).L_smul_iff _ _).mp h)
  have perF (w : G) (m : w ∈ F) : ∃ j : ℕ, 0 < j ∧ w^j = 1 := by
    obtain ⟨j,p,u⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨w,m⟩ : F))
    exact ⟨j,p,congrArg Subtype.val u⟩
  have percon (w : G) (m : w ∈ F) : ∃ j : ℕ, 0 < j ∧ (g*w*g⁻¹)^j = 1 := by
    obtain ⟨j,p,u⟩ := perF _ m
    exact ⟨j,p,by rw [conj_pow,u];group⟩
  have q : ∃ r : G, ∀ i, r * (g*a i*g⁻¹) * r⁻¹ = b i := by
    apply (rot R hn).conj_lifts hh (fun i => g*a i*g⁻¹) b gp pt free
    · intro i
      apply (kernel_one R hn).mp
      let π := QuotientGroup.mk' (KD R hn)
      change π _ = 1
      rw [map_mul,map_inv,map_mul,map_mul,map_inv]
      exact mul_inv_eq_one.mpr (eq i)
    · exact fun i => percon _ (fa i)
    · intro i j
      rw [show g*a i*g⁻¹*(g*a j*g⁻¹)⁻¹ = g*(a i*(a j)⁻¹)*g⁻¹ by group]
      exact percon _ (F.mul_mem (fa i) (F.inv_mem (fa j)))
    · intro i k X hX
      simp only [conj_pow, mul_smul, inv_smul_smul]
      rw [
        (rot R hn).d_pt g hX pt (fun h => pt (((rot R hn).L_smul_iff _ _).mp h))]
      exact (near _ (F.pow_mem (fa i) k)).close R hn ((rot R hn).L_smul _ _ hX)
    · intro i k X hX
      exact (near _ (F.pow_mem (fb i) k)).close R hn hX
  obtain ⟨r,hr⟩ := q
  exact ⟨r*g,fun i => by rw [← hr i];group⟩
end EB
