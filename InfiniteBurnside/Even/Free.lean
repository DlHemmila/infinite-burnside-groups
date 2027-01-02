import InfiniteBurnside.Even.Chain

/-! A finite group of symmetries has an orbit in which all pairs are tight. The kernel has no torsion. -/
namespace EB
namespace Rot
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

/-- Lines with a long distance. -/
def Lg (x y : O) : Set O := {Z | R.L Z ∧ Z ≠ x ∧ Z ≠ y ∧ τ < R.d Z x y}
theorem Lg_fin (x y : O) : (R.Lg x y).Finite := R.pf x y

theorem Lg_self (x : O) : R.Lg x x = ∅ := by
  ext Z; constructor
  · rintro ⟨_, _, _, h⟩; unfold d at h; omega
  · exact fun h => h.elim

/-- If `u` and `v` lie far out behind `Y` and `Y'`, all long distances of `(Y, Y')` are long for `(u, v)`. -/
theorem Lg_sub {u v Y Y' : O} (hY : R.L Y) (hY' : R.L Y') (h1 : τ < R.d Y u Y') (h2 : τ < R.d Y' Y v)
    (hu : u ≠ Y) (hv : v ≠ Y') (hne : Y ≠ Y') : R.Lg Y Y' ⊆ R.Lg u v ∧ Y ∈ R.Lg u v ∧ Y ∉ R.Lg Y Y' := by
  have hu' : u ≠ Y' := by rintro rfl; unfold d at h1; omega
  have hv' : v ≠ Y := by rintro rfl; unfold d at h2; omega
  refine ⟨fun Z hZ => ?_, ?_, fun h => h.2.1 rfl⟩
  · obtain ⟨z1, z2, z3, z4⟩ := hZ
    have zu : Z ≠ u := by
      rintro rfl
      have := R.glue_end hY z1 hu hne.symm (Ne.symm z3) h1
      unfold d at z4; omega
    have zv : Z ≠ v := by
      rintro rfl
      have := R.glue_end hY' z1 hv hne (Ne.symm z2) (by rwa [d_comm])
      unfold d at z4; omega
    have e1 := R.glue_b hY z1 z2.symm hu hne.symm zu.symm z3.symm h1 z4
    have e2 := R.glue_a hY' z1 z3.symm hne hv z2.symm zv.symm h2 z4
    exact ⟨z1, zu, zv, by unfold d at *; rw [e1, e2]; exact z4⟩
  · have e := R.ps Y' Y v hY' hY hne.symm hv hv' (by unfold d at h2; exact h2)
    exact ⟨hY, hu.symm, hv'.symm, by unfold d at *; rw [e]; exact h1⟩

theorem tight_orbit (F : Subgroup G) [Finite F] (x₀ : O) : ∃ y : O, ∀ g ∈ F, R.Tight y (g • y) := by
  have hN := R.two_strong_lt
  suffices H : ∀ (m : ℕ) (x₀ : O), (∀ g ∈ F, ∀ g' ∈ F, (R.Lg (g • x₀) (g' • x₀)).ncard ≤ m) → ∃ y : O, ∀ g ∈ F, R.Tight y (g • y) by
    have : ∃ m, ∀ g ∈ F, ∀ g' ∈ F, (R.Lg (g • x₀) (g' • x₀)).ncard ≤ m := by
      have h1 : ∀ g : F, ∃ m, ∀ g' : F, (R.Lg (g.1 • x₀) (g'.1 • x₀)).ncard ≤ m := fun g => by
        obtain ⟨m, hm⟩ := (Set.finite_range (fun g' : F => (R.Lg (g.1 • x₀) (g'.1 • x₀)).ncard)).bddAbove
        exact ⟨m, fun g' => hm ⟨g', rfl⟩⟩
      choose f hf using h1
      obtain ⟨m, hm⟩ := (Set.finite_range f).bddAbove
      exact ⟨m, fun g hg g' hg' => (hf ⟨g, hg⟩ ⟨g', hg'⟩).trans (hm ⟨⟨g, hg⟩, rfl⟩)⟩
    obtain ⟨m, hm⟩ := this
    exact H m x₀ hm
  intro m
  induction m with
  | zero =>
    intro x₀ h
    refine ⟨x₀, fun g hg X h1 h2 h3 => ?_⟩
    by_contra hc
    have := h 1 F.one_mem g hg
    rw [one_smul, Nat.le_zero, Set.ncard_eq_zero (R.Lg_fin _ _)] at this
    have : X ∈ (∅ : Set O) := this ▸ (⟨h1, h2, h3, by omega⟩ : X ∈ R.Lg x₀ (g • x₀))
    exact this
  | succ m ih =>
    intro x₀ h
    by_cases ht : ∀ g ∈ F, R.Tight x₀ (g • x₀)
    · exact ⟨x₀, ht⟩
    push_neg at ht
    obtain ⟨g₀, hg₀, ht⟩ := ht
    unfold Tight at ht; push_neg at ht
    obtain ⟨X, hX, h1, h2, h3⟩ := ht
    refine ih X (fun g hg g' hg' => ?_)
    by_cases hne : g • X = g' • X
    · rw [hne, Lg_self, Set.ncard_empty]; omega
    -- elements of the orbit far out behind g X and g' X
    have far : ∀ g ∈ F, ∀ Y, Y ≠ g • X → ∃ k ∈ F, k • x₀ ≠ g • X ∧ τ < R.d (g • X) (k • x₀) Y := by
      intro g hg Y hY
      have n1 : g • x₀ ≠ g • X := fun h => h1 (smul_left_cancel g h).symm
      have n2 : (g * g₀) • x₀ ≠ g • X := fun h => h2 (by rw [mul_smul] at h; exact (smul_left_cancel g h).symm)
      have := R.d_smul g hX h1.symm h2.symm
      rw [← mul_smul] at this
      have t := R.d_tri (g • X) (g • x₀) Y ((g * g₀) • x₀)
      by_cases c : τ < R.d (g • X) (g • x₀) Y
      · exact ⟨g, hg, n1, c⟩
      · exact ⟨g * g₀, F.mul_mem hg hg₀, n2, by rw [d_comm]; omega⟩
    obtain ⟨k, hk, k1, k2⟩ := far g hg (g' • X) (Ne.symm hne)
    obtain ⟨k', hk', k1', k2'⟩ := far g' hg' (g • X) hne
    obtain ⟨s1, s2, s3⟩ := R.Lg_sub (R.L_smul g X hX) (R.L_smul g' X hX) k2 (by rwa [d_comm]) k1 k1' hne
    have := Set.ncard_lt_ncard (⟨s1, fun hc => s3 (hc s2)⟩ : R.Lg (g • X) (g' • X) ⊂ R.Lg (k • x₀) (k' • x₀)) (R.Lg_fin _ _)
    have := h k hk k' hk'
    omega

theorem ρ_free {X z : O} (hX : R.L X) (hz : z ≠ X) {r : G} (hr : r ∈ R.H X) {m : ℕ} (hm : 0 < m) (h : r ^ m = 1) : r = 1 := by
  have hN := R.hN
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr
  have := R.p_pow hX hz (k * m)
  rw [zpow_mul, zpow_natCast, h, one_smul] at this
  have h1 : (2 * N * (k * m) : ℤ) = 0 := by linarith
  have : k = 0 := by
    rcases mul_eq_zero.mp h1 with h2 | h2
    · omega
    · rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega
  rw [this, zpow_zero]

/-- The kernel has no torsion. -/
theorem D_tf {o : O} (ho : ¬ R.L o) {δ : G} (hδ : δ ∈ R.D) {m : ℕ} (hm : 0 < m) (h : δ ^ m = 1) : δ = 1 := by
  have : Finite (Subgroup.zpowers δ) := by
    refine Set.Finite.to_subtype (((Set.finite_Iio m).image (fun i : ℕ => δ ^ i)).subset ?_)
    rintro _ ⟨k, rfl⟩
    have h0 : (0 : ℤ) < m := by omega
    refine ⟨(k % m).toNat, ?_, ?_⟩
    · have := Int.emod_lt_of_pos k h0; show _ < m; omega
    · show δ ^ (k % m).toNat = δ ^ k
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))]
      conv_rhs => rw [← Int.emod_add_mul_ediv k m, zpow_add, zpow_mul, zpow_natCast, h, one_zpow, mul_one]
  obtain ⟨y, hy⟩ := R.tight_orbit (Subgroup.zpowers δ) o
  rcases R.stab hδ (hy δ (Subgroup.mem_zpowers δ)) with h1 | ⟨h1, h2⟩
  · exact h1
  · exact R.ρ_free h1 (z := o) (fun h => ho (h ▸ h1)) h2 hm h

end Rot
end EB
