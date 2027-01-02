import InfiniteBurnside.Even.Free

/-! Readings on circles: distances modulo full turns. -/
namespace EB

/-- Distance of an integer to the nearest multiple of `2 * N`. -/
noncomputable def cn (N : ℕ) (a : ℤ) : ℕ := sInf {k : ℕ | ∃ m : ℤ, k = (a - 2 * (N * m)).natAbs}

theorem cn_mem (N : ℕ) (a : ℤ) : ∃ m : ℤ, cn N a = (a - 2 * (N * m)).natAbs :=
  Nat.sInf_mem (s := {k : ℕ | ∃ m : ℤ, k = (a - 2 * (N * m)).natAbs}) ⟨_, 0, rfl⟩
theorem cn_le (N : ℕ) (a m : ℤ) : cn N a ≤ (a - 2 * (N * m)).natAbs := Nat.sInf_le ⟨m, rfl⟩
theorem cn_abs (N : ℕ) (a : ℤ) : cn N a ≤ a.natAbs := by simpa using cn_le N a 0
theorem cn_leN {N : ℕ} (hN : 0 < N) (a : ℤ) : cn N a ≤ N := by
  have h1 := cn_le N a ((a + N) / (2 * N))
  have h2 := Int.emod_nonneg (a + N) (show (2 * N : ℤ) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (a + N) (show (0 : ℤ) < 2 * N by omega)
  have h4 := Int.emod_add_mul_ediv (a + N) (2 * N)
  have h5 : (2 * (N : ℤ)) * ((a + N) / (2 * N)) = 2 * (N * ((a + N) / (2 * N))) := by ring
  rw [h5] at h4
  generalize (N : ℤ) * ((a + N) / (2 * N)) = t at *
  omega
theorem cn_add (N : ℕ) (a b : ℤ) : cn N (a + b) ≤ cn N a + cn N b := by
  obtain ⟨m, h1⟩ := cn_mem N a
  obtain ⟨k, h2⟩ := cn_mem N b
  have h3 := cn_le N (a + b) (m + k)
  rw [h1, h2]; rw [mul_add] at h3
  omega
theorem cn_neg (N : ℕ) (a : ℤ) : cn N (-a) = cn N a := by
  have one : ∀ a, cn N (-a) ≤ cn N a := by
    intro a
    obtain ⟨m, h1⟩ := cn_mem N a
    have h3 := cn_le N (-a) (-m)
    rw [h1]; rw [mul_neg] at h3; omega
  have := one (-a); rw [neg_neg] at this
  exact le_antisymm (one a) this
theorem cn_congr {N : ℕ} {a b : ℤ} (h : (2 * N : ℤ) ∣ a - b) : cn N a = cn N b := by
  obtain ⟨k, hk⟩ := h
  have hk : a - b = 2 * (N * k) := by rw [hk]; ring
  obtain ⟨m, h1⟩ := cn_mem N a
  obtain ⟨l, h2⟩ := cn_mem N b
  have h3 := cn_le N a (l + k)
  have h4 := cn_le N b (m - k)
  rw [mul_add] at h3; rw [mul_sub] at h4
  omega
theorem cn_zero {N : ℕ} {a : ℤ} : cn N a = 0 ↔ (2 * N : ℤ) ∣ a := by
  constructor
  · intro h
    obtain ⟨m, h1⟩ := cn_mem N a
    exact ⟨m, by rw [mul_assoc]; omega⟩
  · rintro ⟨m, h⟩
    have := cn_le N a m
    rw [mul_assoc] at h; omega
theorem cn_small {N : ℕ} {a : ℤ} (h : a.natAbs ≤ N) : cn N a = a.natAbs := by
  refine le_antisymm (cn_abs N a) ?_
  obtain ⟨m, h1⟩ := cn_mem N a
  rw [h1]
  rcases Rot.mulN N m with ⟨_, h2⟩ | h2 | h2 <;> omega

theorem dvd2 {N : ℕ} {a : ℤ} (h : (2 * N : ℤ) ∣ a) : ∃ k : ℤ, a = 2 * (N * k) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [hk]; ring⟩

namespace Rot
open Relation
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

/-- `z` is not a translate of `X` under the kernel. -/
def Nq (X z : O) : Prop := ∀ δ ∈ R.D, δ • z ≠ X

theorem nq_pt {X z : O} (hX : R.L X) (hz : ¬ R.L z) : R.Nq X z := fun δ _ h => hz ((R.L_smul_iff δ z).mp (h ▸ hX))

theorem Nq.symm {X z : O} (h : R.Nq X z) : R.Nq z X := fun δ hδ h1 => h δ⁻¹ (R.D.inv_mem hδ) (by rw [← h1, inv_smul_smul])

theorem Nq.smul {X z : O} (h : R.Nq X z) (g : G) : R.Nq (g • X) (g • z) := fun δ hδ h1 => by
  refine h (g⁻¹ * δ * g) ?_ (by rw [mul_smul, mul_smul, h1, inv_smul_smul])
  have := R.D_normal.conj_mem δ hδ g⁻¹; rwa [inv_inv] at this

theorem Nq.right {X z : O} (h : R.Nq X z) {δ : G} (hδ : δ ∈ R.D) : R.Nq X (δ • z) := fun ε hε h1 =>
  h (ε * δ) (R.D.mul_mem hε hδ) (by rw [mul_smul]; exact h1)
theorem Nq.left {X z : O} (h : R.Nq X z) {δ : G} (hδ : δ ∈ R.D) : R.Nq (δ • X) z := (Nq.right R h.symm hδ).symm

theorem nq_tight {X z : O} (ht : R.Tight X z) (hz : z ≠ X) : R.Nq X z := fun δ hδ h => by
  have h1 : z = δ⁻¹ • X := by rw [← h, inv_smul_smul]
  rw [h1] at ht
  rcases R.stab (R.D.inv_mem hδ) ht with h2 | ⟨h2, h3⟩
  · exact hz (by rw [h1, h2, one_smul])
  · exact hz (by rw [h1, R.H_fix h2 h3])

/-- The reading of `z` on the circle of `X`, up to full turns. -/
noncomputable def cr (X z : O) : ℤ := R.p X ((R.exists_tight X z).choose • z)

theorem tight_dvd {X c c' : O} (hX : R.L X) (h : ReflTransGen (R.Flp X) c c') (hc : c ≠ X) :
    c' ≠ X ∧ (2 * N : ℤ) ∣ R.p X c' - R.p X c := by
  have hN := R.two_strong_lt
  induction h with
  | refl => exact ⟨hc, by simp⟩
  | @tail b b' _ h ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨_, Y, r, hY, hr, rfl, h3⟩ := h
    rcases h3 with rfl | ⟨h3, h4, h5, h6⟩
    · obtain ⟨k, _, hk⟩ := R.p_H hY hr
      refine ⟨R.ne_smul hY h1 hr, ?_⟩
      rw [hk _ h1]
      have : R.p Y b + 2 * (N * k) - R.p Y c = 2 * N * k + (R.p Y b - R.p Y c) := by ring
      rw [this]; exact dvd_add ⟨k, rfl⟩ h2
    · have n1 : r • b ≠ X := by rintro h7; rw [h7] at h6; unfold d at h6; omega
      have n2 := R.ne_smul hY h4.symm hr
      have e1 := R.ps Y X b hY hX h3 h4.symm h1 (by unfold d at h5; omega)
      have e2 := R.ps Y X (r • b) hY hX h3 n2 n1 (by unfold d at h6; omega)
      exact ⟨n1, by rw [e2, ← e1]; exact h2⟩

theorem cr_eq {X z : O} (hX : R.L X) {δ : G} (hδ : δ ∈ R.D) (ht : R.Tight X (δ • z)) (hz : δ • z ≠ X) :
    (2 * N : ℤ) ∣ R.cr X z - R.p X (δ • z) := by
  obtain ⟨h1, h2, _⟩ := (R.exists_tight X z).choose_spec
  unfold cr
  set ε := (R.exists_tight X z).choose
  have h3 := R.flips (o := X) (b := δ • z) (δ := ε * δ⁻¹) (R.D.mul_mem h1 (R.D.inv_mem hδ)) ht (by rw [mul_smul, inv_smul_smul]; exact h2)
  rw [mul_smul, inv_smul_smul] at h3
  exact (R.tight_dvd hX h3 hz).2

theorem cr_tight {X z : O} (hX : R.L X) (ht : R.Tight X z) (hz : z ≠ X) : (2 * N : ℤ) ∣ R.cr X z - R.p X z := by
  have := R.cr_eq (z := z) hX R.D.one_mem (by rwa [one_smul]) (by rwa [one_smul])
  rwa [one_smul] at this

theorem cr_D {X z : O} (hX : R.L X) (h : R.Nq X z) {δ : G} (hδ : δ ∈ R.D) : (2 * N : ℤ) ∣ R.cr X (δ • z) - R.cr X z := by
  obtain ⟨ε, h1, h2, _⟩ := R.exists_tight X (δ • z)
  have h3 := h (ε * δ) (R.D.mul_mem h1 hδ)
  have e1 := R.cr_eq hX h1 h2 (by rw [← mul_smul]; exact h3)
  have e2 := R.cr_eq (z := z) hX (R.D.mul_mem h1 hδ) (by rw [mul_smul]; exact h2) h3
  rw [mul_smul] at e2
  have := dvd_sub e1 e2; rwa [sub_sub_sub_cancel_right] at this

theorem cr_smul (g : G) {X : O} (hX : R.L X) : ∃ ε k : ℤ, (ε = 1 ∨ ε = -1) ∧ (∀ z, z ≠ X → R.p (g • X) (g • z) = ε * R.p X z + lap * k) ∧
    ∀ z, R.Nq X z → (2 * N : ℤ) ∣ R.cr (g • X) (g • z) - (ε * R.cr X z + lap * k) := by
  obtain ⟨ε, k, hε, h⟩ := R.eqv g X hX
  refine ⟨ε, k, hε, h, fun z hz => ?_⟩
  obtain ⟨δ, h1, h2, _⟩ := R.exists_tight X z
  have h3 := hz δ h1
  have e1 := R.cr_eq hX h1 h2 h3
  have e2 : g • δ • z = (g * δ * g⁻¹) • (g • z) := by simp [mul_smul]
  have e3 := R.cr_eq (X := g • X) (z := g • z) (R.L_smul g X hX) (R.D_normal.conj_mem δ h1 g)
    (by rw [← e2]; exact h2.smul R g) (by rw [← e2]; exact fun h => h3 (smul_left_cancel g h))
  rw [← e2, h _ h3] at e3
  have e4 := dvd_sub e3 (Dvd.dvd.mul_left e1 ε)
  have e5 : R.cr (g • X) (g • z) - (ε * R.p X (δ • z) + lap * k) - ε * (R.cr X z - R.p X (δ • z)) =
    R.cr (g • X) (g • z) - (ε * R.cr X z + lap * k) + 0 := by ring
  have e4' := dvd_add e3 (Dvd.dvd.mul_left (dvd_neg.mpr e1) ε)
  have e6 : R.cr (g • X) (g • z) - (ε * R.p X (δ • z) + lap * k) + ε * (-(R.cr X z - R.p X (δ • z))) =
    R.cr (g • X) (g • z) - (ε * R.cr X z + lap * k) := by ring
  rwa [e6] at e4'

/-- Distance on the circle of `X`. -/
noncomputable def cd (X u v : O) : ℕ := cn N (R.cr X u - R.cr X v)

theorem cd_comm (X u v : O) : R.cd X u v = R.cd X v u := by unfold cd; rw [← cn_neg, neg_sub]
theorem cd_tri (X u v w : O) : R.cd X u w ≤ R.cd X u v + R.cd X v w := by
  unfold cd; have := cn_add N (R.cr X u - R.cr X v) (R.cr X v - R.cr X w); rwa [sub_add_sub_cancel] at this

theorem cd_smul (g : G) {X u v : O} (hX : R.L X) (hu : R.Nq X u) (hv : R.Nq X v) : R.cd (g • X) (g • u) (g • v) = R.cd X u v := by
  obtain ⟨ε, k, hε, _, h⟩ := R.cr_smul g hX
  have h1 := dvd_sub (h u hu) (h v hv)
  have e : R.cr (g • X) (g • u) - (ε * R.cr X u + lap * k) - (R.cr (g • X) (g • v) - (ε * R.cr X v + lap * k)) =
    (R.cr (g • X) (g • u) - R.cr (g • X) (g • v)) - ε * (R.cr X u - R.cr X v) := by ring
  rw [e] at h1
  unfold cd; rw [cn_congr h1]
  rcases hε with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, cn_neg]

theorem cd_right {X u v : O} (hX : R.L X) (hv : R.Nq X v) {δ : G} (hδ : δ ∈ R.D) : R.cd X u (δ • v) = R.cd X u v := by
  unfold cd; apply cn_congr
  have := R.cr_D hX hv hδ
  have e : R.cr X u - R.cr X (δ • v) - (R.cr X u - R.cr X v) = -(R.cr X (δ • v) - R.cr X v) := by ring
  rw [e]; exact dvd_neg.mpr this
theorem cd_left {X u v : O} (hX : R.L X) (hu : R.Nq X u) {δ : G} (hδ : δ ∈ R.D) : R.cd X (δ • u) v = R.cd X u v := by
  rw [cd_comm, R.cd_right hX hu hδ, cd_comm]
theorem cd_line {X u v : O} (hX : R.L X) (hu : R.Nq X u) (hv : R.Nq X v) {δ : G} (hδ : δ ∈ R.D) : R.cd (δ • X) u v = R.cd X u v := by
  have h1 := R.cd_smul δ hX hu hv
  rwa [R.cd_right (R.L_smul δ X hX) (Nq.left R hv hδ) hδ, R.cd_left (R.L_smul δ X hX) (Nq.left R hu hδ) hδ] at h1

theorem cd_tight {X u v : O} (hX : R.L X) (hu : R.Tight X u) (hv : R.Tight X v) (hu' : u ≠ X) (hv' : v ≠ X) :
    R.cd X u v = cn N (R.p X u - R.p X v) := by
  unfold cd; apply cn_congr
  have := dvd_sub (R.cr_tight hX hu hu') (R.cr_tight hX hv hv')
  have e : R.cr X u - R.cr X v - (R.p X u - R.p X v) = R.cr X u - R.p X u - (R.cr X v - R.p X v) := by ring
  rwa [e]

/-- If no line between `X` and `z` is almost a full turn long, the reading of `z` is the reading on the circle. -/
theorem cr_near {X : O} (hX : R.L X) : ∀ z, z ≠ X → (∀ Z, R.L Z → Z ≠ X → Z ≠ z → R.d Z X z + τ < 2 * N) →
    R.Nq X z ∧ (2 * N : ℤ) ∣ R.cr X z - R.p X z := by
  have hN := R.energy_lt
  intro z
  induction hE : R.E X z using Nat.strong_induction_on generalizing z with
  | _ m ih =>
  intro hz h
  by_cases ht : R.Tight X z
  · exact ⟨R.nq_tight ht hz, R.cr_tight hX ht hz⟩
  unfold Tight at ht; push_neg at ht
  obtain ⟨Z, hZ, z1, z2, z3⟩ := ht
  obtain ⟨r, hr, r1⟩ := R.orb_exists (o := X) hZ z2.symm
  have r2 := R.orb_lt hZ z1.symm z2.symm hr (by omega)
  have r3 : τ < R.d Z X (r • z) := by
    have := h Z hZ z1 z2
    rcases R.orb_dich hZ hr with rfl | h1
    · rw [one_smul] at r1; omega
    · have := h1 X z z2.symm; omega
  have nz : r • z ≠ Z := R.ne_smul hZ z2.symm hr
  have nX : r • z ≠ X := by intro h1; rw [h1] at r3; unfold d at r3; omega
  have e1 := R.ps Z X z hZ hX z1 z2.symm hz (by unfold d at z3; omega)
  have e2 := R.ps Z X (r • z) hZ hX z1 nz nX (by unfold d at r3; omega)
  obtain ⟨i1, i2⟩ := ih _ (by rw [← hE]; exact r2) (r • z) rfl nX (fun W hW w1 w2 => by
    by_cases hWZ : W = Z
    · rw [hWZ]; omega
    by_cases c1 : τ < R.d W X Z
    · have hWz : W ≠ z := by
        rintro rfl
        have := R.glue_end hZ hW z2.symm z1.symm w1.symm (by rw [d_comm]; omega)
        unfold d at c1; omega
      have g1 := R.glue_a hZ hW (Ne.symm hWZ) z1.symm nz w1.symm w2.symm r3 c1
      have g2 := R.glue_a hZ hW (Ne.symm hWZ) z1.symm z2.symm w1.symm hWz.symm (by omega) c1
      have := h W hW w1 hWz
      unfold d at *; rw [g1, ← g2]; exact this
    by_cases c2 : τ < R.d W Z (r • z)
    · set W' := r⁻¹ • W with hW'
      have eW : W = r • W' := by rw [hW', smul_inv_smul]
      have hWL : R.L W' := R.L_smul _ _ hW
      have rZ := R.H_fix hZ hr
      have q1 : W' ≠ Z := fun h1 => hWZ (by rw [eW, h1, rZ])
      have q2 : W' ≠ z := fun h1 => w2 (by rw [eW, h1])
      have q3 : R.d W Z (r • z) = R.d W' Z z := by
        have := R.d_smul r hWL q1.symm q2.symm
        rw [rZ, ← eW] at this; exact this
      have q4 : W' ≠ X := by
        intro h1; rw [q3, h1] at c2; unfold d at c2; omega
      have g1 := R.glue_b hZ hW (Ne.symm hWZ) z1.symm nz w1.symm w2.symm r3 c2
      have g2 := R.glue_b hZ hWL (Ne.symm q1) z1.symm z2.symm q4.symm q2.symm (by omega) (by rw [← q3]; exact c2)
      have := h W' hWL q4 q2
      have e3 : R.d W X (r • z) = R.d W Z (r • z) := by unfold d; rw [g1]
      have e4 : R.d W' X z = R.d W' Z z := by unfold d; rw [g2]
      omega
    · have := R.glue_c hZ hW (Ne.symm hWZ) z1.symm nz w1.symm w2.symm r3 (by omega) (by omega)
      omega)
  have hrD := R.H_le_D hZ hr
  have i3 : R.Nq X z := fun δ hδ h1 => i1 (δ * r⁻¹) (R.D.mul_mem hδ (R.D.inv_mem hrD)) (by rw [mul_smul, inv_smul_smul]; exact h1)
  refine ⟨i3, ?_⟩
  have := dvd_sub i2 (R.cr_D hX i3 hrD)
  rw [e2, ← e1] at this
  have e : R.cr X (r • z) - R.p X z - (R.cr X (r • z) - R.cr X z) = R.cr X z - R.p X z := by ring
  rwa [e] at this

/-- Two objects seen from a circle, in the best position. -/
theorem lift3 {U X z : O} (hU : R.L U) (h1 : R.Nq U X) (h2 : R.Nq U z) : ∃ δ ∈ R.D, ∃ δ' ∈ R.D,
    R.Tight U (δ • X) ∧ R.Tight U (δ' • z) ∧ R.d U (δ • X) (δ' • z) = R.cd U X z := by
  obtain ⟨δ, a1, a2, _⟩ := R.exists_tight U X
  obtain ⟨ε, b1, b2, _⟩ := R.exists_tight U z
  have n1 := h1 δ a1
  have n2 := h2 ε b1
  obtain ⟨m, hm⟩ := cn_mem N (R.p U (δ • X) - R.p U (ε • z))
  have hr : R.ρ U ^ m ∈ R.H U := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  refine ⟨δ, a1, R.ρ U ^ m * ε, R.D.mul_mem (R.H_le_D hU hr) b1, a2, ?_, ?_⟩
  · have := b2.smul R (R.ρ U ^ m); rwa [R.H_fix hU hr, ← mul_smul] at this
  · have e1 : R.cd U X z = cn N (R.p U (δ • X) - R.p U (ε • z)) := by
      rw [← R.cd_tight hU a2 b2 n1 n2, R.cd_right hU h2 b1, R.cd_left hU h1 a1]
    rw [e1, hm]
    unfold d; rw [mul_smul, R.p_pow hU n2]; congr 1; ring

/-- The second rule for readings on circles. -/
theorem cd_w {U X z : O} (hU : R.L U) (hX : R.L X) (h1 : R.Nq U X) (h2 : R.Nq U z) (h3 : R.Nq X z)
    (h : θ < R.cd U X z) : R.cd X U z ≤ err := by
  have hN := R.two_strong_lt
  have := cfg.separation
  obtain ⟨δ, a1, δ', b1, a2, b2, e⟩ := R.lift3 hU h1 h2
  have hle : R.cd U X z ≤ N := cn_leN (by omega) _
  have n1 := h1 δ a1
  have n2 := h2 δ' b1
  have hX1 : R.L (δ • X) := R.L_smul δ X hX
  have n3 : δ' • z ≠ δ • X := fun h4 => h3 (δ⁻¹ * δ') (R.D.mul_mem (R.D.inv_mem a1) b1) (by rw [mul_smul, h4, inv_smul_smul])
  rw [← e] at h hle
  have w1 := R.pw U (δ • X) (δ' • z) hU hX1 n1.symm n2 n3 (by unfold d at h; exact h)
  have w2 := R.cr_near hX1 (δ' • z) n3 (fun Z hZ z1 z2 => by
    by_cases hZU : Z = U
    · rw [hZU]; omega
    have t1 := a2 Z hZ hZU z1
    have t2 := b2 Z hZ hZU z2
    have t3 := R.d_tri Z (δ • X) U (δ' • z)
    rw [R.d_comm Z (δ • X) U] at t3
    by_cases c : τ < R.d Z U (δ • X)
    · have e1 := R.ps Z U (δ • X) hZ hU hZU z1.symm n1 (by unfold d at c; omega)
      have e2 := R.pw U Z (δ' • z) hU hZ (Ne.symm hZU) n2 z2.symm (by rw [← e1]; unfold d at h; exact h)
      have : R.d Z U (δ' • z) ≤ err := e2
      omega
    · omega)
  have e1 : R.cd (δ • X) U (δ' • z) ≤ err := by
    unfold cd
    have t1 := R.cr_tight hX1 a2.symm n1.symm
    have t2 := dvd_sub t1 w2.2
    have e3 : R.cr (δ • X) U - R.p (δ • X) U - (R.cr (δ • X) (δ' • z) - R.p (δ • X) (δ' • z)) =
      R.cr (δ • X) U - R.cr (δ • X) (δ' • z) - (R.p (δ • X) U - R.p (δ • X) (δ' • z)) := by ring
    rw [e3] at t2
    rw [cn_congr t2]
    exact (cn_abs _ _).trans w1
  have h4 : R.Nq (δ • X) z := Nq.left R h3 a1
  rw [R.cd_right hX1 h4 b1, R.cd_line hX h1.symm h3 a1] at e1
  exact e1

end Rot
end EB
