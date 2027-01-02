import InfiniteBurnside.Even.Conj
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-! A finite group of the quotient lifts, or it preserves a circle. -/
namespace EB
namespace Rot
open Relation Pointwise
variable {G O : Type} [Group G] [MulAction G O] {N : ℕ} (R : Rot G O N)

theorem Lg_smul (g : G) (a b : O) : R.Lg (g • a) (g • b) = (fun z => g • z) '' R.Lg a b := by
  have one : ∀ (g : G) (a b : O) {z}, z ∈ R.Lg a b → g • z ∈ R.Lg (g • a) (g • b) := by
    rintro g a b z ⟨h1, h2, h3, h4⟩
    exact ⟨R.L_smul g z h1, fun h => h2 (smul_left_cancel g h), fun h => h3 (smul_left_cancel g h), by rw [R.d_smul g h1 h2.symm h3.symm]; exact h4⟩
  ext z; constructor
  · intro h
    have := one g⁻¹ _ _ h
    rw [inv_smul_smul, inv_smul_smul] at this
    exact ⟨_, this, smul_inv_smul g z⟩
  · rintro ⟨y, hy, rfl⟩; exact one g a b hy

noncomputable def Lc (a b : O) : ℕ := (R.Lg a b).ncard
theorem Lc_smul (g : G) (a b : O) : R.Lc (g • a) (g • b) = R.Lc a b := by
  unfold Lc; rw [Lg_smul]; exact Set.ncard_image_of_injective _ (MulAction.injective g)
theorem Lg_comm (a b : O) : R.Lg a b = R.Lg b a := by
  ext Z
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, by rw [R.d_comm]; exact h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, by rw [R.d_comm]; exact h4⟩⟩

theorem Lg_half {a b X : O} (hX : R.L X) (haX : a ≠ X) (hbX : b ≠ X) (h : 154 < R.d X a b) : R.Lg a X ⊆ R.Lg a b := by
  rintro Z ⟨h1, h2, h3, h4⟩
  have hb : Z ≠ b := by
    rintro rfl
    have := R.glue_end hX h1 hbX haX h2.symm (by rwa [d_comm])
    unfold d at h4; omega
  have := R.glue_a hX h1 h3.symm haX hbX h2.symm hb.symm h (by omega)
  exact ⟨h1, h2, hb, by unfold d at *; rw [this]; exact h4⟩

/-- The number of long lines is additive at a tie. -/
theorem Lc_tie {a b X : O} (h : R.Tie a b X) : R.Lc a b = R.Lc a X + R.Lc X b + 1 := by
  have hN := R.hN
  obtain ⟨hX, h1, h2, h3⟩ := h
  have s1 := R.Lg_half hX h1.symm h2.symm (by omega)
  have s2 : R.Lg X b ⊆ R.Lg a b := by
    rw [R.Lg_comm X b, R.Lg_comm a b]; exact R.Lg_half hX h2.symm h1.symm (by rw [d_comm]; omega)
  have e : R.Lg a b = insert X (R.Lg a X ∪ R.Lg X b) := by
    apply Set.Subset.antisymm
    · rintro Z ⟨z1, z2, z3, z4⟩
      by_cases hZ : Z = X
      · exact Or.inl hZ
      right
      by_contra hc
      have c1 : R.d Z a X ≤ 154 := by by_contra h; exact hc (Or.inl ⟨z1, z2, hZ, by omega⟩)
      have c2 : R.d Z X b ≤ 154 := by by_contra h; exact hc (Or.inr ⟨z1, hZ, z3, by omega⟩)
      have t := R.d_tri Z a X b
      by_cases c3 : 62 < R.d Z a X
      · have w := R.pw Z X a z1 hX hZ z2.symm h1.symm (by unfold d at c3; omega)
        have := R.ps X Z b hX z1 (Ne.symm hZ) h2.symm z3.symm (by unfold d at h3; omega)
        unfold d at *; omega
      · have w := R.pw Z X b z1 hX hZ z3.symm h2.symm (by unfold d at *; omega)
        have := R.ps X Z a hX z1 (Ne.symm hZ) h1.symm z2.symm (by unfold d at h3; omega)
        unfold d at *; omega
    · rintro Z (rfl | h | h)
      · exact ⟨hX, h1, h2, by omega⟩
      · exact s1 h
      · exact s2 h
  have dj : Disjoint (R.Lg a X) (R.Lg X b) := by
    rw [Set.disjoint_left]
    rintro Z ⟨z1, z2, z3, z4⟩ ⟨_, _, y3, y4⟩
    have := R.glue_a hX z1 z3.symm h1.symm h2.symm z2.symm y3.symm (by omega) z4
    unfold d at y4; omega
  have nX : X ∉ R.Lg a X ∪ R.Lg X b := by
    rintro (h | h)
    · exact h.2.2.1 rfl
    · exact h.2.1 rfl
  unfold Lc
  rw [e, Set.ncard_insert_of_notMem nX ((R.Lg_fin _ _).union (R.Lg_fin _ _)), Set.ncard_union_eq dj (R.Lg_fin _ _) (R.Lg_fin _ _)]

theorem Lc_const {o b : O} {δ : G} (hδ : δ ∈ R.D) (h1 : R.Tight o b) (h2 : R.Tight o (δ • b)) : R.Lc o (δ • b) = R.Lc o b := by
  have fl := R.flips hδ h1 h2
  clear h2 h1 hδ
  generalize δ • b = c at fl ⊢
  induction fl with
  | refl => rfl
  | @tail c c' _ h ih =>
    obtain ⟨_, X, r, hX, hr, rfl, h3⟩ := h
    rw [← ih]
    have rX := R.H_fix hX hr
    rcases h3 with rfl | ⟨h3, h4, h5, h6⟩
    · have := R.Lc_smul r X c; rwa [rX] at this
    · have e := R.Lc_smul r X c
      rw [rX] at e
      rw [R.Lc_tie ⟨hX, h3, (R.ne_smul hX h4.symm hr).symm, h6⟩, R.Lc_tie ⟨hX, h3, h4, h5⟩, e]

variable (U : Subgroup G) (hD : R.D ≤ U) (x : O)

/-- The circle of `X` separates the orbit of `x`: no center has the whole orbit nearby. -/
def CP (X : O) : Prop := ∀ β : ℤ, ∃ u ∈ U, u • x ≠ X ∧ R.Tight X (u • x) ∧ ∀ k : ℤ, 154 < (R.p X (u • x) - β - 2 * (N * k)).natAbs

include hD in
theorem cp_far {X : O} (hX : R.L X) (h : R.CP U x X) (u : G) :
    ∃ w ∈ U, R.Tight X (w • x) ∧ w • x ≠ X ∧ 154 < R.d X (u • X) (w • x) ∧ R.d X (u • X) (w • x) ≤ N := by
  obtain ⟨w, h1, h2, h3, h4⟩ := h (R.p X (u • X))
  obtain ⟨r, r1, r2⟩ := R.orb_exists (o := u • X) hX h2
  obtain ⟨k, _, hk⟩ := R.p_H hX r1
  refine ⟨r * w, U.mul_mem (hD (R.H_le_D hX r1)) h1, ?_, ?_, ?_, ?_⟩
  · rw [mul_smul]; have := h3.smul R r; rwa [R.H_fix hX r1] at this
  · rw [mul_smul]; exact R.ne_smul hX h2 r1
  · have := h4 (-k)
    rw [mul_smul]; unfold d; rw [hk _ h2]; rw [mul_neg] at this; omega
  · rw [mul_smul]; exact r2

include hD in
theorem cp_count {X : O} (hX : R.L X) (h : R.CP U x X) {m : ℕ} (hm : ∀ u ∈ U, R.Tight x (u • x) → R.Lc x (u • x) ≤ m)
    {u : G} (hu : u ∈ U) (hne : u • X ≠ X) (ht : R.Tight X (u • X)) : R.Lc X (u • X) + 1 ≤ m := by
  have hN := R.hN
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := R.cp_far U hD x hX h u
  have hne' : u⁻¹ • X ≠ X := fun h => hne (by rw [inv_smul_eq_iff] at h; exact h.symm)
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := R.cp_far U hD x hX h u⁻¹
  have hY := R.L_smul u X hX
  have v2' := v2.smul R u
  have v3' : u • v • x ≠ u • X := fun h => v3 (smul_left_cancel u h)
  have e1 := R.d_smul u hX (a := u⁻¹ • X) (b := v • x) hne' v3
  rw [smul_inv_smul] at e1
  rw [← e1] at v4 v5
  have hwY : w • x ≠ u • X := by intro h; rw [h] at w4; unfold d at w4; omega
  have t1 := (R.glue_tight hX w3 hne (by rw [d_comm]; exact w4) (by rw [d_comm]; exact w5)).mpr ⟨w2.symm, ht⟩
  have e2 := R.ps X (u • X) (w • x) hX hY hne.symm w3 hwY (by unfold d at w4; exact w4)
  have e3 : R.d (u • X) (w • x) (u • v • x) = R.d (u • X) X (u • v • x) := by unfold d; rw [e2]
  have t2 := (R.glue_tight hY hwY v3' (by rw [e3]; exact v4) (by rw [e3]; exact v5)).mpr ⟨t1, v2'⟩
  obtain ⟨s1, s2, s3⟩ := R.Lg_sub hX hY (by rw [d_comm]; exact w4) v4 w3 v3' hne.symm
  have lt := Set.ncard_lt_ncard (⟨s1, fun hc => s3 (hc s2)⟩ : R.Lg X (u • X) ⊂ R.Lg (w • x) (u • v • x)) (R.Lg_fin _ _)
  have t3 := t2.smul R w⁻¹
  have e4 := R.Lc_smul w⁻¹ (w • x) (u • v • x)
  have e5 : w⁻¹ • u • v • x = (w⁻¹ * u * v) • x := by simp only [mul_smul]
  rw [inv_smul_smul, e5] at t3 e4
  have := hm _ (U.mul_mem (U.mul_mem (U.inv_mem w1) hu) v1) t3
  rw [e4] at this
  exact lt.trans_le this

/-! Systems of representatives in which all pairs are close -/
structure Sys (T : Set O) : Prop where
  orb : ∀ z ∈ T, ∃ u ∈ U, z = u • x
  near : ∀ z ∈ T, ∀ z' ∈ T, ∀ X, R.L X → X ≠ z → X ≠ z' → R.d X z z' ≤ 311
  full : ∀ u ∈ U, ∃ δ ∈ R.D, δ • u • x ∈ T

variable {U x}

theorem Sys.smul {T : Set O} (h : R.Sys U x T) {g : G} (hg : g ∈ U) : R.Sys U x (g • T) where
  orb := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.orb z hz
    exact ⟨g * u, U.mul_mem hg hu, (mul_smul _ _ _).symm⟩
  near := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ X hX h1 h2
    show R.d X (g • z) (g • z') ≤ 311
    rw [R.d_inv g hX (Ne.symm h1) (Ne.symm h2)]
    exact h.near z hz z' hz' _ (R.L_smul _ _ hX) (fun h => h1 (by rw [← h]; exact (smul_inv_smul g X).symm)) (fun h => h2 (by rw [← h]; exact (smul_inv_smul g X).symm))
  full := by
    intro u hu
    obtain ⟨δ, h1, h2⟩ := h.full (g⁻¹ * u) (U.mul_mem (U.inv_mem hg) hu)
    refine ⟨g * δ * g⁻¹, R.D_normal.conj_mem δ h1 g, ⟨_, h2, ?_⟩⟩
    show g • δ • (g⁻¹ * u) • x = _
    simp only [mul_smul]

theorem Sys.tight {T : Set O} (h : R.Sys U x T) {z z' : O} (hz : z ∈ T) (hz' : z' ∈ T) : R.Tight z z' := fun X hX h1 h2 => by
  have := h.near z hz z' hz' X hX h1 h2; have := R.hN; omega

theorem Sys.turn {T T' : Set O} (h : R.Sys U x T) (h' : R.Sys U x T') {c z : O} (hc : c ∈ T) (hc' : c ∈ T') (hz : z ∈ T) :
    ∃ δ ∈ R.D, δ • z ∈ T' ∧ (δ • z = z ∨ (R.L c ∧ ∃ k : ℤ, δ • z = R.ρ c ^ k • z)) := by
  obtain ⟨u, hu, rfl⟩ := h.orb z hz
  obtain ⟨δ, h1, h2⟩ := h'.full u hu
  refine ⟨δ, h1, h2, R.only_turns h1 rfl (fun Z hZ z1 z2 => ?_) (h'.tight R hc' h2)⟩
  have := h.near c hc _ hz Z hZ z1 z2; have := R.hN; omega

theorem Sys.sub {T T' : Set O} (h : R.Sys U x T) (h' : R.Sys U x T') {c : O} (hc : c ∈ T) (hc' : c ∈ T')
    (hw : R.L c → ∃ w ∈ T, w ∈ T' ∧ w ≠ c) : T ⊆ T' := by
  have hN := R.hN
  intro z hz
  obtain ⟨δ, _, h2, h3 | ⟨h3, k, h4⟩⟩ := h.turn R h' hc hc' hz
  · rwa [h3] at h2
  by_cases hzc : z = c
  · rw [hzc]; exact hc'
  obtain ⟨w, w1, w2, w3⟩ := hw h3
  have hr : R.ρ c ^ k ∈ R.H c := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  rw [h4] at h2
  have e1 := h.near w w1 z hz c h3 w3.symm (Ne.symm hzc)
  have e2 := h'.near w w2 _ h2 c h3 w3.symm (R.ne_smul h3 hzc hr).symm
  have : k = 0 := by
    unfold d at e1 e2
    rw [R.p_pow h3 hzc] at e2
    have e : (2 * N * k : ℤ) = 2 * (N * k) := by ring
    rw [e] at e2
    rcases mulN N k with h5 | h5
    · exact h5.1
    · omega
  rwa [this, zpow_zero, one_smul] at h2

include hD in
/-- A system of representatives gives a lift. -/
theorem Sys.lift {T : Set O} (h : R.Sys U x T) (hx : x ∈ T)
    (hw : R.L x → ∃ w ∈ T, w ≠ x) : ∃ F : Subgroup G, F ≤ U ∧ (∀ δ ∈ R.D, δ ∈ F → δ = 1) ∧ ∀ u ∈ U, ∃ δ ∈ R.D, δ * u ∈ F := by
  have hN := R.hN
  refine ⟨U ⊓ MulAction.stabilizer G T, inf_le_left, ?_, ?_⟩
  · intro δ hδ h1
    have h2 : δ • T = T := h1.2
    have h3 : δ • x ∈ T := by rw [← h2]; exact ⟨x, hx, rfl⟩
    rcases R.stab hδ (h.tight R hx h3) with h4 | ⟨h4, h5⟩
    · exact h4
    obtain ⟨w, w1, w2⟩ := hw h4
    have h6 : δ • w ∈ T := by rw [← h2]; exact ⟨w, w1, rfl⟩
    have e1 := h.near w w1 _ h6 x h4 w2.symm (R.ne_smul h4 w2 h5).symm
    obtain ⟨k, rfl, hk⟩ := R.p_H h4 h5
    unfold d at e1; rw [hk _ w2] at e1
    rcases mulN N k with h7 | h7
    · rw [h7.1, zpow_zero]
    · omega
  · intro u hu
    obtain ⟨δ, d1, d2⟩ := h.full u hu
    have eq : ∀ {g : G}, g ∈ U → (∃ c ∈ T, c ∈ g • T ∧ (R.L c → ∃ w ∈ T, w ∈ g • T ∧ w ≠ c)) → g • T = T := by
      rintro g hg ⟨c, c1, c2, c3⟩
      refine Set.Subset.antisymm ((h.smul R hg).sub R h c2 c1 (fun hc => ?_)) (h.sub R (h.smul R hg) c1 c2 c3)
      obtain ⟨w, w1, w2, w3⟩ := c3 hc; exact ⟨w, w2, w1, w3⟩
    have hgU := U.mul_mem (hD d1) hu
    have c2 : δ • u • x ∈ (δ * u) • T := ⟨x, hx, mul_smul _ _ _⟩
    by_cases hL : R.L x
    · set c := δ • u • x with hc
      have hcL : R.L c := R.L_smul _ _ (R.L_smul _ _ hL)
      obtain ⟨w, w1, w2⟩ : ∃ w ∈ T, w ≠ c := by
        by_cases hxc : x = c
        · obtain ⟨w, w1, w2⟩ := hw hL; exact ⟨w, w1, by rw [← hxc]; exact w2⟩
        · exact ⟨x, hx, hxc⟩
      obtain ⟨ε, _, e2, e3⟩ := h.turn R (h.smul R hgU) d2 c2 w1
      obtain ⟨k, hk⟩ : ∃ k : ℤ, ε • w = R.ρ c ^ k • w := by
        rcases e3 with e3 | ⟨_, k, e3⟩
        · exact ⟨0, by rw [e3, zpow_zero, one_smul]⟩
        · exact ⟨k, e3⟩
      have hr : R.ρ c ^ (-k) ∈ R.H c := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
      have hrD := R.H_le_D hcL hr
      refine ⟨R.ρ c ^ (-k) * δ, R.D.mul_mem hrD d1, U.mul_mem (U.mul_mem (hD hrD) (hD d1)) hu, ?_⟩
      show (R.ρ c ^ (-k) * δ * u) • T = T
      have e4 : (R.ρ c ^ (-k) * δ * u) • T = R.ρ c ^ (-k) • (δ * u) • T := by rw [← mul_smul, mul_assoc]
      refine eq (U.mul_mem (U.mul_mem (hD hrD) (hD d1)) hu) ⟨c, d2, ?_, fun _ => ⟨w, w1, ?_, w2⟩⟩
      · rw [e4]; exact ⟨c, c2, R.H_fix hcL hr⟩
      · rw [e4]; refine ⟨_, e2, ?_⟩
        show R.ρ c ^ (-k) • ε • w = w
        rw [hk, ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
    · exact ⟨δ, d1, hgU, eq hgU ⟨_, d2, c2, fun h => absurd ((R.L_smul_iff _ _).mp ((R.L_smul_iff _ _).mp h)) hL⟩⟩

variable (x) in
include hD in
/-- Without separating circles there is a system of representatives. -/
theorem sys_exists (h : ∀ X, R.L X → ¬ R.CP U x X) : ∃ T : Set O, x ∈ T ∧ R.Sys U x T := by
  have hN := R.hN
  unfold CP at h; push_neg at h
  have h' : ∀ X, ∃ β : ℤ, R.L X → ∀ u ∈ U, u • x ≠ X → R.Tight X (u • x) → ∃ k : ℤ, (R.p X (u • x) - β - 2 * (N * k)).natAbs ≤ 154 := fun X => by
    by_cases hX : R.L X
    · obtain ⟨β, hβ⟩ := h X hX; exact ⟨β, fun _ => hβ⟩
    · exact ⟨0, fun h => absurd h hX⟩
  choose β hβ using h'
  set T : Set O := {z | ∃ u ∈ U, z = u • x ∧ R.Tight x z ∧ (R.L x → z ≠ x → (R.p x z - β x).natAbs ≤ 154)} with hT
  have hx : x ∈ T := ⟨1, U.one_mem, (one_smul _ _).symm, R.tight_self x, fun _ h => absurd rfl h⟩
  -- one of the two is far
  have key : ∀ z ∈ T, ∀ z' ∈ T, ∀ X, R.L X → X ≠ x → X ≠ z → X ≠ z' → 154 < R.d X x z → R.d X z z' ≤ 311 := by
    rintro z ⟨u, hu, hz, tz, wz⟩ z' ⟨u', hu', hz', tz', wz'⟩ X hX nx nz nz' hd
    have t := (R.glue_tight hX nx.symm nz.symm hd (tz X hX nx nz)).mp tz
    obtain ⟨k0, h0⟩ := hβ X hX 1 U.one_mem (by rw [one_smul]; exact nx.symm) (by rw [one_smul]; exact t.1.symm)
    rw [one_smul] at h0
    obtain ⟨k1, h1⟩ := hβ X hX u hu (by rw [← hz]; exact nz.symm) (by rw [← hz]; exact t.2)
    rw [← hz] at h1
    have b1 := tz X hX nx nz
    have b2 := tz' X hX nx nz'
    have zx : z ≠ x := by rintro h; rw [h] at hd; unfold d at hd; omega
    have q0 : (N : ℤ) * k1 = N * k0 := by
      have e : (N : ℤ) * (k1 - k0) = N * k1 - N * k0 := by ring
      unfold d at b1
      rcases mulN N (k1 - k0) with h5 | h5 <;> omega
    have q1 : (R.p X z - R.p X x).natAbs ≤ 311 := by omega
    by_cases c : ∀ W, R.L W → W ≠ X → W ≠ z' → R.d W X z' + 154 < 2 * N
    · obtain ⟨n1, n2⟩ := R.cr_near hX z' nz'.symm c
      obtain ⟨δ, d1, d2, _⟩ := R.exists_tight X z'
      have n3 := n1 δ d1
      have e1 := dvd_sub (R.cr_eq hX d1 d2 n3) n2
      rw [sub_sub_sub_cancel_left] at e1
      obtain ⟨k3, h3⟩ := dvd2 e1
      rw [hz', ← mul_smul] at d2 n3 h3
      obtain ⟨k2, h2⟩ := hβ X hX _ (U.mul_mem (hD d1) hu') n3 d2
      have e : (N : ℤ) * (k2 + k3 - k0) = N * k2 + N * k3 - N * k0 := by ring
      unfold d at b2 ⊢
      rw [hz'] at b2 ⊢
      rcases mulN N (k2 + k3 - k0) with h5 | h5 <;> omega
    · push_neg at c
      obtain ⟨W, hW, w1, w2, w3⟩ := c
      by_cases hWx : W = x
      · subst hWx
        exfalso
        have e1 := R.ps X W z hX hW nx nz.symm zx (by unfold d at hd; exact hd)
        have e2 := wz hW zx
        have e3 := wz' hW w2.symm
        unfold d at w3; omega
      · have b3 := tz' W hW hWx w2
        have b4 := R.d_tri W X x z'
        have e1 := R.ps W X x hW hX w1 (Ne.symm hWx) nx.symm (by unfold d at *; omega)
        have e2 := R.ps W X z' hW hX w1 w2.symm nz'.symm (by unfold d at *; omega)
        unfold d; rw [e2, ← e1]; exact q1
  refine ⟨T, hx, ⟨fun z ⟨u, hu, hz, _⟩ => ⟨u, hu, hz⟩, ?_, ?_⟩⟩
  · intro z hz z' hz' X hX n1 n2
    by_cases hXx : X = x
    · subst hXx
      have e1 := hz.choose_spec.2.2.2 hX n1.symm
      have e2 := hz'.choose_spec.2.2.2 hX n2.symm
      unfold d; omega
    by_cases c1 : 154 < R.d X x z
    · exact key z hz z' hz' X hX hXx n1 n2 c1
    by_cases c2 : 154 < R.d X x z'
    · rw [d_comm]; exact key z' hz' z hz X hX hXx n2 n1 c2
    have := R.d_tri X z x z'
    rw [R.d_comm X z x] at this; omega
  · intro u hu
    obtain ⟨δ, d1, d2, _⟩ := R.exists_tight x (u • x)
    by_cases hL : R.L x ∧ δ • u • x ≠ x
    · obtain ⟨k, hk⟩ := hβ x hL.1 (δ * u) (U.mul_mem (hD d1) hu) (by rw [mul_smul]; exact hL.2) (by rw [mul_smul]; exact d2)
      have hr : R.ρ x ^ (-k) ∈ R.H x := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
      have hrD := R.H_le_D hL.1 hr
      refine ⟨R.ρ x ^ (-k) * δ, R.D.mul_mem hrD d1, _, U.mul_mem (U.mul_mem (hD hrD) (hD d1)) hu, by simp only [mul_smul], ?_, fun _ _ => ?_⟩
      · rw [mul_smul]; have := d2.smul R (R.ρ x ^ (-k)); rwa [R.H_fix hL.1 hr] at this
      · rw [mul_smul, R.p_pow hL.1 hL.2]
        rw [mul_smul] at hk
        have e : (2 * N * -k : ℤ) = -(2 * (N * k)) := by ring
        rw [e]; omega
    · exact ⟨δ, d1, _, U.mul_mem (hD d1) hu, (mul_smul _ _ _).symm, d2, fun h1 h2 => absurd ⟨h1, h2⟩ hL⟩

include hD in
/-- A finite group of the quotient lifts, or it preserves a circle. -/
theorem sect (s : Finset G) (hs : ∀ u ∈ U, ∃ g ∈ s, ∃ δ ∈ R.D, u = δ * g) {o : O} (free : ∀ g : G, g • o = o → g = 1) :
    (∃ F : Subgroup G, F ≤ U ∧ (∀ δ ∈ R.D, δ ∈ F → δ = 1) ∧ ∀ u ∈ U, ∃ δ ∈ R.D, δ * u ∈ F) ∨
    (∃ X, R.L X ∧ ∀ u ∈ U, ∃ δ ∈ R.D, (δ * u) • X = X) := by
  have hN := R.hN
  suffices H : ∀ (m : ℕ) (x : O), (¬ R.L x → ∀ g : G, g • x = x → g = 1) → (∀ u ∈ U, R.Tight x (u • x) → R.Lc x (u • x) ≤ m) →
      (∃ F : Subgroup G, F ≤ U ∧ (∀ δ ∈ R.D, δ ∈ F → δ = 1) ∧ ∀ u ∈ U, ∃ δ ∈ R.D, δ * u ∈ F) ∨
      (∃ X, R.L X ∧ ∀ u ∈ U, ∃ δ ∈ R.D, (δ * u) • X = X) by
    choose e e1 e2 _ using fun g : G => R.exists_tight o (g • o)
    refine H (s.sup (fun g => R.Lc o (e g • g • o))) o (fun _ => free) (fun u hu ht => ?_)
    obtain ⟨g, h1, δ, h2, rfl⟩ := hs u hu
    have h3 : (δ * g) • o = (δ * (e g)⁻¹) • (e g • g • o) := by simp only [mul_smul, inv_smul_smul]
    rw [h3] at ht ⊢
    rw [R.Lc_const (R.D.mul_mem h2 (R.D.inv_mem (e1 g))) (e2 g) ht]
    exact Finset.le_sup (f := fun g => R.Lc o (e g • g • o)) h1
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hp hm
  -- a circle that is preserved
  have fixed : ∀ X, R.L X → (∀ u ∈ U, R.Tight X (u • X) → u • X = X) → ∃ X, R.L X ∧ ∀ u ∈ U, ∃ δ ∈ R.D, (δ * u) • X = X := fun X hX h =>
    ⟨X, hX, fun u hu => by
      obtain ⟨δ, d1, d2, _⟩ := R.exists_tight X (u • X)
      exact ⟨δ, d1, h _ (U.mul_mem (hD d1) hu) (by rw [mul_smul]; exact d2)⟩⟩
  by_cases hc : ∃ X, R.L X ∧ R.CP U x X
  · obtain ⟨X, hX, hc⟩ := hc
    by_cases h2 : ∀ u ∈ U, R.Tight X (u • X) → u • X = X
    · exact Or.inr (fixed X hX h2)
    push_neg at h2
    obtain ⟨u, hu, ht, hne⟩ := h2
    have h3 := R.cp_count U hD x hX hc hm hu hne ht
    refine ih (m - 1) (by omega) X (fun h => absurd hX h) (fun v hv hv' => ?_)
    by_cases hv2 : v • X = X
    · rw [hv2]; unfold Lc; rw [Lg_self, Set.ncard_empty]; omega
    · have := R.cp_count U hD x hX hc hm hv hv2 hv'; omega
  · push_neg at hc
    by_cases h2 : R.L x ∧ ∀ u ∈ U, R.Tight x (u • x) → u • x = x
    · exact Or.inr (fixed x h2.1 h2.2)
    left
    obtain ⟨T, t1, t2⟩ := R.sys_exists hD x hc
    refine t2.lift R hD t1 (fun hL => ?_)
    push_neg at h2
    obtain ⟨u, hu, ht, hne⟩ := h2 hL
    obtain ⟨δ, d1, d2⟩ := t2.full u hu
    exact ⟨_, d2, R.nq_tight ht hne δ d1⟩

end Rot
end EB
