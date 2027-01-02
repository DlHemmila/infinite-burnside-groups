import InfiniteBurnside.Even.LapRot

/-! Finite subgroups of the quotient: lifts, ranks, and the action on circles. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- Every finite subgroup has a point whose way to all its images contains no block. -/
def SmallAll (S : PathSys G) : Prop := ∀ F : Subgroup G, Finite F → ∃ y : G, ∀ g ∈ F, NB S y (g * y)

variable (R : Rules S n) (hn : 239 < n) (h4 : 4 ∣ n) (b : Brn G n) (hs : SmallAll S)

theorem mk_D {g g' : G} (h : (g : QQ R hn) = g') : g * g'⁻¹ ∈ (rot R hn).D := by
  obtain ⟨δ, h1, h2⟩ := (Orb.qeq (KD R hn)).mp h.symm
  have : g * g'⁻¹ = δ := by rw [← h2]; group
  rw [this]; exact h1
theorem mk_eq {δ g : G} (h : δ ∈ (rot R hn).D) : ((δ * g : G) : QQ R hn) = g := ((Orb.qeq (KD R hn)).mpr ⟨δ, h, rfl⟩).symm
theorem mk_one {δ : G} : (δ : QQ R hn) = 1 ↔ δ ∈ (rot R hn).D := QuotientGroup.eq_one_iff δ

/-- A finite subgroup maps injectively. -/
theorem fin_inj {F : Subgroup G} (hF : Finite F) {f f' : G} (h1 : f ∈ F) (h2 : f' ∈ F) (h : (f : QQ R hn) = f') : f = f' := by
  obtain ⟨m, hm, h3⟩ := fin_ord hF (F.mul_mem h1 (F.inv_mem h2))
  exact mul_inv_eq_one.mp ((rot R hn).D_tf (point_L R hn 1) (mk_D R hn h) hm h3)

include hs in
theorem small_close {F : Subgroup G} (hF : Finite F) : ∃ y : G, ∀ g ∈ F, ∀ X, (rot R hn).L X → (rot R hn).d X (.inl y) (g • .inl y) ≤ 77 := by
  obtain ⟨y, hy⟩ := hs F hF
  exact ⟨y, fun g hg X hX => (hy g hg).close R hn hX⟩

include h4 b hs in
/-- Two lifts of the same elements in finite groups are conjugate. -/
theorem lifts_conj {ι : Type} {F F' : Subgroup G} (hF : Finite F) (hF' : Finite F') (f f' : ι → G) (h1 : ∀ i, f i ∈ F) (h2 : ∀ i, f' i ∈ F')
    (h : ∀ i, (f i : QQ R hn) = f' i) : ∃ c : G, ∀ i, c * f i * c⁻¹ = f' i := by
  obtain ⟨y, hy⟩ := small_close R hn hs hF
  obtain ⟨y', hy'⟩ := small_close R hn hs hF'
  exact (rot R hn).conj_lifts (Rot.half_of (rot_lap R hn) b h4) f f' (point_L R hn y) (point_L R hn y')
    (fun g hg => by have : g * y' = y' := Sum.inl.inj hg; exact mul_eq_right.mp this) (fun i => mk_D R hn (h i)) (fun i => fin_ord hF (h1 i))
    (fun i j => fin_ord hF (F.mul_mem (h1 i) (F.inv_mem (h1 j)))) (fun i k X hX => hy _ (F.pow_mem (h1 i) k) X hX)
    (fun i k X hX => hy' _ (F'.pow_mem (h2 i) k) X hX)

/-! Ranks -/
open Classical in
noncomputable def rkQ (q : QQ R hn) : ℕ :=
  if h : ∃ g : G, (g : QQ R hn) = q ∧ ∃ m : ℕ, 0 < m ∧ g ^ m = 1 then b.rk h.choose else b.L + 1

include h4 hs in
theorem rkQ_eq {g : G} (hg : ∃ m : ℕ, 0 < m ∧ g ^ m = 1) : rkQ R hn b (g : QQ R hn) = b.rk g := by
  have ex : ∃ g' : G, (g' : QQ R hn) = g ∧ ∃ m : ℕ, 0 < m ∧ g' ^ m = 1 := ⟨g, rfl, hg⟩
  unfold rkQ; rw [dif_pos ex]
  obtain ⟨h1, h2⟩ := ex.choose_spec
  obtain ⟨c, hc⟩ := lifts_conj R hn h4 b hs (ι := Unit) (zpowers_fin h2) (zpowers_fin hg) (fun _ => ex.choose) (fun _ => g)
    (fun _ => Subgroup.mem_zpowers _) (fun _ => Subgroup.mem_zpowers _) (fun _ => h1)
  have h3 := b.rk_conj c ex.choose
  rw [hc ()] at h3; exact h3.symm

/-! Stabilizers of circles -/
/-- `F` is a lift of `A`. -/
def Sec (A : Subgroup (QQ R hn)) (F : Subgroup G) : Prop := Finite F ∧ (∀ f ∈ F, (f : QQ R hn) ∈ A) ∧ ∀ a ∈ A, ∃ f ∈ F, (f : QQ R hn) = a

theorem D_stab {X : OO S} {δ : G} (hδ : δ ∈ (rot R hn).D) (h : δ • X = X) : ∃ k : ℤ, δ = (rot R hn).ρ X ^ k := by
  rcases (rot R hn).stab hδ (by rw [h]; exact (rot R hn).tight_self X) with h1 | ⟨_, h1⟩
  · exact ⟨0, by rw [h1, zpow_zero]⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h1; exact ⟨k, hk.symm⟩

theorem ρ_tr {X : OO S} (hX : (rot R hn).L X) (k : ℤ) : Rot.Tr (rot R hn) X ((rot R hn).ρ X ^ k) (n * k) :=
  ⟨(rot R hn).H_fix hX (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _), fun z hz => by rw [(rot R hn).p_pow hX hz]; push_cast; ring⟩

theorem ρ_mk {X : OO S} (hX : (rot R hn).L X) (k : ℤ) : (rot R hn).ρ X ^ k ∈ (rot R hn).D :=
  (rot R hn).H_le_D hX (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)

include hs in
/-- A nontrivial rotation of a circle has no lift of finite order. -/
theorem no_lift {X : OO S} (hX : (rot R hn).L X) {g f : G} {c : ℤ} (hg : Rot.Tr (rot R hn) X g c) (hf : ∃ m : ℕ, 0 < m ∧ f ^ m = 1)
    (h : (f : QQ R hn) = g) : (n : ℤ) ∣ c := by
  obtain ⟨y, hy⟩ := small_close R hn hs (zpowers_fin hf)
  exact (rot R hn).no_rot hX (point_L R hn y) (mk_D R hn h) hg.1 hg.2 (fun k Z hZ => hy _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k) Z hZ)

theorem tr_fin {X : OO S} (hX : (rot R hn).L X) {g : G} (hg : Rot.Tr (rot R hn) X g 0) : ∃ m : ℕ, 0 < m ∧ g ^ m = 1 :=
  fin_ord ((rot_lap R hn).fin X hX) (Rot.Tr.kx.mp hg)
theorem rf_fin {X : OO S} (hX : (rot R hn).L X) {g : G} {c : ℤ} (hg : Rot.Rf (rot R hn) X g c) : ∃ m : ℕ, 0 < m ∧ g ^ m = 1 := by
  have h1 := hg.mul hg
  rw [sub_self] at h1
  obtain ⟨m, hm, h2⟩ := tr_fin R hn hX h1
  exact ⟨2 * m, by omega, by rw [pow_mul, pow_two, h2]⟩

/-- Without nontrivial rotations the group lifts. -/
theorem sec_of {X : OO S} (hX : (rot R hn).L X) {A : Subgroup (QQ R hn)} (hA : Finite A) (h1 : ∀ a ∈ A, ∃ g : G, g • X = X ∧ (g : QQ R hn) = a)
    (h2 : ∀ g : G, (g : QQ R hn) ∈ A → ∀ c, Rot.Tr (rot R hn) X g c → (n : ℤ) ∣ c) : ∃ F, Sec R hn A F := by
  have hl := rot_lap R hn
  -- the center of the reflections
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℤ, ∀ g : G, (g : QQ R hn) ∈ A → ∀ c, Rot.Rf (rot R hn) X g c → (n : ℤ) ∣ c - c₀ := by
    by_cases h : ∃ g : G, (g : QQ R hn) ∈ A ∧ ∃ c, Rot.Rf (rot R hn) X g c
    · obtain ⟨g₀, g1, c₀, g2⟩ := h
      refine ⟨c₀, fun g hg c hc => h2 (g * g₀⁻¹) ?_ _ (hc.mul g2.inv)⟩
      exact A.mul_mem hg (A.inv_mem g1)
    · push_neg at h; exact ⟨0, fun g hg c hc => absurd hc (h g hg c)⟩
  let F : Subgroup G :=
    { carrier := {g | (g : QQ R hn) ∈ A ∧ (Rot.Tr (rot R hn) X g 0 ∨ Rot.Rf (rot R hn) X g c₀)}
      mul_mem' := by
        rintro g h ⟨g1, g2⟩ ⟨k1, k2⟩
        refine ⟨A.mul_mem g1 k1, ?_⟩
        rcases g2 with g2 | g2 <;> rcases k2 with k2 | k2
        · left; have := g2.mul k2; rwa [add_zero] at this
        · right; have := g2.mulR k2; rwa [zero_add] at this
        · right; have := g2.mulT k2; rwa [sub_zero] at this
        · left; have := g2.mul k2; rwa [sub_self] at this
      one_mem' := ⟨A.one_mem, Or.inl (Rot.Tr.one X)⟩
      inv_mem' := by
        rintro g ⟨g1, g2⟩
        refine ⟨A.inv_mem g1, ?_⟩
        rcases g2 with g2 | g2
        · left; have := g2.inv; rwa [neg_zero] at this
        · right; exact g2.inv }
  have inj : ∀ f ∈ F, ∀ f' ∈ F, (f : QQ R hn) = f' → f = f' := by
    intro f hf f' hf' h
    have h3 := F.mul_mem hf (F.inv_mem hf')
    have h5 := mk_D R hn h
    have h6 : (f * f'⁻¹) • X = X := by rcases h3.2 with h7 | h7 <;> exact h7.1
    obtain ⟨k, hk⟩ := D_stab R hn h5 h6
    have h7 := ρ_tr R hn hX k
    rw [← hk] at h7
    rcases h3.2 with h8 | h8
    · have h9 := h7.uniq hl hX h8
      have : k = 0 := by
        rcases mul_eq_zero.mp h9 with h | h
        · omega
        · exact h
      rw [this, zpow_zero] at hk; exact mul_inv_eq_one.mp hk
    · exact absurd h8 (fun h => Rot.no_tr_rf hl hX h7 h)
  refine ⟨F, ?_, fun f hf => hf.1, fun a ha => ?_⟩
  · exact Finite.of_injective (fun f : F => (⟨(f.1 : QQ R hn), f.2.1⟩ : A)) (fun f f' h => Subtype.ext (inj _ f.2 _ f'.2 (congrArg Subtype.val h)))
  · obtain ⟨g, g1, rfl⟩ := h1 a ha
    rcases Rot.tr_or_rf hX g1 with ⟨c, hc⟩ | ⟨c, hc⟩
    · obtain ⟨k, rfl⟩ := h2 g ha c hc
      have e := mk_eq R hn (g := g) (ρ_mk R hn hX (-k))
      refine ⟨(rot R hn).ρ X ^ (-k) * g, ⟨by rw [e]; exact ha, Or.inl ?_⟩, e⟩
      have := (ρ_tr R hn hX (-k)).mul hc
      rwa [mul_neg, neg_add_cancel] at this
    · obtain ⟨k, hk⟩ := hc₀ g ha c hc
      have e := mk_eq R hn (g := g) (ρ_mk R hn hX (-k))
      refine ⟨(rot R hn).ρ X ^ (-k) * g, ⟨by rw [e]; exact ha, Or.inr ?_⟩, e⟩
      have := (ρ_tr R hn hX (-k)).mulR hc
      rwa [show (n : ℤ) * -k + c = c₀ by linarith] at this

/-- A finite subgroup lifts, or it rotates a circle. -/
theorem lift_or {A : Subgroup (QQ R hn)} (hA : Finite A) : (∃ F, Sec R hn A F) ∨
    ∃ X, (rot R hn).L X ∧ (∀ a ∈ A, ∃ g : G, g • X = X ∧ (g : QQ R hn) = a) ∧
      ∃ (g : G) (c : ℤ), (g : QQ R hn) ∈ A ∧ Rot.Tr (rot R hn) X g c ∧ ¬ (n : ℤ) ∣ c := by
  classical
  let U : Subgroup G := A.comap (QuotientGroup.mk' (KD R hn))
  have hU : ∀ u : G, u ∈ U ↔ (u : QQ R hn) ∈ A := fun u => Iff.rfl
  have hD : (rot R hn).D ≤ U := fun δ hδ => by rw [hU, (mk_one R hn).mpr hδ]; exact A.one_mem
  have hfin : (A : Set (QQ R hn)).Finite := Set.toFinite _
  rcases (rot R hn).sect hD (hfin.toFinset.image Quotient.out) (fun u hu => by
    obtain ⟨δ, h1, h2⟩ := (Orb.qeq (KD R hn)).mp (QuotientGroup.out_eq' (u : QQ R hn))
    exact ⟨(u : QQ R hn).out, Finset.mem_image.mpr ⟨_, hfin.mem_toFinset.mpr hu, rfl⟩, δ, h1, h2.symm⟩) (o := .inl 1)
    (fun g hg => by have : g * 1 = 1 := Sum.inl.inj hg; rwa [mul_one] at this) with ⟨F, f1, f2, f3⟩ | ⟨X, hX, h⟩
  · left
    refine ⟨F, ?_, fun f hf => f1 hf, fun a ha => ?_⟩
    · refine Finite.of_injective (fun f : F => (⟨(f.1 : QQ R hn), f1 f.2⟩ : A)) (fun f f' h => Subtype.ext ?_)
      have h1 := mk_D R hn (congrArg Subtype.val h)
      exact mul_inv_eq_one.mp (f2 _ h1 (F.mul_mem f.2 (F.inv_mem f'.2)))
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨δ, d1, d2⟩ := f3 g ha
      exact ⟨_, d2, mk_eq R hn d1⟩
  · have h1 : ∀ a ∈ A, ∃ g : G, g • X = X ∧ (g : QQ R hn) = a := fun a ha => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨δ, d1, d2⟩ := h g ha
      exact ⟨_, d2, mk_eq R hn d1⟩
    by_cases h2 : ∀ g : G, (g : QQ R hn) ∈ A → ∀ c, Rot.Tr (rot R hn) X g c → (n : ℤ) ∣ c
    · exact Or.inl (sec_of R hn hX hA h1 h2)
    · push_neg at h2
      obtain ⟨g, g1, c, g2, g3⟩ := h2
      exact Or.inr ⟨X, hX, h1, g, c, g1, g2, g3⟩

/-! The action on a circle -/
open Classical in
noncomputable def thG (X : OO S) (g : G) : DihedralGroup n :=
  if h : ∃ c, Rot.Tr (rot R hn) X g c then .r (h.choose : ℤ) else if h : ∃ c, Rot.Rf (rot R hn) X g c then .sr (-(h.choose : ℤ) : ℤ) else 1

theorem thG_tr {X : OO S} (hX : (rot R hn).L X) {g : G} {c : ℤ} (h : Rot.Tr (rot R hn) X g c) : thG R hn X g = .r (c : ℤ) := by
  have ex : ∃ c, Rot.Tr (rot R hn) X g c := ⟨c, h⟩
  unfold thG; rw [dif_pos ex, ex.choose_spec.uniq (rot_lap R hn) hX h]
theorem thG_rf {X : OO S} (hX : (rot R hn).L X) {g : G} {c : ℤ} (h : Rot.Rf (rot R hn) X g c) : thG R hn X g = .sr ((-c : ℤ)) := by
  have ex : ∃ c, Rot.Rf (rot R hn) X g c := ⟨c, h⟩
  have nx : ¬ ∃ c, Rot.Tr (rot R hn) X g c := fun ⟨d, hd⟩ => Rot.no_tr_rf (rot_lap R hn) hX hd h
  unfold thG; rw [dif_neg nx, dif_pos ex, ex.choose_spec.uniq (rot_lap R hn) hX h]

theorem thG_mul {X : OO S} (hX : (rot R hn).L X) {g h : G} (hg : g • X = X) (hh : h • X = X) :
    thG R hn X (g * h) = thG R hn X g * thG R hn X h := by
  rcases Rot.tr_or_rf hX hg with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases Rot.tr_or_rf hX hh with ⟨d, hd⟩ | ⟨d, hd⟩
  · rw [thG_tr R hn hX hc, thG_tr R hn hX hd, thG_tr R hn hX (hc.mul hd), DihedralGroup.r_mul_r]; push_cast; rfl
  · rw [thG_tr R hn hX hc, thG_rf R hn hX hd, thG_rf R hn hX (hc.mulR hd), DihedralGroup.r_mul_sr]; congr 1; push_cast; ring
  · rw [thG_rf R hn hX hc, thG_tr R hn hX hd, thG_rf R hn hX (hc.mulT hd), DihedralGroup.sr_mul_r]; congr 1; push_cast; ring
  · rw [thG_rf R hn hX hc, thG_rf R hn hX hd, thG_tr R hn hX (hc.mul hd), DihedralGroup.sr_mul_sr]; congr 1; push_cast; ring

/-- The stabilizer of a circle. -/
noncomputable def CX (X : OO S) : Subgroup (QQ R hn) := (MulAction.stabilizer G X).map (QuotientGroup.mk' (KD R hn))

open Classical in
noncomputable def thQ (X : OO S) (q : QQ R hn) : DihedralGroup n :=
  if h : ∃ g : G, g • X = X ∧ (g : QQ R hn) = q then thG R hn X h.choose else 1

theorem thQ_eq {X : OO S} (hX : (rot R hn).L X) {g : G} (hg : g • X = X) : thQ R hn X (g : QQ R hn) = thG R hn X g := by
  have ex : ∃ g' : G, g' • X = X ∧ (g' : QQ R hn) = g := ⟨g, hg, rfl⟩
  unfold thQ; rw [dif_pos ex]
  obtain ⟨h1, h2⟩ := ex.choose_spec
  set g' := ex.choose
  have h3 := mk_D R hn h2
  have h5 : (g' * g⁻¹) • X = X := by rw [mul_smul, Rot.inv_fix hg, h1]
  obtain ⟨k, hk⟩ := D_stab R hn h3 h5
  have e : g' = (rot R hn).ρ X ^ k * g := by rw [← hk]; group
  rw [e, thG_mul R hn hX (ρ_tr R hn hX k).1 hg, thG_tr R hn hX (ρ_tr R hn hX k)]
  push_cast; rw [ZMod.natCast_self, zero_mul]; exact one_mul _

theorem thQ_hom {X : OO S} (hX : (rot R hn).L X) : HomOn (CX R hn X) (thQ R hn X) := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  have hg : g • X = X := hg
  have hh : h • X = X := hh
  have hgh : (g * h) • X = X := by rw [mul_smul, hh, hg]
  have := thQ_eq R hn hX hgh
  exact this.trans (by rw [thG_mul R hn hX hg hh, ← thQ_eq R hn hX hg, ← thQ_eq R hn hX hh]; rfl)

theorem CX_fin {X : OO S} (hX : (rot R hn).L X) : Finite (CX R hn X) := by
  obtain ⟨Y, rfl⟩ := hX
  refine Set.Finite.to_subtype ((fin_EX R hn Y).subset ?_)
  rintro _ ⟨g, hg, rfl⟩; exact ⟨g, Sum.inr.inj hg, rfl⟩

end EB
