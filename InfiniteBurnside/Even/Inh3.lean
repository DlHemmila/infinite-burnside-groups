import InfiniteBurnside.Even.Inh2

/-! The structure of finite subgroups passes to the quotient: conjugation. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable (R : Rules S n) (hn : 311 < n) (h4 : 4 ∣ n) (b : Brn G n) (hs : SmallAll S)

/-- The part of a complete group over `F`. -/
noncomputable def Ov (C₀ : Subgroup G) (F : Subgroup (QQ R hn)) : Subgroup G := C₀ ⊓ F.comap (QuotientGroup.mk' (KD R hn))

theorem ov_fin {C₀ : Subgroup G} (h : Finite C₀) (F : Subgroup (QQ R hn)) : Finite (Ov R hn C₀ F) :=
  Set.Finite.to_subtype ((Set.toFinite (C₀ : Set G)).subset (fun _ hx => hx.1))

theorem ov_ex {C₀ : Subgroup G} {F : Subgroup (QQ R hn)} (h : F ≤ C₀.map (QuotientGroup.mk' (KD R hn))) {f : QQ R hn} (hf : f ∈ F) :
    ∃ g ∈ Ov R hn C₀ F, (g : QQ R hn) = f := by
  obtain ⟨g, hg, rfl⟩ := h hf; exact ⟨g, ⟨hg, hf⟩, rfl⟩

theorem map_fin {C₀ : Subgroup G} (h : Finite C₀) : Finite (C₀.map (QuotientGroup.mk' (KD R hn))) :=
  Set.Finite.to_subtype (((Set.toFinite (C₀ : Set G)).image (QuotientGroup.mk' (KD R hn))).subset (fun _ hx => hx))

def cj (x : G) (F : Subgroup G) : Subgroup G := F.map (MulAut.conj x⁻¹).toMonoidHom
theorem mem_cj {x : G} {F : Subgroup G} {f : G} (h : f ∈ F) : x⁻¹ * f * x ∈ cj x F := ⟨f, h, by simp⟩
theorem cj_fin {x : G} {F : Subgroup G} (h : Finite F) : Finite (cj x F) := by
  have : ((fun f => x⁻¹ * f * x) '' (F : Set G)).Finite := (Set.toFinite _).image _
  refine Set.Finite.to_subtype (this.subset ?_)
  rintro _ ⟨f, hf, rfl⟩; exact ⟨f, hf, by simp⟩

include h4 b hs in
theorem ext_old {C₀ : Subgroup G} {θ₀ : G → DihedralGroup n} {r : ℕ} (hC : b.Cp C₀ θ₀ r) {F : Subgroup (QQ R hn)}
    (hF : F ≤ C₀.map (QuotientGroup.mk' (KD R hn))) (hr : ∃ f ∈ F, rkQ R hn b f = r) (x : QQ R hn)
    (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ C₀.map (QuotientGroup.mk' (KD R hn))) :
    ∃ y ∈ C₀.map (QuotientGroup.mk' (KD R hn)), ∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y := by
  have hCf := b.cp_fin hC
  have hOf := ov_fin R hn hCf F
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : ∀ i : Ov R hn C₀ F, ∃ g ∈ C₀, (g : QQ R hn) = (x₀ : QQ R hn)⁻¹ * (i.1 : QQ R hn) * x₀ := fun i => by
    obtain ⟨g, hg, h⟩ := hx _ i.2.2; exact ⟨g, hg, h⟩
  choose g' g1 g2 using h1
  obtain ⟨c, hc⟩ := lifts_conj R hn h4 b hs (ι := Ov R hn C₀ F) (cj_fin (x := x₀) hOf) hCf (fun i => x₀⁻¹ * i.1 * x₀) g'
    (fun i => mem_cj i.2) g1 (fun i => (g2 i).symm)
  have e1 : ∀ i : Ov R hn C₀ F, (x₀ * c⁻¹)⁻¹ * i.1 * (x₀ * c⁻¹) = g' i := fun i => by rw [← hc i]; group
  obtain ⟨y, hy, h2⟩ := b.ext hC (Ov R hn C₀ F) inf_le_left (by
    obtain ⟨f, hf, h3⟩ := hr
    obtain ⟨g, hg, rfl⟩ := ov_ex R hn hF hf
    exact ⟨g, hg, by rw [← h3, rkQ_eq R hn h4 b hs (fin_ord hOf hg)]⟩) (x₀ * c⁻¹) (fun f hf => by rw [e1 ⟨f, hf⟩]; exact g1 _)
  refine ⟨(y : QQ R hn), ⟨y, hy, rfl⟩, fun f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := ov_ex R hn hF hf
  rw [← g2 ⟨g, hg⟩, ← e1 ⟨g, hg⟩, h2 g hg]; rfl

include h4 b hs in
/-- The second extension property when the larger group lifts. -/
theorem ext2_sec {C₀ : Subgroup G} {θ₀ : G → DihedralGroup n} {r : ℕ} (hC : b.Cp C₀ θ₀ r) {F A : Subgroup (QQ R hn)} {E : Subgroup G}
    (hF : F ≤ C₀.map (QuotientGroup.mk' (KD R hn))) (hr : ∃ f ∈ F, rkQ R hn b f = r) {x : QQ R hn}
    (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ F) (hx2 : x ^ 2 ∈ F) (hFA : F ≤ A) (hxA : x ∈ A) (hE : Sec R hn A E) :
    ∃ y ∈ C₀.map (QuotientGroup.mk' (KD R hn)), (∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y) ∧ y ^ 2 = x ^ 2 := by
  have hOf := ov_fin R hn (b.cp_fin hC) F
  obtain ⟨hEf, _, hE2⟩ := hE
  have h1 : ∀ i : Ov R hn C₀ F, ∃ g ∈ E, (g : QQ R hn) = i.1 := fun i => hE2 _ (hFA i.2.2)
  choose s s1 s2 using h1
  obtain ⟨c, hc⟩ := lifts_conj R hn h4 b hs (ι := Ov R hn C₀ F) hOf hEf (fun i => i.1) s (fun i => i.2) s1 (fun i => (s2 i).symm)
  obtain ⟨u, hu, rfl⟩ := hE2 x hxA
  -- an element of `E` over an element of `F` comes from the old group
  have back : ∀ e ∈ E, (e : QQ R hn) ∈ F → ∃ i ∈ Ov R hn C₀ F, c⁻¹ * e * c = i ∧ (i : QQ R hn) = e := fun e he h => by
    obtain ⟨i, hi, h2⟩ := ov_ex R hn hF h
    have h3 : s ⟨i, hi⟩ = e := fin_inj R hn hEf (s1 _) he (by rw [s2, h2])
    refine ⟨i, hi, ?_, h2⟩
    rw [← h3, ← hc ⟨i, hi⟩]; group
  set x₁ := c⁻¹ * u * c with hx₁
  have a1 : ∀ f ∈ Ov R hn C₀ F, x₁⁻¹ * f * x₁ ∈ Ov R hn C₀ F ∧ ((x₁⁻¹ * f * x₁ : G) : QQ R hn) = (u : QQ R hn)⁻¹ * f * u := fun f hf => by
    have h2 : u⁻¹ * s ⟨f, hf⟩ * u ∈ E := E.mul_mem (E.mul_mem (E.inv_mem hu) (s1 _)) hu
    have h3 : ((u⁻¹ * s ⟨f, hf⟩ * u : G) : QQ R hn) = (u : QQ R hn)⁻¹ * f * u := by
      show (u : QQ R hn)⁻¹ * (s ⟨f, hf⟩ : QQ R hn) * u = _
      rw [s2]
    obtain ⟨i, i1, i2, i3⟩ := back _ h2 (by rw [h3]; exact hx _ hf.2)
    have e : x₁⁻¹ * f * x₁ = i := by
      rw [← i2, ← hc ⟨f, hf⟩, hx₁]; group
    rw [e]; exact ⟨i1, by rw [i3, h3]⟩
  have a2 : x₁ ^ 2 ∈ Ov R hn C₀ F ∧ ((x₁ ^ 2 : G) : QQ R hn) = (u : QQ R hn) ^ 2 := by
    obtain ⟨i, i1, i2, i3⟩ := back (u ^ 2) (E.pow_mem hu 2) hx2
    have e : x₁ ^ 2 = i := by rw [← i2, hx₁]; simp only [pow_two]; group
    rw [e]; exact ⟨i1, by rw [i3]; rfl⟩
  obtain ⟨y, hy, h2, h3⟩ := b.ext2 hC (Ov R hn C₀ F) inf_le_left (by
    obtain ⟨f, hf, h3⟩ := hr
    obtain ⟨g, hg, rfl⟩ := ov_ex R hn hF hf
    exact ⟨g, hg, by rw [← h3, rkQ_eq R hn h4 b hs (fin_ord hOf hg)]⟩) x₁ (fun f hf => (a1 f hf).1) a2.1
  refine ⟨(y : QQ R hn), ⟨y, hy, rfl⟩, fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := ov_ex R hn hF hf
    rw [← (a1 g hg).2, h2 g hg]; rfl
  · rw [← a2.2, ← h3]; rfl

/-- The group generated by `F` and an element whose square lies in `F`. -/
def two {B : Type} [Group B] (F : Subgroup B) (x : B) (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ F) (hx2 : x ^ 2 ∈ F) : Subgroup B where
  carrier := {a | a ∈ F ∨ x⁻¹ * a ∈ F}
  mul_mem' := by
    rintro a c (ha | ha) (hc | hc)
    · exact Or.inl (F.mul_mem ha hc)
    · right
      have : x⁻¹ * (a * c) = (x⁻¹ * a * x) * (x⁻¹ * c) := by group
      rw [this]; exact F.mul_mem (hx a ha) hc
    · right; rw [← mul_assoc]; exact F.mul_mem ha hc
    · left
      have : a * c = x ^ 2 * (x⁻¹ * (x⁻¹ * a) * x) * (x⁻¹ * c) := by rw [pow_two]; group
      rw [this]; exact F.mul_mem (F.mul_mem hx2 (hx _ ha)) hc
  one_mem' := Or.inl F.one_mem
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (F.inv_mem ha)
    · right
      have : x⁻¹ * a⁻¹ = (x⁻¹ * (x⁻¹ * a)⁻¹ * x) * (x ^ 2)⁻¹ := by rw [pow_two]; group
      rw [this]; exact F.mul_mem (hx _ (F.inv_mem ha)) (F.inv_mem hx2)

theorem two_fin {B : Type} [Group B] {F : Subgroup B} (hF : Finite F) (x : B) (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ F) (hx2 : x ^ 2 ∈ F) : Finite (two F x hx hx2) := by
  have h : (F : Set B).Finite := Set.toFinite _
  refine Set.Finite.to_subtype ((h.union (h.image (fun f => x * f))).subset ?_)
  rintro a (ha | ha)
  · exact Or.inl ha
  · exact Or.inr ⟨_, ha, by group⟩

include h4 b hs in
theorem ext2_old {C₀ : Subgroup G} {θ₀ : G → DihedralGroup n} {r : ℕ} (hC : b.Cp C₀ θ₀ r) {F : Subgroup (QQ R hn)}
    (hF : F ≤ C₀.map (QuotientGroup.mk' (KD R hn))) (hr : ∃ f ∈ F, rkQ R hn b f = r) (x : QQ R hn)
    (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ F) (hx2 : x ^ 2 ∈ F) :
    ∃ y ∈ C₀.map (QuotientGroup.mk' (KD R hn)), (∀ f ∈ F, x⁻¹ * f * x = y⁻¹ * f * y) ∧ y ^ 2 = x ^ 2 := by
  have hCf := b.cp_fin hC
  have hOf := ov_fin R hn hCf F
  have hFf : Finite F := by
    have := map_fin R hn hCf
    exact Set.Finite.to_subtype ((Set.toFinite (C₀.map (QuotientGroup.mk' (KD R hn)) : Set (QQ R hn))).subset hF)
  have hAf := two_fin hFf x hx hx2
  have xA : x ∈ two F x hx hx2 := Or.inr (by rw [inv_mul_cancel]; exact F.one_mem)
  rcases lift_or R hn hAf with ⟨E, hE⟩ | ⟨X, hX, h1, g₁, c₁, g2, g3, g4⟩
  · exact ext2_sec R hn h4 b hs hC hF hr hx hx2 (fun f hf => Or.inl hf) xA hE
  -- the group rotates a circle: correct `x` by the half-turn
  obtain ⟨x₀, x1, rfl⟩ := h1 x xA
  obtain ⟨h, k1, k2, k3, k4⟩ := Rot.half_of (rot_lap R hn) b h4 X hX 1
  have hh : ((h : QQ R hn)) * h = 1 := (mk_one R hn).mpr k4
  have cen : ∀ u : G, u • X = X → (h : QQ R hn) * u = u * h := fun u hu => by
    have h5 := mk_eq R hn (g := u * h) (k3 u hu)
    have e : h * u * h⁻¹ * u⁻¹ * (u * h) = h * u := by group
    rw [e] at h5; exact h5
  have hTr : Rot.Tr (rot R hn) X h ((n / 2 : ℕ) : ℤ) := ⟨k1, fun z hz => by
    rw [k2 z hz]; have : 2 * (n / 2) = n := by omega
    rw [mul_one]; have : 2 * ((n / 2 : ℕ) : ℤ) = n := by exact_mod_cast this
    rw [this]⟩
  have FX : ∀ f ∈ F, ∃ g : G, g • X = X ∧ (g : QQ R hn) = f := fun f hf => h1 f (Or.inl hf)
  set x := (x₀ : QQ R hn) with hxdef
  have hx' : ∀ f ∈ F, ((h : QQ R hn) * x)⁻¹ * f * ((h : QQ R hn) * x) = x⁻¹ * f * x := fun f hf => by
    obtain ⟨g, g5, rfl⟩ := FX f hf
    calc ((h : QQ R hn) * x)⁻¹ * g * ((h : QQ R hn) * x) = x⁻¹ * ((h : QQ R hn)⁻¹ * (g * h)) * x := by group
      _ = _ := by rw [← cen g g5]; group
  have hxx : ((h : QQ R hn) * x) ^ 2 = x ^ 2 := by
    calc ((h : QQ R hn) * x) ^ 2 = h * (x * h) * x := by rw [pow_two]; group
      _ = (h * h) * (x * x) := by rw [hxdef, ← cen x₀ x1]; group
      _ = _ := by rw [hh, one_mul, pow_two]
  have hy1 : ∀ f ∈ F, ((h : QQ R hn) * x)⁻¹ * f * ((h : QQ R hn) * x) ∈ F := fun f hf => by rw [hx' f hf]; exact hx f hf
  have hy2 : ((h : QQ R hn) * x) ^ 2 ∈ F := by rw [hxx]; exact hx2
  have hA'f := two_fin hFf _ hy1 hy2
  -- old elements do not rotate
  have old : ∀ g : G, (g : QQ R hn) ∈ F → ∀ c, Rot.Tr (rot R hn) X g c → (n : ℤ) ∣ c := fun g hg c hc => by
    obtain ⟨f, f1, f2⟩ := ov_ex R hn hF hg
    exact no_lift R hn hs hX hc (fin_ord hOf f1) f2
  obtain ⟨f₁, hf₁, e₁⟩ : ∃ f₁ ∈ F, (g₁ : QQ R hn) = x * f₁ := by
    rcases g2 with g2 | g2
    · exact absurd (old g₁ g2 c₁ g3) g4
    · exact ⟨_, g2, by rw [hxdef]; group⟩
  have hc₁ : (n : ℤ) ∣ ((n / 2 : ℕ) : ℤ) + c₁ := by
    have h5 := old (g₁ * g₁) (by
      show (g₁ : QQ R hn) * g₁ ∈ F
      have : (g₁ : QQ R hn) * g₁ = x ^ 2 * (x⁻¹ * f₁ * x) * f₁ := by rw [e₁, pow_two]; group
      rw [this]; exact F.mul_mem (F.mul_mem hx2 (hx f₁ hf₁)) hf₁) _ (g3.mul g3)
    obtain ⟨m, hm⟩ := h5
    have h6 : 2 * ((n / 2 : ℕ) : ℤ) = n := by have : 2 * (n / 2) = n := by omega
                                              exact_mod_cast this
    rcases Int.even_or_odd' m with ⟨m', rfl | rfl⟩
    · exact absurd ⟨m', by linarith [show (n : ℤ) * (2 * m') = 2 * (n * m') by ring]⟩ g4
    · exact ⟨m' + 1, by linarith [show (n : ℤ) * (2 * m' + 1) = 2 * (n * m') + n by ring, show (n : ℤ) * (m' + 1) = n * m' + n by ring]⟩
  obtain ⟨E, hE⟩ := sec_of R hn hX hA'f (fun a ha => by
    rcases ha with ha | ha
    · exact FX a ha
    · obtain ⟨g, g5, g6⟩ := FX _ ha
      refine ⟨h * x₀ * g, by rw [mul_smul, mul_smul, g5, x1, k1], ?_⟩
      show (h : QQ R hn) * x₀ * g = a
      rw [g6, hxdef]; group) (fun g hg c hc => by
    rcases hg with hg | hg
    · exact old g hg c hc
    · have h5 := (hTr.mul g3).inv.mul hc
      have h6 := old ((h * g₁)⁻¹ * g) (by
        show ((h : QQ R hn) * g₁)⁻¹ * g ∈ F
        have : ((h : QQ R hn) * g₁)⁻¹ * g = f₁⁻¹ * (((h : QQ R hn) * x)⁻¹ * g) := by rw [e₁]; group
        rw [this]; exact F.mul_mem (F.inv_mem hf₁) hg) _ h5
      have h7 := dvd_add h6 hc₁
      rwa [show -(((n / 2 : ℕ) : ℤ) + c₁) + c + (((n / 2 : ℕ) : ℤ) + c₁) = c by ring] at h7)
  obtain ⟨y, y1, y2, y3⟩ := ext2_sec R hn h4 b hs hC hF hr hy1 hy2 (fun f hf => Or.inl hf) (Or.inr (by rw [inv_mul_cancel]; exact F.one_mem)) hE
  exact ⟨y, y1, fun f hf => by rw [← y2 f hf, hx' f hf], by rw [y3, hxx]⟩

/-- An element that conjugates a rotation of a circle into its stabilizer preserves the circle. -/
theorem keep_circle {X : OO S} (hX : (rot R hn).L X) {g x : G} {c : ℤ} (hg : Rot.Tr (rot R hn) X g c) (hc : ¬ (n : ℤ) ∣ c)
    (h : (x : QQ R hn)⁻¹ * g * x ∈ CX R hn X) : (x : QQ R hn) ∈ CX R hn X := by
  obtain ⟨u, hu, h1⟩ := h
  have hu : u • X = X := hu
  have h1 : (u : QQ R hn) = ((x⁻¹ * g * x : G) : QQ R hn) := h1
  obtain ⟨δ, d1, d2⟩ := (Orb.qeq (KD R hn)).mp h1.symm
  -- `g` preserves the circle of `x • X`
  have h2 : (x * δ * x⁻¹ * g) • x • X = x • X := by
    have e : (x * δ * x⁻¹ * g) • x • X = x • (δ * (x⁻¹ * g * x)) • X := by simp only [← mul_smul]; congr 1; group
    rw [e, d2, hu]
  by_cases hq : (rot R hn).Nq X (x • X)
  · exact absurd ((rot R hn).rot_uniq hX hg.1 hg.2 ((rot R hn).D_normal.conj_mem δ d1 x) h2 hq) hc
  · unfold Rot.Nq at hq; push_neg at hq
    obtain ⟨ε, e1, e2⟩ := hq
    exact ⟨ε * x, by show (ε * x) • X = X; rw [mul_smul]; exact e2, mk_eq R hn e1⟩

include h4 b hs in
theorem cnj_old {C₀ C₁ : Subgroup G} {θ₀ θ₁ : G → DihedralGroup n} {r : ℕ} (hC : b.Cp C₀ θ₀ r) (hC1 : b.Cp C₁ θ₁ r) {F : Subgroup (QQ R hn)}
    (hF : F ≤ C₀.map (QuotientGroup.mk' (KD R hn))) (hr : ∃ f ∈ F, rkQ R hn b f = r) (x : QQ R hn)
    (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ C₁.map (QuotientGroup.mk' (KD R hn))) :
    ∃ t, (∀ f ∈ F, t⁻¹ * f * t = x⁻¹ * f * x) ∧
      ∀ g, g ∈ C₀.map (QuotientGroup.mk' (KD R hn)) ↔ t⁻¹ * g * t ∈ C₁.map (QuotientGroup.mk' (KD R hn)) := by
  have hCf := b.cp_fin hC
  have hOf := ov_fin R hn hCf F
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 : ∀ i : Ov R hn C₀ F, ∃ g ∈ C₁, (g : QQ R hn) = (x₀ : QQ R hn)⁻¹ * (i.1 : QQ R hn) * x₀ := fun i => by
    obtain ⟨g, hg, h⟩ := hx _ i.2.2; exact ⟨g, hg, h⟩
  choose g' g1 g2 using h1
  obtain ⟨c, hc⟩ := lifts_conj R hn h4 b hs (ι := Ov R hn C₀ F) (cj_fin (x := x₀) hOf) (b.cp_fin hC1) (fun i => x₀⁻¹ * i.1 * x₀) g'
    (fun i => mem_cj i.2) g1 (fun i => (g2 i).symm)
  have e1 : ∀ i : Ov R hn C₀ F, (x₀ * c⁻¹)⁻¹ * i.1 * (x₀ * c⁻¹) = g' i := fun i => by rw [← hc i]; group
  obtain ⟨t, h2, h3⟩ := b.cnj hC hC1 (Ov R hn C₀ F) inf_le_left (by
    obtain ⟨f, hf, h3⟩ := hr
    obtain ⟨g, hg, rfl⟩ := ov_ex R hn hF hf
    exact ⟨g, hg, by rw [← h3, rkQ_eq R hn h4 b hs (fin_ord hOf hg)]⟩) (x₀ * c⁻¹) (fun f hf => by rw [e1 ⟨f, hf⟩]; exact g1 _)
  refine ⟨(t : QQ R hn), fun f hf => ?_, fun g => ⟨?_, ?_⟩⟩
  · obtain ⟨g, hg, rfl⟩ := ov_ex R hn hF hf
    rw [← g2 ⟨g, hg⟩, ← e1 ⟨g, hg⟩, ← h2 g hg]; rfl
  · rintro ⟨g, hg, rfl⟩; exact ⟨_, (h3 g).mp hg, rfl⟩
  · rintro ⟨g₁, hg₁, h5⟩
    refine ⟨t * g₁ * t⁻¹, (h3 _).mpr (by have : t⁻¹ * (t * g₁ * t⁻¹) * t = g₁ := by group
                                         rw [this]; exact hg₁), ?_⟩
    have h5 : (g₁ : QQ R hn) = (t : QQ R hn)⁻¹ * g * t := h5
    show (t : QQ R hn) * (g₁ : QQ R hn) * (t : QQ R hn)⁻¹ = g
    rw [h5]; group

include h4 hs in
theorem cnj_new {X X' : OO S} (hX : (rot R hn).L X) (hX' : (rot R hn).L X') {F : Subgroup (QQ R hn)} (hF : F ≤ CX R hn X)
    (hr : ∃ f ∈ F, rkQ R hn b f = b.L + 1) (x : QQ R hn) (hx : ∀ f ∈ F, x⁻¹ * f * x ∈ CX R hn X') :
    ∃ t, (∀ f ∈ F, t⁻¹ * f * t = x⁻¹ * f * x) ∧ ∀ g, g ∈ CX R hn X ↔ t⁻¹ * g * t ∈ CX R hn X' := by
  obtain ⟨f, hf, h3⟩ := hr
  obtain ⟨g, hg, rfl⟩ := hF hf
  obtain ⟨c, c1, c2⟩ := (rk_new R hn h4 b hs hX (g := g) hg).mp h3
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, hu, h1⟩ := hx _ hf
  have hu : u • X' = X' := hu
  have h1 : (u : QQ R hn) = ((x⁻¹ * g * x : G) : QQ R hn) := h1
  obtain ⟨δ, d1, d2⟩ := (Orb.qeq (KD R hn)).mp h1.symm
  have h2 : (x * δ * x⁻¹ * g) • x • X' = x • X' := by
    have e : (x * δ * x⁻¹ * g) • x • X' = x • (δ * (x⁻¹ * g * x)) • X' := by simp only [← mul_smul]; congr 1; group
    rw [e, d2, hu]
  have hq : ¬ (rot R hn).Nq X (x • X') := fun hq => c2 ((rot R hn).rot_uniq hX c1.1 c1.2 ((rot R hn).D_normal.conj_mem δ d1 x) h2 hq)
  unfold Rot.Nq at hq; push_neg at hq
  obtain ⟨ε, e1, e2⟩ := hq
  have ex : ((ε * x : G) : QQ R hn) = x := mk_eq R hn e1
  have e3 : (ε * x) • X' = X := by rw [mul_smul]; exact e2
  have e4 : (ε * x)⁻¹ • X = X' := by rw [inv_smul_eq_iff]; exact e3.symm
  refine ⟨x, fun _ _ => rfl, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    have ha : a • X = X := ha
    refine ⟨(ε * x)⁻¹ * a * (ε * x), by show _ • X' = X'; rw [mul_smul, mul_smul, e3, ha, e4], ?_⟩
    show ((ε * x : G) : QQ R hn)⁻¹ * (a : QQ R hn) * ((ε * x : G) : QQ R hn) = _
    rw [ex]; rfl
  · rintro ⟨a₁, ha, h5⟩
    have ha : a₁ • X' = X' := ha
    refine ⟨(ε * x) * a₁ * (ε * x)⁻¹, by show _ • X = X; rw [mul_smul, mul_smul, e4, ha, e3], ?_⟩
    have h5 : (a₁ : QQ R hn) = (x : QQ R hn)⁻¹ * a * x := h5
    show ((ε * x : G) : QQ R hn) * (a₁ : QQ R hn) * ((ε * x : G) : QQ R hn)⁻¹ = a
    rw [ex, h5]; group

omit b in
theorem cp_leL (b : Brn G n) (hn : 311 < n) {C : Subgroup G} {θ : G → DihedralGroup n} {r : ℕ} (h : b.Cp C θ r) : r ≤ b.L := by
  obtain ⟨c, hc, h1⟩ := b.cp_base h
  have : Fact (1 < n) := ⟨by omega⟩
  rw [← (b.cp_top h c hc).mpr ⟨1, one_ne_zero, h1⟩]; exact b.rk_le c

include b in
open Classical in
/-- Homomorphisms to dihedral groups separate the elements of finite subgroups of the quotient. -/
theorem sepQ (F : Subgroup (QQ R hn)) (hF : Finite F) (x : QQ R hn) (hx : x ∈ F) (h1 : x ≠ 1) :
    ∃ φ : QQ R hn → DihedralGroup n, HomOn F φ ∧ φ x ≠ 1 := by
  -- a homomorphism upstairs that does not depend on the lift
  have down : ∀ (E : Subgroup G) (χ : G → DihedralGroup n), HomOn E χ → (∀ u ∈ E, ∀ v ∈ E, (u : QQ R hn) = v → χ u = χ v) →
      (∀ a ∈ F, ∃ g ∈ E, (g : QQ R hn) = a) → ∀ g ∈ E, (g : QQ R hn) = x → χ g ≠ 1 → ∃ φ : QQ R hn → DihedralGroup n, HomOn F φ ∧ φ x ≠ 1 := by
    intro E χ c1 c2 c3 g hg hgx hχ
    let φ : QQ R hn → DihedralGroup n := fun q => if h : ∃ g ∈ E, (g : QQ R hn) = q then χ h.choose else 1
    have hφ : ∀ u ∈ E, φ (u : QQ R hn) = χ u := fun u hu => by
      have ex : ∃ g ∈ E, (g : QQ R hn) = u := ⟨u, hu, rfl⟩
      show (if h : ∃ g ∈ E, (g : QQ R hn) = u then χ h.choose else 1) = χ u
      rw [dif_pos ex]; exact c2 _ ex.choose_spec.1 _ hu ex.choose_spec.2
    refine ⟨φ, fun a ha a' ha' => ?_, by rw [← hgx, hφ g hg]; exact hχ⟩
    obtain ⟨u, hu, rfl⟩ := c3 a ha
    obtain ⟨u', hu', rfl⟩ := c3 a' ha'
    have := hφ (u * u') (E.mul_mem hu hu')
    exact this.trans (by rw [c1 u hu u' hu', hφ u hu, hφ u' hu'])
  rcases lift_or R hn hF with ⟨E, e1, _, e3⟩ | ⟨X, hX, h, _⟩
  · obtain ⟨g, hg, rfl⟩ := e3 x hx
    obtain ⟨χ, c1, c2⟩ := b.sep E e1 g hg (fun e => h1 (by rw [e]; rfl))
    exact down E χ c1 (fun u hu v hv e => by rw [fin_inj R hn e1 hu hv e]) e3 g hg rfl c2
  · obtain ⟨g, hg, rfl⟩ := h x hx
    have hgE : g ∈ MulAction.stabilizer G X := hg
    have θh : HomOn (MulAction.stabilizer G X) (thG R hn X) := fun x hx y hy => thG_mul R hn hX hx hy
    -- two lifts differ by full turns
    have two : ∀ u ∈ MulAction.stabilizer G X, ∀ v ∈ MulAction.stabilizer G X, (u : QQ R hn) = v → ∃ k : ℤ, u = (rot R hn).ρ X ^ k * v := fun u hu v hv e => by
      obtain ⟨k, hk⟩ := D_stab R hn (mk_D R hn e) (by rw [mul_smul, Rot.inv_fix hv]; exact hu)
      exact ⟨k, by rw [← hk]; group⟩
    by_cases h2 : thG R hn X g = 1
    · obtain ⟨ψ, C, hC, k1, k2, k3⟩ := Rot.line_hom (rot_lap R hn) b hX
      obtain ⟨t, t1, _, t3⟩ := (rot_lap R hn).t X hX
      have tE : t ∈ MulAction.stabilizer G X := t1
      have ρ1 : ∀ k : ℤ, (rot R hn).ρ X ^ k ∈ MulAction.stabilizer G X ∧ ψ ((rot R hn).ρ X ^ k) = 1 := fun k => by
        rw [t3]; refine ⟨Subgroup.zpow_mem _ (Subgroup.pow_mem _ tE n) k, ?_⟩
        rw [k1.zpow (Subgroup.pow_mem _ tE n), k1.pow tE, b.expF hC (k3 t tE), one_zpow]
      have hψ : ψ g ≠ 1 := fun e => h1 (by
        have hT : ∃ k : ℤ, Rot.Tr (rot R hn) X g (n * k) := by
          rcases Rot.tr_or_rf hX hg with ⟨c, hc⟩ | ⟨c, hc⟩
          · rw [thG_tr R hn hX hc] at h2
            have h2 : ((c : ℤ) : ZMod n) = 0 := by rw [DihedralGroup.one_def] at h2; injection h2
            obtain ⟨k, hk⟩ := dvd_c.mpr h2
            exact ⟨k, by rwa [hk] at hc⟩
          · rw [thG_rf R hn hX hc] at h2; exact absurd h2 (fun h => by rw [DihedralGroup.one_def] at h; injection h)
        obtain ⟨k, hk⟩ := hT
        rw [Rot.in_D (rot_lap R hn) b hX hC k1 k2 k3 hk e]; exact (mk_one R hn).mpr (ρ_mk R hn hX k))
      obtain ⟨χ, c1, c2⟩ := b.sep C hC (ψ g) (k3 g hgE) hψ
      refine down (MulAction.stabilizer G X) (fun u => χ (ψ u)) (fun u hu v hv => by simp only; rw [k1 u hu v hv, c1 _ (k3 u hu) _ (k3 v hv)])
        (fun u hu v hv e => ?_) (fun a ha => by obtain ⟨u, hu, e⟩ := h a ha; exact ⟨u, hu, e⟩) g hgE rfl c2
      obtain ⟨k, rfl⟩ := two u hu v hv e
      simp only; rw [k1 _ (ρ1 k).1 v hv, (ρ1 k).2, one_mul]
    · refine down (MulAction.stabilizer G X) (thG R hn X) θh (fun u hu v hv e => ?_) (fun a ha => by obtain ⟨u, hu, e⟩ := h a ha; exact ⟨u, hu, e⟩) g hgE rfl h2
      obtain ⟨k, rfl⟩ := two u hu v hv e
      rw [thG_mul R hn hX (ρ_tr R hn hX k).1 hv, thG_tr R hn hX (ρ_tr R hn hX k)]
      push_cast; rw [ZMod.natCast_self, zero_mul]; exact one_mul _

open Classical in
/-- The structure of finite subgroups of the quotient. -/
noncomputable def brnQ : Brn (QQ R hn) n where
  L := b.L + 1
  rk := rkQ R hn b
  rk_le q := by
    unfold rkQ; split
    · rename_i h; have := b.rk_le h.choose; omega
    · exact le_rfl
  rk_conj g x := by
    by_cases h : ∃ f : G, (f : QQ R hn) = x ∧ ∃ m : ℕ, 0 < m ∧ f ^ m = 1
    · obtain ⟨f, rfl, hf⟩ := h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      have hf' : ∃ m : ℕ, 0 < m ∧ (g * f * g⁻¹) ^ m = 1 := by obtain ⟨m, hm, h1⟩ := hf; exact ⟨m, hm, by rw [conj_pow, h1]; group⟩
      have e1 := rkQ_eq R hn h4 b hs hf'
      rw [b.rk_conj, ← rkQ_eq R hn h4 b hs hf] at e1; exact e1
    · have h' : ¬ ∃ f : G, (f : QQ R hn) = g * x * g⁻¹ ∧ ∃ m : ℕ, 0 < m ∧ f ^ m = 1 := by
        rintro ⟨f, h1, m, hm, h2⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
        refine h ⟨g⁻¹ * f * g, ?_, m, hm, ?_⟩
        · show (g : QQ R hn)⁻¹ * f * g = x
          rw [h1]; group
        · have := conj_pow (i := m) (a := g⁻¹) (b := f); rw [inv_inv] at this; rw [this, h2]; group
      unfold rkQ; rw [dif_neg h, dif_neg h']
  rk_zero q := by
    constructor
    · intro h
      by_cases h' : ∃ f : G, (f : QQ R hn) = q ∧ ∃ m : ℕ, 0 < m ∧ f ^ m = 1
      · obtain ⟨f, rfl, hf⟩ := h'
        rw [rkQ_eq R hn h4 b hs hf] at h
        rw [(b.rk_zero f).mp h]; rfl
      · unfold rkQ at h; rw [dif_neg h'] at h; omega
    · rintro rfl
      have := rkQ_eq R hn h4 b hs (g := 1) ⟨1, by omega, one_pow _⟩
      exact this.trans ((b.rk_zero 1).mpr rfl)
  Cp := CpQ R hn b
  cp_fin := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, _⟩ | ⟨X, hX, rfl, _, _⟩)
    · exact map_fin R hn (b.cp_fin h1)
    · exact CX_fin R hn hX
  cp_hom := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, h2⟩ | ⟨X, hX, rfl, rfl, _⟩)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have e := h2 (x * y) (C₀.mul_mem hx hy)
      exact e.trans (by rw [b.cp_hom h1 x hx y hy, ← h2 x hx, ← h2 y hy]; rfl)
    · exact thQ_hom R hn hX
  cp_base := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, h2⟩ | ⟨X, hX, rfl, rfl, _⟩)
    · obtain ⟨c, hc, h3⟩ := b.cp_base h1
      exact ⟨(c : QQ R hn), ⟨c, hc, rfl⟩, by rw [h2 c hc, h3]⟩
    · obtain ⟨t, t1, t2, _⟩ := (rot_lap R hn).t X hX
      refine ⟨(t : QQ R hn), ⟨t, t1, rfl⟩, ?_⟩
      rw [thQ_eq R hn hX t1, thG_tr R hn hX (c := 1) ⟨t1, fun z hz => by rw [t2 z hz]; ring⟩]; norm_num
  cp_top := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, h2⟩ | ⟨X, hX, rfl, rfl, rfl⟩) g hg
    · obtain ⟨x, hx, rfl⟩ := hg
      have e := rkQ_eq R hn h4 b hs (fin_ord (b.cp_fin h1) hx)
      have e2 := b.cp_top h1 x hx
      rw [← h2 x hx, ← e] at e2; exact e2
    · exact top_new R hn h4 b hs hX hg
  cp_le := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, h2⟩ | ⟨X, hX, rfl, rfl, rfl⟩) g hg
    · obtain ⟨x, hx, rfl⟩ := hg
      have e := rkQ_eq R hn h4 b hs (fin_ord (b.cp_fin h1) hx)
      exact e.le.trans (b.cp_le h1 x hx)
    · unfold rkQ; split
      · rename_i h; have := b.rk_le h.choose; omega
      · exact le_rfl
  comp F hF hF1 := by
    rcases lift_or R hn hF with ⟨E, h1, h2, h3⟩ | ⟨X, hX, h1, g, c, g1, g2, g3⟩
    · have hE1 : E ≠ ⊥ := fun h => hF1 (by
        rw [Subgroup.eq_bot_iff_forall]; intro x hx
        obtain ⟨f, hf, rfl⟩ := h3 x hx
        rw [h, Subgroup.mem_bot] at hf; rw [hf]; rfl)
      obtain ⟨C₀, θ₀, r, k1, k2, f, hf, k3⟩ := b.comp E h1 hE1
      refine ⟨C₀.map (QuotientGroup.mk' (KD R hn)), fun q => if h : ∃ g ∈ C₀, (g : QQ R hn) = q then θ₀ h.choose else 1, r,
        Or.inl ⟨C₀, θ₀, k1, rfl, fun g hg => ?_⟩, fun x hx => ?_, (f : QQ R hn), h2 f hf, ?_⟩
      · have ex : ∃ g' ∈ C₀, (g' : QQ R hn) = g := ⟨g, hg, rfl⟩
        show (if h : ∃ g' ∈ C₀, (g' : QQ R hn) = g then θ₀ h.choose else 1) = θ₀ g
        rw [dif_pos ex, fin_inj R hn (b.cp_fin k1) ex.choose_spec.1 hg ex.choose_spec.2]
      · obtain ⟨f, hf, rfl⟩ := h3 x hx; exact ⟨f, k2 hf, rfl⟩
      · rw [rkQ_eq R hn h4 b hs (fin_ord h1 hf), k3]
    · refine ⟨CX R hn X, thQ R hn X, b.L + 1, Or.inr ⟨X, hX, rfl, rfl, rfl⟩, fun x hx => h1 x hx, (g : QQ R hn), g1, ?_⟩
      exact (rk_new R hn h4 b hs hX g2.1).mpr ⟨c, g2, g3⟩
  ext := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, h2⟩ | ⟨X, hX, rfl, rfl, rfl⟩) F hF hr x hx
    · exact ext_old R hn h4 b hs h1 hF hr x hx
    · obtain ⟨f, hf, h3⟩ := hr
      obtain ⟨g, hg, rfl⟩ := hF hf
      obtain ⟨c, c1, c2⟩ := (rk_new R hn h4 b hs hX (g := g) hg).mp h3
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨_, keep_circle R hn hX c1 c2 (hx _ hf), fun _ _ => rfl⟩
  ext2 := by
    rintro C θ r (⟨C₀, θ₀, h1, rfl, h2⟩ | ⟨X, hX, rfl, rfl, rfl⟩) F hF hr x hx hx2
    · exact ext2_old R hn h4 b hs h1 hF hr x hx hx2
    · obtain ⟨f, hf, h3⟩ := hr
      obtain ⟨g, hg, rfl⟩ := hF hf
      obtain ⟨c, c1, c2⟩ := (rk_new R hn h4 b hs hX (g := g) hg).mp h3
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨_, keep_circle R hn hX c1 c2 (hF (hx _ hf)), fun _ _ => rfl, rfl⟩
  cnj := by
    rintro C θ r C' θ' (⟨C₀, θ₀, h1, rfl, _⟩ | ⟨X, hX, rfl, _, rfl⟩) (⟨C₁, θ₁, h2, rfl, _⟩ | ⟨X', hX', rfl, _, h3⟩) F hF hr x hx
    · exact cnj_old R hn h4 b hs h1 h2 hF hr x hx
    · have := cp_leL b hn h1; omega
    · have := cp_leL b hn h2; omega
    · exact cnj_new R hn h4 b hs hX hX' hF hr x hx
  exp := expQ R hn h4 b
  law := lawQ R hn h4 b
  sep := sepQ R hn b

end EB
