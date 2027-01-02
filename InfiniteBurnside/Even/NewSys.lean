import InfiniteBurnside.Even.Graph

/-! The path system on the quotient by the full turns about all current lines. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

/-- The kernel of one step. -/
noncomputable def KD : Subgroup G := (rot R hn).D
instance : (KD R hn).Normal := (rot R hn).D_normal

/-- The quotient of one step. -/
abbrev QQ : Type := G ⧸ KD R hn

/-- The path of a tight pair, with its ties. -/
noncomputable def RR (u v : OO S) : List (NE S) := (rot R hn).rr (jt (rot R hn)) crO u v

theorem RR_smul {u v : OO S} (ht : (rot R hn).Tight u v) (g : G) : RR R hn (g • u) (g • v) = (RR R hn u v).map (fun e => g • e) :=
  (rot R hn).rr_smul _ _ (jt_smul _ R) (fun g X u v h1 h2 => crO_smul _ g X u v h1 h2) ht g

theorem RR_split {u v X : OO S} (ht : (rot R hn).Tight u v) (hX : (rot R hn).Tie u v X) :
    RR R hn u v = RR R hn u X ++ crO X ((rot R hn).cp X u) ((rot R hn).cp X v) :: RR R hn X v := (rot R hn).rr_split _ _ ht hX

theorem RR_none {u v : OO S} (h : ∀ X, ¬ (rot R hn).Tie u v X) : RR R hn u v = jt (rot R hn) u v := (rot R hn).rr_none _ _ h

theorem RR_rev {u v : OO S} (ht : (rot R hn).Tight u v) : RR R hn v u = ((RR R hn u v).map NE.inv).reverse :=
  (rot R hn).rr_rev _ _ NE.inv (jt_rev _ R) crO_inv ht

theorem RR_self (u : OO S) : RR R hn u u = [] := by
  rw [RR_none R hn, jt_self]
  intro X h
  have := h.2.2.2; have := (rot R hn).hN
  unfold Rot.d at *; omega

theorem jt_ne {u v : OO S} (huv : u ≠ v) (Rt : Rot G (OO S) (2 * n)) : jt Rt u v ≠ [] := by
  unfold jt; rw [if_neg huv]
  split
  · rename_i h
    have := h.choose_spec.ne
    unfold mid; intro hc
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at hc
    exact this hc.1.2
  · simp

theorem RR_ne {u v : OO S} (ht : (rot R hn).Tight u v) (huv : u ≠ v) : RR R hn u v ≠ [] := by
  by_cases h : ∃ X, (rot R hn).Tie u v X
  · obtain ⟨X, hX⟩ := h
    rw [RR_split R hn ht hX]; simp
  · push_neg at h
    rw [RR_none R hn h]; exact jt_ne huv _

theorem rot_L {X : OO S} (h : (rot R hn).L X) : ∃ Y, X = .inr Y := h

theorem RR_walk {u v : OO S} (ht : (rot R hn).Tight u v) (huv : u ≠ v) :
    Walk NE.src NE.inv (vt u ((rot R hn).cp u v)) (RR R hn u v) (vt v ((rot R hn).cp v u)) := by
  have hN := (rot R hn).hN
  induction hm : (rot R hn).tc u v using Nat.strong_induction_on generalizing u v with
  | _ m ih =>
  by_cases h : ∃ X, (rot R hn).Tie u v X
  · obtain ⟨X, hX⟩ := h
    have t1 := ((rot R hn).glue_tight hX.1 hX.2.1.symm hX.2.2.1.symm (by rw [hX.2.2.2]; omega) (le_of_eq hX.2.2.2)).mp ht
    have tl := (rot R hn).tc_lt hX
    rw [RR_split R hn ht hX]
    have w1 := ih _ (by rw [← hm]; exact tl.1) t1.1 hX.2.1.symm rfl
    have w2 := ih _ (by rw [← hm]; exact tl.2) t1.2 hX.2.2.1 rfl
    have big : 239 < (rot R hn).d X u v := by rw [hX.2.2.2]; omega
    have c1 : vt u ((rot R hn).cp u X) = vt u ((rot R hn).cp u v) := by
      cases u with
      | inl a => rfl
      | inr U => rw [(rot R hn).cp_congr (X := .inr U) (v := X) (v' := v) (by
          rw [(rot R hn).glue_end hX.1 ⟨U, rfl⟩ hX.2.1.symm hX.2.2.1.symm (Ne.symm huv) big, sub_self]; exact dvd_zero _)]
    have c2 : vt v ((rot R hn).cp v X) = vt v ((rot R hn).cp v u) := by
      cases v with
      | inl a => rfl
      | inr U => rw [(rot R hn).cp_congr (X := .inr U) (v := X) (v' := u) (by
          rw [(rot R hn).glue_end hX.1 ⟨U, rfl⟩ hX.2.2.1.symm hX.2.1.symm huv (by rw [Rot.d_comm]; exact big), sub_self]; exact dvd_zero _)]
    rw [c1] at w1; rw [c2] at w2
    refine w1.app ?_
    obtain ⟨Y, rfl⟩ := rot_L R hn hX.1
    exact ⟨rfl, w2⟩
  · push_neg at h
    rw [RR_none R hn h]; exact jt_walk _ R huv

/-! The quotient -/
/-- The images of the elements that preserve a line. -/
theorem fin_EX (X : Ln S) : ((fun g : G => (g : QQ R hn)) '' {g : G | g • X = X}).Finite := by
  have hf := rp_cur X
  have hp := hf.1.pos
  set f := rp X with hfd
  have hF : {h : G | ∀ q, h • f q = f q}.Finite := by
    have : Finite (MulAction.stabilizer G (S.src (f 0))) := S.stab _
    refine (Set.toFinite (MulAction.stabilizer G (S.src (f 0)) : Set G)).subset (fun h hh => ?_)
    show h • S.src (f 0) = S.src (f 0)
    rw [← S.smul_src, hh 0]
  -- elements that translate the line
  set P : Set (QQ R hn) := (fun x : G × ℕ => ((x.1 : QQ R hn) * ((sh (S := S) f : G) : QQ R hn) ^ x.2)) '' ({h : G | ∀ q, h • f q = f q} ×ˢ Set.Iio n) with hP
  have hPf : P.Finite := (hF.prod (Set.finite_Iio n)).image _
  have hn1 : (((sh (S := S) f : G) : QQ R hn)) ^ n = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact (rot R hn).H_le_D (X := .inr X) ⟨X, rfl⟩ (Subgroup.mem_zpowers _)
  have tr : ∀ g : G, ∀ c : ℤ, f = mv g c f → (g : QQ R hn) ∈ P := by
    intro g c h1
    have h2 : ∀ q, g • f (q + c) = f q := fun q => (congrFun h1 q).symm
    obtain ⟨j, hj⟩ := shift_dvd hf.1 (g := g⁻¹) (c := c) (fun q => by rw [inv_smul_eq_iff, h2])
    have h3 : ∀ q, (g * sh f ^ j) • f q = f q := fun q => by
      rw [mul_smul, hf.1.sh_zpow, ← h2 q]; congr 2; rw [hj]; ring
    refine ⟨(g * sh f ^ j, ((-j) % n).toNat), ⟨h3, ?_⟩, ?_⟩
    · have := Int.emod_lt_of_pos (-j) (show (0 : ℤ) < n by omega)
      have := Int.emod_nonneg (-j) (show (n : ℤ) ≠ 0 by omega)
      show _ < n; omega
    · show ((g * sh (S := S) f ^ j : G) : QQ R hn) * ((sh (S := S) f : G) : QQ R hn) ^ ((-j) % n).toNat = g
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg (-j) (show (n : ℤ) ≠ 0 by omega)), QuotientGroup.mk_mul,
        QuotientGroup.mk_zpow, mul_assoc, ← zpow_add]
      have h4 := Int.emod_add_mul_ediv (-j) n
      have : j + -j % (n : ℤ) = n * (-(-j / n)) := by linarith
      rw [this, zpow_mul, zpow_natCast, hn1, one_zpow, mul_one]
  have cases2 : ∀ g : G, g • X = X → (∃ c, f = mv g c f) ∨ (∃ c, f = mv g c (rvl f)) := by
    intro g hg
    have := rp_smul g X
    rw [hg] at this
    obtain ⟨c, h | h⟩ := this
    · exact Or.inl ⟨c, h⟩
    · exact Or.inr ⟨c, by rw [rvl_smul] at h; exact h⟩
  by_cases hr : ∃ g₁ c₁, f = mv g₁ c₁ (rvl f)
  · obtain ⟨g₁, c₁, h1⟩ := hr
    refine (hPf.union (hPf.image (fun x => x * (g₁ : QQ R hn)))).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    rcases cases2 g hg with ⟨c, h2⟩ | ⟨c, h2⟩
    · exact Or.inl (tr g c h2)
    · right
      refine ⟨((g * g₁⁻¹ : G) : QQ R hn), tr _ (c - c₁) ?_, by show ((g * g₁⁻¹ : G) : QQ R hn) * g₁ = g; rw [← QuotientGroup.mk_mul, inv_mul_cancel_right]⟩
      have h3 : rvl f = mv g₁⁻¹ (-c₁) f := by
        calc rvl f = mv g₁⁻¹ (-c₁) (mv g₁ c₁ (rvl f)) := (mv_inv _ _ _).symm
          _ = _ := by rw [← h1]
      calc f = mv g c (rvl f) := h2
        _ = mv g c (mv g₁⁻¹ (-c₁) f) := by rw [← h3]
        _ = _ := by rw [mv_mv]; rfl
  · refine hPf.subset ?_
    rintro _ ⟨g, hg, rfl⟩
    rcases cases2 g hg with ⟨c, h2⟩ | ⟨c, h2⟩
    · exact tr g c h2
    · exact absurd ⟨g, c, h2⟩ hr

theorem walk_map {E V E' V' : Type} {src : E → V} {inv : E → E} {src' : E' → V'} {inv' : E' → E'} (φ : E → E') (ψ : V → V')
    (h1 : ∀ e, src' (φ e) = ψ (src e)) (h2 : ∀ e, φ (inv e) = inv' (φ e)) {u v : V} {l : List E} (h : Walk src inv u l v) :
    Walk src' inv' (ψ u) (l.map φ) (ψ v) := by
  induction l generalizing u with
  | nil => exact congrArg ψ h
  | cons e l ih => exact ⟨by rw [h1, h.1], by rw [← h2, h1]; exact ih h.2⟩

noncomputable def qpt (q : QQ R hn) : Orb (KD R hn) (NV S) := Orb.mk _ (.old (S.pt q.out))

theorem qpt_mk (a : G) : qpt R hn (a : QQ R hn) = Orb.mk _ (.old (S.pt a)) := by
  obtain ⟨δ, h1, h2⟩ := (Orb.qeq (KD R hn)).mp (QuotientGroup.out_eq' (a : QQ R hn))
  refine (Orb.eq _).mpr ⟨δ, h1, ?_⟩
  rw [sm_vold, S.smul_pt, h2]

theorem tight_lift (a b : G) : ∃ δ ∈ KD R hn, (rot R hn).Tight (.inl a) (.inl (δ * b)) := by
  obtain ⟨δ, h1, h2, _⟩ := (rot R hn).exists_tight (.inl a) (.inl b)
  exact ⟨δ, h1, h2⟩

noncomputable def qpath (q q' : QQ R hn) : List (Orb (KD R hn) (NE S)) :=
  (RR R hn (.inl q.out) (.inl ((tight_lift R hn q.out q'.out).choose * q'.out))).map (Orb.mk _)

theorem qpath_eq {a b : G} (h : (rot R hn).Tight (.inl a) (.inl b)) :
    qpath R hn a b = (RR R hn (.inl a) (.inl b)).map (Orb.mk _) := by
  obtain ⟨ε, h1, h2⟩ := (Orb.qeq (KD R hn)).mp (QuotientGroup.out_eq' (a : QQ R hn))
  obtain ⟨ε', h1', h2'⟩ := (Orb.qeq (KD R hn)).mp (QuotientGroup.out_eq' (b : QQ R hn))
  have hc := (tight_lift R hn (a : QQ R hn).out (b : QQ R hn).out).choose_spec
  unfold qpath
  set δ := (tight_lift R hn (a : QQ R hn).out (b : QQ R hn).out).choose
  set a₀ := (a : QQ R hn).out
  set b₀ := (b : QQ R hn).out
  have t1 := hc.2.smul (rot R hn) ε
  have e1 := RR_smul R hn hc.2 ε
  have ea : ε • (Sum.inl a₀ : OO S) = Sum.inl a := congrArg Sum.inl h2
  rw [ea] at t1 e1
  -- move b
  have hd : ε' * (ε * δ)⁻¹ ∈ (rot R hn).D := Subgroup.mul_mem _ h1' (Subgroup.inv_mem _ (Subgroup.mul_mem _ h1 hc.1))
  have e2 : (ε' * (ε * δ)⁻¹) • (ε • (Sum.inl (δ * b₀) : OO S)) = Sum.inl b := by
    show Sum.inl (ε' * (ε * δ)⁻¹ * (ε * (δ * b₀))) = _
    rw [← h2']; congr 1; group
  have h3 := (rot R hn).rr_indep (jt (rot R hn)) crO (jt_smul _ R) (fun g X u v h1 h2 => crO_smul _ g X u v h1 h2) hd t1 (by rw [e2]; exact h)
  rw [e2] at h3
  refine Eq.trans ?_ h3.symm
  show _ = List.map (Orb.mk (KD R hn)) (RR R hn (.inl a) (ε • .inl (δ * b₀)))
  rw [e1]; exact (Rot.map_mk h1 _).symm

/-- One step: the new path system. -/
noncomputable def newS : PathSys (QQ R hn) where
  E := Orb (KD R hn) (NE S)
  V := Orb (KD R hn) (NV S)
  aE := inferInstance
  aV := inferInstance
  inv := Orb.map _ NE.inv (fun δ _ x => (NE.smul_inv δ x).symm)
  inv_inv := Orb.ind _ (fun x => congrArg (Orb.mk _) (NE.inv_inv x))
  smul_inv := by
    rintro ⟨g⟩
    exact Orb.ind _ (fun x => congrArg (Orb.mk _) (NE.smul_inv g x))
  src := Orb.map _ NE.src (fun δ _ x => NE.smul_src δ x)
  smul_src := by
    rintro ⟨g⟩
    exact Orb.ind _ (fun x => congrArg (Orb.mk _) (NE.smul_src g x))
  pt := qpt R hn
  smul_pt := by
    rintro ⟨g⟩ ⟨a⟩
    show (g : QQ R hn) • qpt R hn (a : QQ R hn) = qpt R hn ((g * a : G) : QQ R hn)
    rw [qpt_mk, qpt_mk, Orb.act, sm_vold, S.smul_pt]
  path := qpath R hn
  walk := by
    rintro ⟨a⟩ ⟨b⟩
    obtain ⟨δ, h1, h2⟩ := tight_lift R hn a b
    have e : ((δ * b : G) : QQ R hn) = b := ((Orb.qeq _).mpr ⟨δ, h1, rfl⟩).symm
    show Walk _ _ (qpt R hn (a : QQ R hn)) (qpath R hn a b) (qpt R hn (b : QQ R hn))
    rw [← e, qpath_eq R hn h2, qpt_mk, qpt_mk]
    by_cases hab : a = δ * b
    · rw [← hab, RR_self]; rfl
    · have := RR_walk R hn h2 (fun h => hab (Sum.inl.inj h))
      exact walk_map (src := NE.src) (inv := NE.inv) (Orb.mk (KD R hn)) (Orb.mk (KD R hn)) (fun e => rfl) (fun e => rfl) this
  smul_path := by
    rintro ⟨g⟩ ⟨a⟩ ⟨b⟩
    obtain ⟨δ, h1, h2⟩ := tight_lift R hn a b
    have e : ((δ * b : G) : QQ R hn) = b := ((Orb.qeq _).mpr ⟨δ, h1, rfl⟩).symm
    show qpath R hn ((g * a : G) : QQ R hn) ((g : QQ R hn) * (b : QQ R hn)) = (qpath R hn a b).map _
    rw [← e, ← QuotientGroup.mk_mul, qpath_eq R hn h2]
    have h3 := h2.smul (rot R hn) g
    have e3 := RR_smul R hn h2 g
    rw [qpath_eq R hn (a := g * a) (b := g * (δ * b)) h3]
    refine (congrArg (List.map (Orb.mk _)) e3).trans ?_
    rw [List.map_map, List.map_map]; rfl
  rev_path := by
    rintro ⟨a⟩ ⟨b⟩
    obtain ⟨δ, h1, h2⟩ := tight_lift R hn a b
    have e : ((δ * b : G) : QQ R hn) = b := ((Orb.qeq _).mpr ⟨δ, h1, rfl⟩).symm
    show qpath R hn (b : QQ R hn) a = ((qpath R hn a b).map _).reverse
    rw [← e, qpath_eq R hn h2, qpath_eq R hn h2.symm, RR_rev R hn h2, List.map_reverse, List.map_map, List.map_map]; rfl
  path_self := by
    rintro ⟨a⟩
    show qpath R hn (a : QQ R hn) a = []
    rw [qpath_eq R hn ((rot R hn).tight_self _), RR_self]; rfl
  path_ne := by
    rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨δ, h1, h2⟩ := tight_lift R hn a b
    have e : ((δ * b : G) : QQ R hn) = b := ((Orb.qeq _).mpr ⟨δ, h1, rfl⟩).symm
    have h : qpath R hn (a : QQ R hn) b = [] := h
    rw [← e, qpath_eq R hn h2, List.map_eq_nil_iff] at h
    show (a : QQ R hn) = b
    by_contra hne
    refine RR_ne R hn h2 (fun h3 => hne ?_) h
    rw [Sum.inl.inj h3]; exact e
  stab := by
    refine Orb.ind _ (fun w => ?_)
    -- the stabilizer is the image of the stabilizer upstairs
    have key : (MulAction.stabilizer (QQ R hn) (Orb.mk (KD R hn) w) : Set (QQ R hn)) ⊆ (fun g : G => (g : QQ R hn)) '' {g : G | g • w = w} := by
      rintro ⟨g⟩ hg
      have hg : Orb.mk (KD R hn) (g • w) = Orb.mk _ w := hg
      obtain ⟨δ, h1, h2⟩ := (Orb.eq _).mp hg
      exact ⟨δ * g, by show (δ * g) • w = w; rw [mul_smul]; exact h2, ((Orb.qeq _).mpr ⟨δ, h1, rfl⟩).symm⟩
    have fin : ((fun g : G => (g : QQ R hn)) '' {g : G | g • w = w}).Finite := by
      cases w with
      | old v =>
        have : Finite (MulAction.stabilizer G v) := S.stab v
        refine Set.Finite.image _ ((Set.toFinite (MulAction.stabilizer G v : Set G)).subset (fun g hg => ?_))
        exact NV.old.inj hg
      | circ X A =>
        refine (fin_EX R hn X).subset (Set.image_mono (fun g hg => ?_))
        exact (NV.circ.inj hg).1
    exact Set.Finite.to_subtype (fin.subset key)

end EB
