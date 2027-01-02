import InfiniteBurnside.Even.Win

/-! Strong pieces of a later line: 34 laps of a current line, with their starts. They repeat with every lap. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V f f' : ℤ → S.E} {b : Obj S} {s : St S} {a a' : ℤ} {r : ℕ}

def Str (Y f : ℤ → S.E) (a : ℤ) : Prop := Cur S f ∧ (∀ q, a ≤ q → q < a + 34 * per f → Y q = f q) ∧ Y (a - 1) ≠ f (a - 1)

theorem Str.uniq (R : Rules S n) (h : Str Y f a) (h' : Str Y f' a) : f = f' := by
  have p := h.1.1.pos
  have p' := h'.1.1.pos
  exact cur_eq R h.1 h'.1 (a := a) (b := min (a + 34 * per f) (a + 34 * per f'))
    (fun q h1 h2 => (h.2.1 q h1 (by omega)).symm.trans (h'.2.1 q h1 (by omega))) (by omega)

/-- The translate by `k` laps of `Y`. -/
noncomputable def tr (Y : ℤ → S.E) (k : ℤ) (f : ℤ → S.E) : ℤ → S.E := shf ((sh Y ^ k) • f) (-(k * per Y))

theorem per_tr (k : ℤ) : per (tr Y k f) = per f := by unfold tr; rw [per_shf, per_smul]
theorem cur_tr (h : Cur S f) (k : ℤ) : Cur S (tr Y k f) := (h.smul _).shf _
theorem tr_apply (k q : ℤ) : tr Y k f (q + k * per Y) = sh Y ^ k • f q := by
  unfold tr; simp only [shf_apply, Pi.smul_apply]; congr 2; ring

theorem tr_iff (hY : Lin S Y) (k q : ℤ) : Y (q + k * per Y) = tr Y k f (q + k * per Y) ↔ Y q = f q := by
  rw [tr_apply, ← hY.sh_zpow]
  exact ⟨fun h => MulAction.injective _ h, fun h => by rw [h]⟩

theorem Str.tr (hY : Lin S Y) (h : Str Y f a) (k : ℤ) : Str Y (EB.tr Y k f) (a + k * per Y) := by
  refine ⟨cur_tr h.1 k, fun q h1 h2 => ?_, fun hc => h.2.2 ?_⟩
  · rw [per_tr] at h2
    have := (tr_iff (f := f) hY k (q - k * per Y)).mpr (h.2.1 _ (by omega) (by omega))
    rwa [sub_add_cancel] at this
  · refine (tr_iff (f := f) hY k (a - 1)).mp ?_
    rwa [show a - 1 + k * (per Y : ℤ) = a + k * per Y - 1 by ring]

def Big (Y : ℤ → S.E) (r : ℕ) (a : ℤ) : Prop := ∃ f, Str Y f a ∧ per f = r

theorem Big.sh (hY : Lin S Y) (h : Big Y r a) (k : ℤ) : Big Y r (a + k * per Y) := by
  obtain ⟨f, h1, h2⟩ := h; exact ⟨_, h1.tr hY k, by rw [per_tr, h2]⟩

theorem big_iff (hY : Lin S Y) : Big Y r (a + per Y) ↔ Big Y r a :=
  ⟨fun h => by have := h.sh hY (-1); rwa [show a + per Y + -1 * (per Y : ℤ) = a by ring] at this,
   fun h => by have := h.sh hY 1; rwa [one_mul] at this⟩

/-! Counting big pieces. -/
noncomputable def Kn (Y : ℤ → S.E) (r : ℕ) (a₀ x : ℤ) : ℕ := Set.ncard {t | (a₀ ≤ t ∧ t < x) ∧ Big Y r t}

theorem kn_fin (a₀ x : ℤ) : {t | (a₀ ≤ t ∧ t < x) ∧ Big Y r t}.Finite := (Set.finite_Ico a₀ x).subset (fun _ h => h.1)

theorem kn_self (a₀ : ℤ) : Kn Y r a₀ a₀ = 0 := by
  unfold Kn; rw [Set.ncard_eq_zero (kn_fin a₀ a₀)]
  ext t; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨h, _⟩; omega

theorem kn_step {a₀ x y : ℤ} (h0 : a₀ ≤ x) (h1 : x < y) (h2 : ∀ t, x < t → t < y → ¬ Big Y r t) :
    Kn Y r a₀ y = Kn Y r a₀ x + if Big Y r x then 1 else 0 := by
  split
  · rename_i hb
    have : {t | (a₀ ≤ t ∧ t < y) ∧ Big Y r t} = insert x {t | (a₀ ≤ t ∧ t < x) ∧ Big Y r t} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨h3, h4⟩
        rcases lt_trichotomy t x with c | c | c
        · exact Or.inr ⟨⟨h3.1, c⟩, h4⟩
        · exact Or.inl c
        · exact (h2 t c h3.2 h4).elim
      · rintro (rfl | ⟨h3, h4⟩)
        · exact ⟨⟨h0, h1⟩, hb⟩
        · exact ⟨⟨h3.1, by omega⟩, h4⟩
    unfold Kn; rw [this, Set.ncard_insert_of_notMem (fun h => by have := h.1.2; omega) (kn_fin a₀ x)]
  · rename_i hb
    have : {t | (a₀ ≤ t ∧ t < y) ∧ Big Y r t} = {t | (a₀ ≤ t ∧ t < x) ∧ Big Y r t} := by
      ext t; simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨h3, h4⟩
        rcases lt_trichotomy t x with c | c | c
        · exact ⟨⟨h3.1, c⟩, h4⟩
        · subst c; exact (hb h4).elim
        · exact (h2 t c h3.2 h4).elim
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3.1, by omega⟩, h4⟩
    unfold Kn; rw [this, add_zero]

theorem kn_per (hY : Lin S Y) {a₀ x : ℤ} (h0 : a₀ ≤ x) : Kn Y r a₀ (x + per Y) = Kn Y r a₀ x + Kn Y r a₀ (a₀ + per Y) := by
  have hp := hY.pos
  have : {t | (a₀ ≤ t ∧ t < x + per Y) ∧ Big Y r t} =
      (fun t => t + (per Y : ℤ)) '' {t | (a₀ ≤ t ∧ t < x) ∧ Big Y r t} ∪ {t | (a₀ ≤ t ∧ t < a₀ + per Y) ∧ Big Y r t} := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨h3, h4⟩
      by_cases c : t < a₀ + per Y
      · exact Or.inr ⟨⟨h3.1, c⟩, h4⟩
      · refine Or.inl ⟨t - per Y, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
        refine (big_iff hY).mp ?_; rwa [sub_add_cancel]
    · rintro (⟨u, ⟨h3, h4⟩, rfl⟩ | ⟨h3, h4⟩)
      · exact ⟨⟨by omega, by omega⟩, (big_iff hY).mpr h4⟩
      · exact ⟨⟨h3.1, by omega⟩, h4⟩
  unfold Kn
  rw [this, Set.ncard_union_eq ?_ ((kn_fin a₀ x).image _) (kn_fin a₀ _), Set.ncard_image_of_injective _ (add_left_injective _)]
  rw [Set.disjoint_left]; rintro _ ⟨u, ⟨h3, _⟩, rfl⟩ ⟨h4, _⟩; simp only at h4; omega

/-- The big pieces between `a₀` and `a₀ + per Y` in their order. -/
theorem kn_enum (hY : Lin S Y) {a₀ : ℤ} (h0 : Big Y r a₀) : ∀ i ≤ Kn Y r a₀ (a₀ + per Y),
    ∃ a, Big Y r a ∧ a₀ ≤ a ∧ a ≤ a₀ + per Y ∧ Kn Y r a₀ a = i := by
  have hp := hY.pos
  intro i
  induction i with
  | zero => intro _; exact ⟨a₀, h0, le_rfl, by omega, kn_self a₀⟩
  | succ i ih =>
    intro hi
    obtain ⟨a, h1, h2, h3, h4⟩ := ih (by omega)
    have h5 : a < a₀ + per Y := by
      rcases lt_or_eq_of_le h3 with c | c
      · exact c
      · rw [← c] at hi; omega
    obtain ⟨t, ⟨k1, k2⟩, hm⟩ := Int.exists_least_of_bdd (P := fun t => a < t ∧ Big Y r t) ⟨a, fun t ht => ht.1.le⟩
      ⟨a₀ + per Y, h5, (big_iff hY).mpr h0⟩
    refine ⟨t, k2, by omega, hm _ ⟨h5, (big_iff hY).mpr h0⟩, ?_⟩
    rw [kn_step h2 k1 (fun u h6 h7 h8 => by have := hm u ⟨h6, h8⟩; omega), if_pos h1, h4]

end EB
