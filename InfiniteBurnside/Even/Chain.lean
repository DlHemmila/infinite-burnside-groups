import InfiniteBurnside.Even.Kernel
import InfiniteBurnside.Even.Orb
import Mathlib.Data.Set.Card

/-! Cutting a tight pair at its ties. -/
namespace EB
namespace Rot
open Relation
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

/-- A tie of the pair `(a, b)`. -/
def Tie (a b X : O) : Prop := R.L X ∧ X ≠ a ∧ X ≠ b ∧ R.d X a b = N

theorem Tie.symm {a b X : O} (h : R.Tie a b X) : R.Tie b a X := ⟨h.1, h.2.2.1, h.2.1, by rw [d_comm]; exact h.2.2.2⟩

theorem tie_fin (a b : O) : {X | R.Tie a b X}.Finite :=
  (R.pf a b).subset (fun X h => ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; have := R.two_strong_lt; unfold d at *; omega⟩)

noncomputable def tc (a b : O) : ℕ := {X | R.Tie a b X}.ncard

theorem tc_comm (a b : O) : R.tc a b = R.tc b a := by
  unfold tc; congr 1; ext X; exact ⟨Tie.symm R, Tie.symm R⟩

/-- Gluing two tight pairs at a line with a distance in the right range. -/
theorem glue_tight {a b X : O} (hX : R.L X) (haX : a ≠ X) (hbX : b ≠ X) (h : τ < R.d X a b) (h' : R.d X a b ≤ N) :
    R.Tight a b ↔ R.Tight a X ∧ R.Tight X b := by
  have hN := R.energy_lt
  constructor
  · intro ht
    have one : ∀ {a b : O}, a ≠ X → b ≠ X → τ < R.d X a b → R.Tight a b → R.Tight a X := by
      intro a b haX hbX h ht Z hZ h1 h2
      by_cases c : τ < R.d Z a X
      · by_cases hb : Z = b
        · subst hb
          have := R.glue_end hX hZ hbX haX h1.symm (by rwa [d_comm])
          unfold d at c; omega
        · have := R.glue_a hX hZ h2.symm haX hbX h1.symm (Ne.symm hb) h c
          have h3 := ht Z hZ h1 hb
          unfold d at *; rw [this] at h3; exact h3
      · omega
    exact ⟨one haX hbX h ht, (one hbX haX (by rwa [d_comm]) ht.symm).symm⟩
  · rintro ⟨h1, h2⟩ Z hZ h3 h4
    by_cases hZX : Z = X
    · subst hZX; exact h'
    by_cases c1 : τ < R.d Z a X
    · have := R.glue_a hX hZ (Ne.symm hZX) haX hbX h3.symm h4.symm h c1
      have h5 := h1 Z hZ h3 hZX
      unfold d at *; rw [this]; exact h5
    by_cases c2 : τ < R.d Z X b
    · have := R.glue_b hX hZ (Ne.symm hZX) haX hbX h3.symm h4.symm h c2
      have h5 := h2 Z hZ hZX h4
      unfold d at *; rw [this]; exact h5
    have := R.glue_c hX hZ (Ne.symm hZX) haX hbX h3.symm h4.symm h (by omega) (by omega)
    omega

/-- The ties of the first half. -/
theorem tie_left {a b X : O} (hX : R.L X) (haX : a ≠ X) (hbX : b ≠ X) (h : τ < R.d X a b) {Z : O} (hZ : R.Tie a X Z) :
    R.Tie a b Z ∧ R.p Z b = R.p Z X := by
  have hN := R.two_strong_lt
  obtain ⟨h1, h2, h3, h4⟩ := hZ
  have hb : Z ≠ b := by
    rintro rfl
    have := R.glue_end hX h1 hbX haX h2.symm (by rwa [d_comm])
    unfold d at h4; omega
  have := R.glue_a hX h1 h3.symm haX hbX h2.symm hb.symm h (by omega)
  exact ⟨⟨h1, h2, hb, by unfold d at *; rw [this]; exact h4⟩, this⟩

theorem tc_lt {a b X : O} (h : R.Tie a b X) : R.tc a X < R.tc a b ∧ R.tc X b < R.tc a b := by
  have hN := R.two_strong_lt
  have one : ∀ {a b X : O}, R.Tie a b X → R.tc a X < R.tc a b := by
    intro a b X h
    refine Set.ncard_lt_ncard ⟨fun Z hZ => (R.tie_left h.1 h.2.1.symm h.2.2.1.symm (by rw [h.2.2.2]; omega) hZ).1, fun hc => ?_⟩ (R.tie_fin a b)
    exact (hc h).2.2.1 rfl
  refine ⟨one h, ?_⟩
  rw [R.tc_comm X b, R.tc_comm a b]; exact one (h.symm)

open Classical in
/-- The point on the circle of `X` that belongs to `v`. -/
def cp (X v : O) : Set O := {z | R.L X ∧ z ≠ X ∧ (2 * N : ℤ) ∣ R.p X z - R.p X v}

theorem cp_congr {X v v' : O} (h : (2 * N : ℤ) ∣ R.p X v - R.p X v') : R.cp X v = R.cp X v' := by
  ext z; unfold cp; simp only [Set.mem_setOf_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h' => ?_, fun h' => ?_⟩)
  · have := dvd_add h' h; rwa [sub_add_sub_cancel] at this
  · have := dvd_sub h' h; rwa [sub_sub_sub_cancel_right] at this

theorem cp_smul (g : G) {X v : O} (hv : v ≠ X) : (fun z => g • z) '' R.cp X v = R.cp (g • X) (g • v) := by
  have key : ∀ (g : G) {X v z : O}, v ≠ X → z ∈ R.cp X v → g • z ∈ R.cp (g • X) (g • v) := by
    rintro g X v z hv ⟨h1, h2, h3⟩
    refine ⟨R.L_smul g X h1, fun h => h2 (smul_left_cancel g h), ?_⟩
    obtain ⟨ε, k, hε, h⟩ := R.eqv g X h1
    rw [h z h2, h v hv]
    have : ε * R.p X z + lap * k - (ε * R.p X v + lap * k) = ε * (R.p X z - R.p X v) := by ring
    rw [this]; exact Dvd.dvd.mul_left h3 ε
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩; exact key g hv hy
  · intro hz
    have := key g⁻¹ (fun h => hv (smul_left_cancel g h)) hz
    rw [inv_smul_smul, inv_smul_smul] at this
    exact ⟨_, this, smul_inv_smul g z⟩

/-! The recursion -/
variable {E : Type} (jt : O → O → List E) (crs : O → Set O → Set O → E)

open Classical in
/-- The path along the chain of ties. -/
noncomputable def rr (u v : O) : List E :=
  if h : ∃ X, R.Tie u v X ∧ R.tc u X < R.tc u v ∧ R.tc X v < R.tc u v then
    rr u h.choose ++ crs h.choose (R.cp h.choose u) (R.cp h.choose v) :: rr h.choose v
  else jt u v
termination_by R.tc u v
decreasing_by
  · exact h.choose_spec.2.1
  · exact h.choose_spec.2.2

theorem rr_none {u v : O} (h : ∀ X, ¬ R.Tie u v X) : R.rr jt crs u v = jt u v := by
  rw [rr, dif_neg (fun ⟨X, hX, _⟩ => h X hX)]

/-- The chain can be cut at any tie. -/
theorem rr_split {u v X : O} (ht : R.Tight u v) (hX : R.Tie u v X) :
    R.rr jt crs u v = R.rr jt crs u X ++ crs X (R.cp X u) (R.cp X v) :: R.rr jt crs X v := by
  have hN := R.energy_lt
  induction hm : R.tc u v using Nat.strong_induction_on generalizing u v X with
  | _ m ih =>
  have ex : ∃ X, R.Tie u v X ∧ R.tc u X < R.tc u v ∧ R.tc X v < R.tc u v := ⟨X, hX, R.tc_lt hX⟩
  have h1 := ex.choose_spec.1
  rw [rr, dif_pos ex]
  set Y := ex.choose with hY
  by_cases hXY : Y = X
  · rw [hXY]
  -- two different ties are ordered
  have one : ∀ {X Y : O}, R.Tie u v X → R.Tie u v Y → Y ≠ X → R.Bef u v Y X →
      R.rr jt crs u Y ++ crs Y (R.cp Y u) (R.cp Y v) :: R.rr jt crs Y v =
      R.rr jt crs u X ++ crs X (R.cp X u) (R.cp X v) :: R.rr jt crs X v := by
    intro X Y hX hY hne hb
    have t1 := (R.glue_tight hX.1 hX.2.1.symm hX.2.2.1.symm (by rw [hX.2.2.2]; omega) (le_of_eq hX.2.2.2)).mp ht
    have t2 := (R.glue_tight hY.1 hY.2.1.symm hY.2.2.1.symm (by rw [hY.2.2.2]; omega) (le_of_eq hY.2.2.2)).mp ht
    have tX : R.Tie Y v X := ⟨hX.1, hne.symm, hX.2.2.1, by have := hX.2.2.2; unfold d at *; rw [hb.2]; exact this⟩
    have tY : R.Tie u X Y := ⟨hY.1, hY.2.1, hne, by have := hY.2.2.2; unfold d at *; rw [hb.1]; exact this⟩
    rw [ih _ (by rw [← hm]; exact (R.tc_lt hY).2) t2.2 tX rfl, ih _ (by rw [← hm]; exact (R.tc_lt hX).1) t1.1 tY rfl,
      R.cp_congr (X := X) (v := Y) (v' := u) (by rw [hb.2, sub_self]; exact dvd_zero _),
      R.cp_congr (X := Y) (v := X) (v' := v) (by rw [hb.1, sub_self]; exact dvd_zero _)]
    simp
  rcases R.order h1.1 hX.1 hXY h1.2.1.symm h1.2.2.1.symm hX.2.1.symm hX.2.2.1.symm (by rw [h1.2.2.2]; omega) (by rw [hX.2.2.2]; omega) with hb | hb
  · exact one hX h1 hXY hb
  · exact (one h1 hX (Ne.symm hXY) hb).symm

variable [MulAction G E] (hjt : ∀ (g : G) u v, jt (g • u) (g • v) = (jt u v).map (fun e => g • e))
  (hcrs : ∀ (g : G) X u v, u ≠ X → v ≠ X → g • crs X (R.cp X u) (R.cp X v) = crs (g • X) (R.cp (g • X) (g • u)) (R.cp (g • X) (g • v)))

theorem Tie.smul {u v X : O} (h : R.Tie u v X) (g : G) : R.Tie (g • u) (g • v) (g • X) :=
  ⟨R.L_smul g X h.1, fun h' => h.2.1 (smul_left_cancel g h'), fun h' => h.2.2.1 (smul_left_cancel g h'),
    by rw [R.d_smul g h.1 h.2.1.symm h.2.2.1.symm]; exact h.2.2.2⟩

include hjt hcrs in
theorem rr_smul {u v : O} (ht : R.Tight u v) (g : G) :
    R.rr jt crs (g • u) (g • v) = (R.rr jt crs u v).map (fun e => g • e) := by
  have hN := R.two_strong_lt
  induction hm : R.tc u v using Nat.strong_induction_on generalizing u v with
  | _ m ih =>
  by_cases h : ∃ X, R.Tie u v X
  · obtain ⟨X, hX⟩ := h
    have t1 := (R.glue_tight hX.1 hX.2.1.symm hX.2.2.1.symm (by rw [hX.2.2.2]; omega) (le_of_eq hX.2.2.2)).mp ht
    rw [R.rr_split jt crs (ht.smul R g) (hX.smul R g), R.rr_split jt crs ht hX, List.map_append, List.map_cons,
      ih _ (by rw [← hm]; exact (R.tc_lt hX).1) t1.1 rfl, ih _ (by rw [← hm]; exact (R.tc_lt hX).2) t1.2 rfl,
      hcrs g X u v hX.2.1.symm hX.2.2.1.symm]
  · push_neg at h
    rw [R.rr_none jt crs h, R.rr_none jt crs, hjt]
    intro X hX
    have := hX.smul R g⁻¹
    rw [inv_smul_smul, inv_smul_smul] at this; exact h _ this

/-- Rotation about a line does not change the orbits of the edges. -/
theorem rr_H {X v : O} (hX : R.L X) (ht : R.Tight X v) {r : G} (hr : r ∈ R.H X)
    (hs : ∀ (g : G) {u v : O}, R.Tight u v → R.rr jt crs (g • u) (g • v) = (R.rr jt crs u v).map (fun e => g • e)) :
    R.rr jt crs X (r • v) = (R.rr jt crs X v).map (fun e => r • e) := by
  have := hs r ht; rwa [R.H_fix hX hr] at this

theorem map_mk {D : Subgroup G} {r : G} (hr : r ∈ D) (l : List E) : (l.map (fun e => r • e)).map (Orb.mk D) = l.map (Orb.mk D) := by
  rw [List.map_map]; exact List.map_congr_left (fun e _ => Orb.smul D hr e)

include hjt hcrs in
/-- The images in the quotient do not depend on the choice of the tight pair. -/
theorem rr_indep {o b : O} {δ : G} (hδ : δ ∈ R.D) (h1 : R.Tight o b) (h2 : R.Tight o (δ • b)) :
    (R.rr jt crs o (δ • b)).map (Orb.mk R.D) = (R.rr jt crs o b).map (Orb.mk R.D) := by
  have hN := R.two_strong_lt
  have H := R.flips hδ h1 h2
  have hs : ∀ (g : G) {u v : O}, R.Tight u v → R.rr jt crs (g • u) (g • v) = (R.rr jt crs u v).map (fun e => g • e) :=
    fun g _ _ ht => R.rr_smul jt crs hjt hcrs ht g
  clear h1 h2 hδ
  generalize δ • b = b' at H ⊢
  induction H with
  | refl => rfl
  | @tail c c' _ h ih =>
    obtain ⟨ht, X, r, hX, hr, rfl, h⟩ := h
    rw [← ih]
    rcases h with rfl | ⟨h3, h4, h5, h6⟩
    · rw [R.rr_H jt crs hX ht hr hs, map_mk (R.H_le_D hX hr)]
    · have tX : R.Tie o c X := ⟨hX, h3, h4, h5⟩
      have ne := R.ne_smul hX h4.symm hr
      have tX' : R.Tie o (r • c) X := ⟨hX, h3, ne.symm, h6⟩
      have t1 := (R.glue_tight hX h3.symm h4.symm (by omega) (le_of_eq h5)).mp ht
      have t2 : R.Tight X (r • c) := by have := t1.2.smul R r; rwa [R.H_fix hX hr] at this
      have ht' := (R.glue_tight hX h3.symm ne (by omega) (le_of_eq h6)).mpr ⟨t1.1, t2⟩
      rw [R.rr_split jt crs ht' tX', R.rr_split jt crs ht tX, List.map_append, List.map_append, List.map_cons, List.map_cons,
        R.rr_H jt crs hX t1.2 hr hs, map_mk (R.H_le_D hX hr)]
      obtain ⟨k, _, hk⟩ := R.p_H hX hr
      rw [R.cp_congr (X := X) (v := r • c) (v' := c) ⟨k, by rw [hk c h4.symm]; ring⟩]

omit [MulAction G E] in
/-- Reversal -/
theorem rr_rev (inv : E → E) (h1 : ∀ u v, jt v u = ((jt u v).map inv).reverse) (h2 : ∀ X A B, inv (crs X A B) = crs X B A)
    {u v : O} (ht : R.Tight u v) : R.rr jt crs v u = ((R.rr jt crs u v).map inv).reverse := by
  have hN := R.two_strong_lt
  induction hm : R.tc u v using Nat.strong_induction_on generalizing u v with
  | _ m ih =>
  by_cases h : ∃ X, R.Tie u v X
  · obtain ⟨X, hX⟩ := h
    have t1 := (R.glue_tight hX.1 hX.2.1.symm hX.2.2.1.symm (by rw [hX.2.2.2]; omega) (le_of_eq hX.2.2.2)).mp ht
    rw [R.rr_split jt crs ht.symm (hX.symm), R.rr_split jt crs ht hX,
      ih _ (by rw [← hm]; exact (R.tc_lt hX).1) t1.1 rfl, ih _ (by rw [← hm]; exact (R.tc_lt hX).2) t1.2 rfl]
    simp [h2]
  · push_neg at h
    rw [R.rr_none jt crs h, R.rr_none jt crs (fun X hX => h X (hX.symm)), h1]

end Rot
end EB
