import InfiniteBurnside.Even.Equi

/-! Where a path leaves a line. Runs of a line on a path. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- `z` is not an end of the line `X`. -/
def Off (X : ℤ → S.E) (z : Obj S) : Prop := Adm (.nd X) z ∧ Adm (.nd (rvl X)) z

theorem Off.rvl {X : ℤ → S.E} {z : Obj S} (h : Off X z) : Off (rvl X) z := ⟨h.2, by rw [rvl_rvl]; exact h.1⟩

/-- The path from the negative end of `X` to `z`. It starts with `X`. -/
noncomputable def pth (X : ℤ → S.E) (z : Obj S) : ℤ → Option S.E := T (.nd (rvl X)) z

/-- `X` is left at the index `L`. -/
def Lvs (X : ℤ → S.E) (z : Obj S) (L : ℤ) : Prop :=
  (∀ q < L, pth X z q = some (X q)) ∧ pth X z L ≠ some (X L)

theorem Lvs.uniq {X : ℤ → S.E} {z : Obj S} {L L' : ℤ} (h : Lvs X z L) (h' : Lvs X z L') : L = L' := by
  rcases lt_trichotomy L L' with c | c | c
  · exact absurd (h'.1 L c) h.2
  · exact c
  · exact absurd (h.1 L' c) h'.2

theorem T_none (R : Rules S n) {u : Obj S} (hu : u.ok) (a : G) : ∃ q₀ : ℤ, ∀ q ≥ q₀, T u (.pt a) q = none := by
  obtain ⟨s, hs⟩ := T_rev R (u := .pt a) (v := u) trivial hu (by cases u <;> trivial)
  refine ⟨s + 1, fun q hq => ?_⟩
  rw [hs, T_pt_neg R a hu (by omega)]; rfl

theorem lvs_exists (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (h : Off X z) :
    ∃ L, Lvs X z L := by
  obtain ⟨L₀, h0⟩ := T_head R (f := rvl X) (v := z) hX.rvl hz h.2
  rw [rvl_rvl] at h0
  have h1 : ∃ q, pth X z q ≠ some (X q) := by
    by_contra hc; push_neg at hc
    cases z with
    | pt a =>
      obtain ⟨q₀, hq⟩ := T_none R (u := .nd (rvl X)) hX.rvl a
      have := hc q₀; unfold pth at this; rw [hq q₀ le_rfl] at this; cases this
    | nd g =>
      have hg : Lin S g := hz
      obtain ⟨q₀, c, hq⟩ := T_tail R (u := .nd (rvl X)) hX.rvl hg h.2
      apply h.1
      have : X = shf g c := by
        refine R.contact hX (hg.shf c) (a := q₀) (b := q₀ + (7 * per X + per g)) (fun q h1 _ => ?_) (by rw [per_shf]; omega)
        have e1 := hc q; unfold pth at e1; rw [hq q h1] at e1; exact (Option.some.inj e1).symm
      exact ⟨c, fun q => by rw [this]; rfl⟩
  obtain ⟨L, hL, hmin⟩ := Int.exists_least_of_bdd (P := fun q => pth X z q ≠ some (X q))
    ⟨L₀, fun q hq => by by_contra hc; exact hq (h0 q (by omega))⟩ h1
  exact ⟨L, fun q hq => by by_contra hc; have := hmin q hc; omega, hL⟩

open Classical in
noncomputable def Lv (X : ℤ → S.E) (z : Obj S) : ℤ := if h : ∃ L, Lvs X z L then h.choose else 0

theorem Lv_spec (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (h : Off X z) : Lvs X z (Lv X z) := by
  have := lvs_exists R hX hz h
  unfold Lv; rw [dif_pos this]; exact this.choose_spec

theorem Lvs.eq {X : ℤ → S.E} {z : Obj S} {L : ℤ} (h : Lvs X z L) : Lv X z = L := by
  have : ∃ L, Lvs X z L := ⟨L, h⟩
  unfold Lv; rw [dif_pos this]; exact this.choose_spec.uniq h

theorem le_Lv (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (h : Off X z) {L : ℤ}
    (h1 : ∀ q < L, pth X z q = some (X q)) : L ≤ Lv X z := by
  by_contra hc
  exact (Lv_spec R hX hz h).2 (h1 _ (by omega))

/-- The path from `z` to the positive end of `X` runs on `X` from the index `Rv X z` on. -/
noncomputable def Rv (X : ℤ → S.E) (z : Obj S) : ℤ := - Lv (rvl X) z

theorem Rv_spec (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (h : Off X z) :
    ∃ c, (∀ q, Rv X z ≤ q + c → T z (.nd X) q = some (X (q + c))) ∧
      T z (.nd X) (Rv X z - 1 - c) ≠ some (X (Rv X z - 1)) := by
  obtain ⟨s, hs⟩ := T_rev R (u := .nd X) (v := z) hX hz h.1
  have h1 := Lv_spec R hX.rvl hz h.rvl
  unfold Lvs pth at h1; rw [rvl_rvl] at h1
  refine ⟨-1 - s, fun q hq => ?_, fun hc => h1.2 ?_⟩
  · unfold Rv at hq
    rw [hs, h1.1 _ (by omega), Option.map_some, rvl_apply, S.inv_inv]; congr 2; ring
  · rw [hs] at hc; unfold Rv at hc
    rw [show s - (-Lv (rvl X) z - 1 - (-1 - s)) = Lv (rvl X) z by ring] at hc
    have := congrArg (Option.map S.inv) hc
    rw [Option.map_map, show S.inv ∘ S.inv = id from funext S.inv_inv, Option.map_id, id, Option.map_some] at this
    rw [this, rvl_apply]; congr 3; ring

theorem Rv_le (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (h : Off X z) {x c : ℤ}
    (h1 : ∀ q ≥ x, T z (.nd X) q = some (X (q + c))) : Rv X z ≤ x + c := by
  obtain ⟨c₀, h2, h3⟩ := Rv_spec R hX hz h
  have e : c = c₀ := by
    have := R.noshift hX (c := c - c₀) (x := max x (Rv X z - c₀) + c₀) (fun q hq _ => by
      have a1 := h1 (q - c₀) (by omega)
      rw [h2 _ (by omega)] at a1
      have := Option.some.inj a1
      rw [show q - c₀ + c₀ = q by ring] at this; rw [this]; congr 1; ring)
    omega
  subst e
  by_contra hc
  exact h3 (by rw [h1 _ (by omega)]; congr 2; ring)

/-- If `v` is far behind `u` along `X`, the path from `u` to `v` runs on `X` in between. -/
theorem run_of (R : Rules S n) {X : ℤ → S.E} {u v : Obj S} (hX : Lin S X) (hu : u.ok) (hv : v.ok) (a : Adm u v)
    (ou : Off X u) (ov : Off X v) (h : 7 * per X ≤ Lv X v - Rv X u) :
    ∃ c, (∀ q, Rv X u ≤ q + c → q + c < Lv X v → T u v q = some (X (q + c))) ∧
      (∀ q, q + c < Lv X v → T u v q = T u (.nd X) q) ∧ (∀ q, Rv X u ≤ q + c → T u v q = pth X v (q + c)) := by
  obtain ⟨c, h1, _⟩ := Rv_spec R hX hu ou
  have h2 := (Lv_spec R hX hv ov).1
  have h3 := T_ex R (u := u) (v := .nd X) (u' := .nd (rvl X)) (v' := v) hu hX hX.rvl hv ou.1.symm ov.2 a (hX.shf c)
    (x := Rv X u - c) (c := c) (m := (Lv X v - Rv X u).toNat) (by rw [per_shf]; omega)
    (fun q hq hq' => h1 q (by omega)) (fun q hq hq' => h2 (q + c) (by omega))
  refine ⟨c, fun q hq hq' => ?_, fun q hq => h3.1 q (by omega), fun q hq => h3.2 q (by omega)⟩
  rw [h3.1 q (by omega)]; exact h1 q hq

theorem run_sub (R : Rules S n) {X : ℤ → S.E} {u v : Obj S} (hX : Lin S X) (hu : u.ok) (hv : v.ok) (a : Adm u v)
    (ou : Off X u) (ov : Off X v) {x y c : ℤ} (hm : x + 7 * per X ≤ y) (h : ∀ q, x ≤ q → q < y → T u v q = some (X (q + c))) :
    Rv X u ≤ x + c ∧ y + c ≤ Lv X v := by
  constructor
  · refine Rv_le R hX hu ou (fun q hq => ?_)
    have := (T_ex R (u := u) (v := v) (u' := .nd (rvl X)) (v' := .nd X) hu hv hX.rvl hX a (adm_rev R hX) ou.1.symm (hX.shf c)
      (x := x) (c := c) (m := (y - x).toNat) (by rw [per_shf]; omega) (fun q hq hq' => h q hq (by omega))
      (fun q hq hq' => T_line R hX _)).2 q hq
    rw [this, T_line R hX]
  · refine le_Lv R hX hv ov (fun q hq => ?_)
    have := (T_ex R (u := .nd (rvl X)) (v := .nd X) (u' := u) (v' := v) hX.rvl hX hu hv (adm_rev R hX) a ov.2 hX
      (x := x + c) (c := -c) (m := (y - x).toNat) (by omega) (fun q hq hq' => T_line R hX _)
      (fun q hq hq' => by simp only; rw [h _ (by omega) (by omega)]; congr 2; ring)).1 q (by omega)
    unfold pth; rw [this, T_line R hX]

/-- The two places where `z` leaves `X` are close to each other. -/
theorem LR (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (h : Off X z) :
    Lv X z - Rv X z < 7 * per X ∧ Rv X z - Lv X z ≤ 4 * per X + 1 := by
  have h2 := Lv_spec R hX hz h
  constructor
  · by_contra hc
    obtain ⟨c, h1, _⟩ := Rv_spec R hX hz h
    have b1 : On (T z (.nd X)) (shf X c) (Rv X z - c) (Rv X z - c + (7 * per X : ℕ)) := fun q hq _ => h1 q (by omega)
    have b2 : On (fun q => T (.nd (rvl X)) z (q + c)) (shf X c) (Rv X z - c) (Rv X z - c + (7 * per X : ℕ)) :=
      fun q hq hq' => h2.1 (q + c) (by push_cast at *; omega)
    cases z with
    | pt a =>
      have := (T_ex R (u := .pt a) (v := .nd X) (u' := .nd (rvl X)) (v' := .pt a) trivial hX hX.rvl trivial trivial trivial trivial (hX.shf c)
        (by rw [per_shf]) b1 b2).1 (Rv X (.pt a) - c) (by have := hX.pos; push_cast; omega)
      rw [T_pt, S.path_self, h1 _ (by omega)] at this
      unfold gz at this; split at this <;> simp at this
    | nd g =>
      exact T_noret R (f := g) (f' := g) (v := .nd X) (u' := .nd (rvl X)) hz hX hX.rvl hz h.1.symm h.2
        (fun h' => h' ⟨0, fun q => by rw [add_zero]⟩) (hX.shf c) (by rw [per_shf]) b1 b2
  · rcases T_cut R (u := .nd (rvl X)) (v := .nd X) (w := z) hX.rvl hX hz (adm_rev R hX) h.2 h.1.symm hX (x := Lv X z + 1 - 4 * per X) (d := Lv X z + 1) (l := Lv X z + 1 + 4 * per X)
      (m := 15 * per X) le_rfl (by push_cast; omega) (fun q _ _ => T_line R hX q) with h3 | ⟨s, h3⟩
    · exact absurd (by have := h3 (Lv X z) (by omega); rwa [T_line R hX] at this) h2.2
    · have := Rv_le R hX hz h (x := Lv X z + 1 + 4 * per X + s) (c := -s) (fun q hq => by
        have := h3 (q - s) (by omega)
        rw [show q - s + s = q by ring, T_line R hX] at this; rw [this]; congr 2)
      push_cast at this; omega

/-- `f` and `g` are the same line. -/
def SL (f g : ℤ → S.E) : Prop := ∃ c : ℤ, g = shf f c ∨ g = shf (rvl f) c

theorem SL.symm {f g : ℤ → S.E} (h : SL f g) : SL g f := by
  obtain ⟨c, rfl | rfl⟩ := h
  · exact ⟨-c, Or.inl (by funext q; simp only [shf_apply]; congr 1; ring)⟩
  · refine ⟨c, Or.inr ?_⟩
    funext q; simp only [shf_apply, rvl_apply, S.inv_inv]; congr 1; ring

theorem SL.rvl_right {f g : ℤ → S.E} (h : SL f (rvl g)) : SL f g := by
  obtain ⟨c, h | h⟩ := h
  · refine ⟨-c, Or.inr ?_⟩
    have := congrArg rvl h; rw [rvl_rvl] at this; rw [this]
    funext q; simp only [shf_apply, rvl_apply]; congr 2; ring
  · refine ⟨-c, Or.inl ?_⟩
    have := congrArg rvl h; rw [rvl_rvl] at this; rw [this]
    funext q; simp only [shf_apply, rvl_apply, S.inv_inv]; congr 1; ring

theorem SL.shf (f : ℤ → S.E) (c : ℤ) : SL f (shf f c) := ⟨c, Or.inl rfl⟩
theorem SL.rvl (f : ℤ → S.E) : SL f (rvl f) := ⟨0, Or.inr (by funext q; simp only [shf_apply, add_zero])⟩
theorem SL.refl (f : ℤ → S.E) : SL f f := ⟨0, Or.inl (by funext q; simp only [shf_apply, add_zero])⟩
theorem SL.trans {f g h : ℤ → S.E} (h1 : SL f g) (h2 : SL g h) : SL f h := by
  obtain ⟨c, h1⟩ := h1
  obtain ⟨c', rfl | rfl⟩ := h2
  · obtain rfl | rfl := h1
    · exact ⟨c' + c, Or.inl (by funext q; simp only [shf_apply]; congr 1; ring)⟩
    · exact ⟨c' + c, Or.inr (by funext q; simp only [shf_apply]; congr 1; ring)⟩
  · obtain rfl | rfl := h1
    · exact ⟨c' - c, Or.inr (by funext q; simp only [shf_apply, rvl_apply]; congr 2; ring)⟩
    · exact ⟨c' - c, Or.inl (by funext q; simp only [shf_apply, rvl_apply, S.inv_inv]; congr 1; ring)⟩

theorem off_nd {X U : ℤ → S.E} (h : ¬ SL X U) : Off X (.nd U) := by
  constructor
  · rintro ⟨c, hc⟩
    exact h (SL.symm ⟨c, Or.inl (funext hc)⟩)
  · rintro ⟨c, hc⟩
    refine h (SL.symm ?_)
    have h1 : rvl X = EB.shf U c := funext hc
    have : SL U (rvl X) := ⟨c, Or.inl h1⟩
    exact this.rvl_right

/-- Different current lines have no block in common, whatever the alignment. -/
theorem cur_ne (R : Rules S n) {f g : ℤ → S.E} (hf : Cur S f) (hg : Cur S g) (h : ¬ SL f g) {c x y : ℤ}
    (hl : x + 15 * per f ≤ y ∨ x + 15 * per g ≤ y) (h1 : ∀ q, x ≤ q → q < y → f q = g (q + c)) : False := by
  have := cur_eq R hf (hg.shf c) (a := x) (b := y) (fun q a b => h1 q a b) (by rwa [per_shf])
  exact h (SL.symm ⟨c, Or.inl this⟩)

/-- The path between the two ends of another current line contains no block of `X`. -/
theorem ends' (R : Rules S n) {X U : ℤ → S.E} (hX : Cur S X) (hU : Cur S U) (h : ¬ SL X U) :
    Lv X (.nd U) - Rv X (.nd (rvl U)) < 15 * per X := by
  have h' : ¬ SL X (rvl U) := fun hc => h hc.rvl_right
  by_contra hc
  obtain ⟨c, h1, _⟩ := run_of R hX.1 (u := .nd (rvl U)) (v := .nd U) hU.1.rvl hU.1 (adm_rev R hU.1) (off_nd h') (off_nd h) (by omega)
  refine cur_ne R hU hX (fun h' => h h'.symm) (c := c) (x := Rv X (.nd (rvl U)) - c) (y := Lv X (.nd U) - c) (Or.inr (by omega)) (fun q hq hq' => ?_)
  have := h1 q (by omega) (by omega)
  rw [T_line R hU.1] at this; exact Option.some.inj this

end EB
