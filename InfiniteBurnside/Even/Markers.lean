import InfiniteBurnside.Even.After

/-! Later lines and the pieces of current lines on them. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- `Y` runs on the current line `Z` for `N` laps of `Z`, from the place `e` on. -/
def Mk (Y : ℤ → S.E) (N : ℕ) (Z : ℤ → S.E) (e : ℤ) : Prop :=
  Cur S Z ∧ ∀ q, e ≤ q → q < e + N * per Z → Y q = Z q

/-- A line that is not current. -/
def Ltr (Y : ℤ → S.E) : Prop := Lin S Y ∧ ¬ Cur S Y

theorem Cur.of_shf {f : ℤ → S.E} {c : ℤ} (h : Cur S (EB.shf f c)) : Cur S f := by
  have := h.shf (-c)
  rwa [show EB.shf (EB.shf f c) (-c) = f by funext q; simp only [shf_apply]; congr 1; ring] at this

theorem Cur.of_rvl {f : ℤ → S.E} (h : Cur S (EB.rvl f)) : Cur S f := by have := h.rvl; rwa [rvl_rvl] at this

theorem Ltr.shf {Y : ℤ → S.E} (h : Ltr Y) (c : ℤ) : Ltr (EB.shf Y c) := ⟨h.1.shf c, fun h' => h.2 h'.of_shf⟩
theorem Ltr.rvl {Y : ℤ → S.E} (h : Ltr Y) : Ltr (EB.rvl Y) := ⟨h.1.rvl, fun h' => h.2 h'.of_rvl⟩

theorem Cur.of_smul {f : ℤ → S.E} {g : G} (h : Cur S (g • f)) : Cur S f := by
  have := h.smul g⁻¹; rwa [inv_smul_smul] at this
theorem Ltr.smul {Y : ℤ → S.E} (h : Ltr Y) (g : G) : Ltr (g • Y) := ⟨h.1.smul g, fun h' => h.2 h'.of_smul⟩

/-- A piece of a later line on a current line is short. -/
theorem Ltr.short (R : Rules S n) {Y Z : ℤ → S.E} (hY : Ltr Y) (hZ : Cur S Z) {x y : ℤ} (h : ∀ q, x ≤ q → q < y → Y q = Z q) :
    y - x < 7 * per Z + per Y := by
  by_contra hc
  have := R.contact hZ.1 hY.1 (a := x) (b := y) (fun q h1 h2 => (h q h1 h2).symm) (by omega)
  subst this; exact hY.2 hZ

theorem Mk.bound (R : Rules S n) {Y Z : ℤ → S.E} {N : ℕ} {e : ℤ} (hY : Ltr Y) (h : Mk Y N Z e) :
    (N : ℤ) * per Z < 7 * per Z + per Y := by
  have := hY.short R h.1 h.2; omega

theorem Mk.mono {Y Z : ℤ → S.E} {N M : ℕ} {e : ℤ} (h : Mk Y N Z e) (hM : M ≤ N) : Mk Y M Z e := by
  refine ⟨h.1, fun q h1 h2 => h.2 q h1 ?_⟩
  have : (M : ℤ) * per Z ≤ N * per Z := by have := Nat.mul_le_mul_right (per Z) hM; exact_mod_cast this
  omega

/-- The translate of a marker by `k` laps. -/
theorem Mk.shift {Y Z : ℤ → S.E} {N : ℕ} {e : ℤ} (hY : Lin S Y) (h : Mk Y N Z e) (k : ℤ) :
    ∃ Z', per Z' = per Z ∧ Mk Y N Z' (e + k * per Y) := by
  have hp : per (EB.shf ((sh Y ^ k) • Z) (-(k * per Y))) = per Z := by rw [per_shf, per_smul]
  refine ⟨EB.shf ((sh Y ^ k) • Z) (-(k * per Y)), hp, (h.1.smul _).shf _, fun q h1 h2 => ?_⟩
  rw [hp] at h2
  simp only [shf_apply, Pi.smul_apply]
  rw [← h.2 (q + -(k * per Y)) (by omega) (by omega), hY.sh_zpow]; congr 1; ring

theorem Mk.shf {Y Z : ℤ → S.E} {N : ℕ} {e : ℤ} (h : Mk Y N Z e) (c : ℤ) : Mk (EB.shf Y c) N (EB.shf Z c) (e - c) := by
  refine ⟨h.1.shf c, fun q h1 h2 => ?_⟩
  rw [per_shf] at h2; exact h.2 (q + c) (by omega) (by omega)

theorem Mk.rvl {Y Z : ℤ → S.E} {N : ℕ} {e : ℤ} (h : Mk Y N Z e) : Mk (EB.rvl Y) N (EB.rvl Z) (-e - N * per Z) := by
  refine ⟨h.1.rvl, fun q h1 h2 => ?_⟩
  rw [per_rvl] at h2
  simp only [rvl_apply]; rw [h.2 _ (by omega) (by omega)]

/-- `Y` carries a piece of `N` laps of a current line. -/
def Has (Y : ℤ → S.E) (N : ℕ) : Prop := ∃ Z e, Mk Y N Z e

theorem Has.shf {Y : ℤ → S.E} {N : ℕ} (h : Has Y N) (c : ℤ) : Has (EB.shf Y c) N := by
  obtain ⟨Z, e, h⟩ := h; exact ⟨_, _, h.shf c⟩
theorem Has.of_shf {Y : ℤ → S.E} {N : ℕ} {c : ℤ} (h : Has (EB.shf Y c) N) : Has Y N := by
  have := h.shf (-c)
  rwa [show EB.shf (EB.shf Y c) (-c) = Y by funext q; simp only [shf_apply]; congr 1; ring] at this
theorem Has.rvl {Y : ℤ → S.E} {N : ℕ} (h : Has Y N) : Has (EB.rvl Y) N := by
  obtain ⟨Z, e, h⟩ := h; exact ⟨_, _, h.rvl⟩
theorem Has.of_rvl {Y : ℤ → S.E} {N : ℕ} (h : Has (EB.rvl Y) N) : Has Y N := by
  have := h.rvl; rwa [rvl_rvl] at this

theorem Ltr.has (R : Rules S n) {Y : ℤ → S.E} (hY : Ltr Y) : Has Y 15 := by
  obtain ⟨g, c, h1, _, h2⟩ := exists_cur R hY.1
  exact ⟨g, c, h1, fun q a b => (h2 q a (by push_cast at b; exact b)).symm⟩

/-- A piece of `Y` on a current line that contains a whole marker is shorter than a lap and seven short laps. -/
theorem own (R : Rules S n) {Y Z V : ℤ → S.E} {N : ℕ} {e x y : ℤ} (hY : Ltr Y) (h : Mk Y N Z e) (hN : 15 ≤ N) (hV : Cur S V)
    (h1 : ∀ q, x ≤ q → q < y → Y q = V q) (h2 : x ≤ e) (h3 : e + 15 * per Z ≤ y) : y - x < 7 * per Z + per Y := by
  have : Z = V := cur_eq R h.1 hV (a := e) (b := e + 15 * per Z) (fun q a b => by
    have : (15 : ℤ) * per Z ≤ N * per Z := by have := Nat.mul_le_mul_right (per Z) hN; push_cast at this; exact_mod_cast this
    rw [← h.2 q a (by omega), h1 q (by omega) (by omega)]) (by omega)
  subst this; exact hY.short R hV h1

/-- On a finite window a path between objects is a path between points. -/
theorem fin_apx (R : Rules S n) {u z : Obj S} (hu : u.ok) (hz : z.ok) (a : Adm u z) (N M : ℤ) :
    ∃ (b d : G) (o : ℤ), ∀ q, N ≤ q → q ≤ M → T (S := S) (.pt b) (.pt d) (q + o) = T u z q := by
  obtain ⟨K, hK⟩ := T_apx R hu hz a N M
  exact ⟨ap u K, ap z K, off u K, fun q h1 h2 => by rw [T_pt]; exact hK K le_rfl K le_rfl q h1 h2⟩

/-- After `X` has been left, the path contains no block of `X`. -/
theorem not_SL (R : Rules S n) {X V : ℤ → S.E} {z : Obj S} (hX : Cur S X) (hz : z.ok) (o : Off X z) (hV : Cur S V)
    {x : ℤ} (hx : Lv X z < x) (h : On (pth X z) V x (x + 7 * per V)) : ¬ SL X V := by
  intro hs
  have hL := Lv_spec R hX.1 hz o
  have hp := hX.1.pos
  have ep : per V = per X := by
    obtain ⟨c, h | h⟩ := hs
    · rw [h, per_shf]
    · rw [h, per_shf, per_rvl]
  -- cut the target to a point, so that the start is the only end involved
  obtain ⟨c, h1 | h1⟩ := hs
  · have := T_btw R (u := .nd (rvl X)) (v := z) hX.1.rvl hz o.2 hX.1 (x := Lv X z - 7 * per X) (x' := x + c) (c := -c)
      (m := 7 * per X) (m' := 7 * per X) le_rfl le_rfl (fun q hq hq' => hL.1 q (by push_cast at hq'; omega))
      (fun q hq hq' => by
        push_cast at hq'
        have := h (q - c) (by omega) (by omega)
        unfold pth at this; simp only; rw [show q + -c = q - c by ring, this, h1]; simp only [shf_apply]; congr 2; ring)
    have hc : c = 0 := by omega
    subst hc
    exact hL.2 (this.2 _ (by omega) (by push_cast; omega))
  · -- the reversed direction
    obtain ⟨b, d, w, hb⟩ := fin_apx R (u := .nd (rvl X)) hX.1.rvl hz o.2 (Lv X z - 7 * per X) (x + 7 * per V)
    refine no_both R (u := .pt b) (z := .pt d) trivial trivial trivial hX.1 ⟨trivial, trivial⟩ (x := Lv X z - 7 * per X + w)
      (x' := x + w) (c := -w) (c' := c - w) (fun q hq hq' => ?_) (fun q hq hq' => ?_)
    · have e1 := hb (q - w) (by omega) (by omega)
      have e2 := hL.1 (q - w) (by omega)
      unfold pth at e2
      rw [show q - w + w = q by ring, e2] at e1; rw [e1]; congr 1
    · have e1 := hb (q - w) (by omega) (by omega)
      have e2 := h (q - w) (by omega) (by omega)
      unfold pth at e2
      rw [show q - w + w = q by ring, e2, h1] at e1; rw [e1]; simp only [shf_apply]; congr 2; ring

end EB
