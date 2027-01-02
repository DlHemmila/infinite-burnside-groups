import InfiniteBurnside.Even.Conj
import InfiniteBurnside.Even.Newline2

/-! Points close to a current line. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

theorem bf_dif (R : Rules S n) (y : G) {f : ℤ → S.E} (hf : Lin S f) :
    Dif (T (.pt y) (.nd f)) (T (.pt y) (.nd (rvl f))) (bf (.pt y) f) := bf_spec R (u := .pt y) trivial hf ⟨trivial, trivial⟩

theorem bf_nonneg (R : Rules S n) (y : G) {f : ℤ → S.E} (hf : Lin S f) : 0 ≤ bf (.pt y) f := by
  by_contra hc
  refine (bf_dif R y hf).2 ?_
  rw [T_pt_neg R y (v := .nd f) hf (by omega), T_pt_neg R y (v := .nd (rvl f)) hf.rvl (by omega)]

/-- Cutting out a piece of the common part. -/
theorem cut (R : Rules S n) {y g : G} {f V : ℤ → S.E} (hf : Lin S f) (hV : Lin S V) {e p : ℤ} {m : ℕ} (hp : 0 ≤ p) (hm : 7 * per V ≤ m)
    (h1 : ∀ q, e ≤ q → q < e + m → (T (.pt y) (.nd f) q).map (fun x => g • x) = some (V q))
    (h2 : ∀ q, e ≤ q → q < e + m → T (.pt y) (.nd f) (q + p) = some (V q))
    (h3 : e + m + p ≤ bf (.pt y) f) : bf (.pt (g * y)) f = bf (.pt y) f - p := by
  have hD := bf_dif R y hf
  set b := bf (.pt y) f
  have key : ∀ F : ℤ → S.E, Lin S F → (∀ q < b, T (.pt y) (.nd F) q = T (.pt y) (.nd f) q) →
      (∀ q ≥ e, T (.pt (g * y)) (.nd F) q = T (.pt y) (.nd F) (q + p)) ∧
      (∀ q < e + m, T (.pt (g * y)) (.nd F) q = (T (.pt y) (.nd F) q).map (fun x => g • x)) := by
    intro F hF hag
    have ts : ∀ q, T (.pt (g * y)) (.nd (g • F)) q = (T (.pt y) (.nd F) q).map (fun x => g • x) :=
      fun q => T_smul R (u := .pt y) (v := .nd F) trivial hF trivial g q
    have := T_ex R (u := .pt (g * y)) (v := .nd (g • F)) (u' := .pt y) (v' := .nd F) trivial (hF.smul g) trivial hF trivial trivial trivial
      hV (x := e) (c := p) hm (fun q a c => by rw [ts, hag q (by omega)]; exact h1 q a c) (fun q a c => by
        show T _ _ (q + p) = _
        rw [hag _ (by omega)]; exact h2 q a c)
    exact ⟨this.2, fun q hq => by rw [this.1 q hq, ts]⟩
  have k1 := key f hf (fun _ _ => rfl)
  have k2 := key (rvl f) hf.rvl (fun q hq => (hD.1 q hq).symm)
  refine (bf_dif R (g * y) hf).uniq ⟨fun q hq => ?_, ?_⟩
  · by_cases c : e ≤ q
    · rw [k1.1 q c, k2.1 q c]; exact hD.1 _ (by omega)
    · rw [k1.2 q (by omega), k2.2 q (by omega), hD.1 q (by omega)]
  · rw [k1.1 _ (by omega), k2.1 _ (by omega), sub_add_cancel]; exact hD.2

/-- `y` is as close to `f` as possible. -/
def Near (f : ℤ → S.E) (y : G) : Prop := ∀ y' : G, bf (S := S) (.pt y) f ≤ bf (.pt y') f

theorem exists_near (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) : ∃ y, Near f y := by
  classical
  have h : ∃ k : ℕ, ∃ y : G, (bf (S := S) (.pt y) f).toNat = k := ⟨_, 1, rfl⟩
  obtain ⟨y, hy⟩ := Nat.find_spec h
  refine ⟨y, fun y' => ?_⟩
  have := Nat.find_min' h ⟨y', rfl⟩
  have := bf_nonneg R y hf
  have := bf_nonneg R y' hf
  omega

theorem Near.rvl (R : Rules S n) {f : ℤ → S.E} {y : G} (hf : Lin S f) (h : Near f y) : Near (EB.rvl f) y := fun y' => by
  rw [bf_rvl R (u := .pt y) trivial hf ⟨trivial, trivial⟩, bf_rvl R (u := .pt y') trivial hf ⟨trivial, trivial⟩]; exact h y'

theorem Near.any (R : Rules S n) {f Y : ℤ → S.E} {y : G} (hf : Lin S f) (h : Near f y) (hY : Lin S Y) {x : ℤ}
    (h1 : On (T (.pt y) (.nd f)) Y x (x + 8 * per Y)) : bf (.pt y) f < x + 8 * per Y := by
  by_contra hc
  have hp := hY.pos
  have := cut R (g := sh Y) hf (hY.shf (per Y : ℤ)) (e := x) (p := per Y) (m := 7 * per Y) (by omega) (by rw [per_shf])
    (fun q a b => by push_cast at b; rw [h1 q a (by omega), Option.map_some, hY.sh_spec]; rfl)
    (fun q a b => by push_cast at b; rw [h1 (q + per Y) (by omega) (by omega)]; rfl) (by push_cast; omega)
  have := h (sh Y * y); omega

theorem Near.ltr (R : Rules S n) {f Y : ℤ → S.E} {y : G} (hf : Lin S f) (h : Near f y) (hY : Ltr Y) {x : ℤ}
    (h1 : On (T (.pt y) (.nd f)) Y x (x + 3 * per Y)) : bf (.pt y) f < x + 3 * per Y := by
  by_contra hc
  have hp := hY.1.pos
  obtain ⟨Z₀, e₀, h₀⟩ := hY.has R
  obtain ⟨Z, e, _, hZ, e1, e2⟩ := sta_at R hY h₀ x
  have e3 := hZ.1.bound R hY
  push_cast at e3
  have hz := hZ.1.1.1.pos
  have := cut R (g := sh Y) hf (hZ.1.1.1.smul (sh Y)) (e := e) (p := per Y) (m := 7 * per Z) (by omega) (by rw [per_smul])
    (fun q a b => by push_cast at b; rw [h1 q (by omega) (by omega), Option.map_some, hZ.1.2 q a (by push_cast; omega)]; rfl)
    (fun q a b => by
      push_cast at b
      rw [h1 (q + per Y) (by omega) (by omega), ← hY.1.sh_spec, hZ.1.2 q a (by push_cast; omega)]; rfl) (by push_cast; omega)
  have := h (sh Y * y); omega

/-- No later line has 55/8 laps on the way from `y` to `f`. -/
theorem Near.no7 (R : Rules S n) {f Y : ℤ → S.E} {y : G} (hf : Cur S f) (h : Near f y) (hY : Ltr Y) {x e₁ : ℤ}
    (he : 8 * x + 55 * per Y ≤ 8 * e₁) (h1 : On (T (.pt y) (.nd f)) Y x e₁) : False := by
  have hp := hY.1.pos
  have hb := h.ltr R hf.1 hY (h1.mono le_rfl (by omega))
  obtain ⟨Z₀, e₀, h₀⟩ := hY.has R
  obtain ⟨Z, e, _, hZ, e1, e2⟩ := sta_at R hY h₀ (x + 3 * per Y)
  have e3 := hZ.1.bound R hY
  push_cast at e3
  have hz := hZ.1.1.1.pos
  obtain ⟨s, hs⟩ := after_b R (u := .pt y) trivial hf.1 ⟨trivial, trivial⟩ hZ.1.1.1 (bf_dif R y hf.1) (x := e) (by omega) (m := 15 * per Z) le_rfl
    (fun q a b => by push_cast at b; rw [h1 q (by omega) (by omega), hZ.1.2 q a (by push_cast; omega)])
  obtain ⟨V, pV, hV⟩ := hZ.lap hY.1 1
  have := stp R hV le_rfl (hf.shf s) (g := e + 8 * per Z) (t := e₁) (by omega) (fun q a b => by
    have := hs q a
    rw [h1 q (by omega) b] at this; exact Option.some.inj this)
  rw [pV] at this; omega

/-- No later line has 15 laps on the way from `y` to its image under a symmetry of `f`. -/
theorem Near.path (R : Rules S n) {f Y : ℤ → S.E} {y u : G} (hf : Cur S f) (h : Near f y) (hu : SL (u⁻¹ • f) f) (hY : Ltr Y) {x : ℤ}
    (h1 : On (T (.pt y) (.pt (u * y))) Y x (x + 15 * per Y)) : False := by
  have hp := hY.1.pos
  obtain ⟨Z₀, e₀, h₀⟩ := hY.has R
  obtain ⟨Z, e, p, hZ, e1, e2⟩ := sta_at R hY h₀ (x + 7 * per Y - 7 * per Z₀ - 1)
  have e3 := hZ.1.bound R hY
  push_cast at e3
  have hz := hZ.1.1.1.pos
  obtain ⟨l, hl⟩ : ∃ l, l = max (max e (x + 7 * per Y) + 4 * per Z) (e + 8 * per Z) := ⟨_, rfl⟩
  rcases T_cut R (u := .pt y) (v := .pt (u * y)) (w := .nd f) trivial trivial hf.1 trivial trivial trivial hZ.1.1.1 (x := e) (m := 15 * per Z) le_rfl
    (d := max e (x + 7 * per Y)) (l := l) (by push_cast; omega)
    (fun q a b => by push_cast at b; rw [h1 q (by omega) (by omega), hZ.1.2 q a (by push_cast; omega)]) with h2 | ⟨s, h2⟩
  · exact h.no7 R hf hY (x := x) (e₁ := x + 7 * per Y) (by omega) (fun q a b => by rw [h2 q (by omega)]; exact h1 q a (by omega))
  · obtain ⟨s', h3⟩ := T_rev R (u := .nd f) (v := .pt (u * y)) hf.1 trivial trivial
    -- the way from the image to `f`, moved back
    have h4 : ∀ q, T (.pt y) (.nd (u⁻¹ • f)) q = (T (.pt (u * y)) (.nd f) q).map (fun e => u⁻¹ • e) := fun q => by
      have := T_smul R (u := .pt (u * y)) (v := .nd f) trivial hf.1 trivial u⁻¹ q
      rw [← this]; show T (.pt y) (.nd (u⁻¹ • f)) q = T (.pt (u⁻¹ * (u * y))) (.nd (u⁻¹ • f)) q; rw [inv_mul_cancel_left]
    set c := s' - s with hc
    have h5 : ∀ q, c - (x + 15 * per Y) < q → q ≤ c - l → T (.pt y) (.nd (u⁻¹ • f)) q = some ((u⁻¹ • EB.shf (EB.rvl Y) (-1 - c)) q) := by
      intro q a b
      have e4 : s' - q = (c - q) + s := by rw [hc]; ring
      rw [h4, h3, e4, h2 _ (by omega), h1 _ (by omega) (by omega)]
      simp only [Option.map_some, Pi.smul_apply, shf_apply, rvl_apply]
      congr 4; ring
    have hY' : Ltr (u⁻¹ • EB.shf (EB.rvl Y) (-1 - c)) := (hY.rvl.shf _).smul _
    have pY' : per (u⁻¹ • EB.shf (EB.rvl Y) (-1 - c)) = per Y := by rw [per_smul, per_shf, per_rvl]
    obtain ⟨k, hk⟩ := hu
    rcases hk with hk | hk
    · refine h.no7 R hf hY' (x := c - (x + 15 * per Y) + 1) (e₁ := c - l + 1) (by rw [pY']; omega) (fun q a b => ?_)
      have e5 := T_shR R (u := .pt y) (hf.1.smul u⁻¹) trivial trivial k q
      rw [← hk] at e5
      rw [e5]; exact h5 q (by omega) (by omega)
    · refine (h.rvl R hf.1).no7 R hf.rvl hY' (x := c - (x + 15 * per Y) + 1) (e₁ := c - l + 1) (by rw [pY']; omega) (fun q a b => ?_)
      have e6 : EB.rvl f = EB.shf (u⁻¹ • f) (-k) := by
        conv_lhs => rw [hk]
        rw [rvl_shf, rvl_rvl]
      have e5 := T_shR R (u := .pt y) (hf.1.smul u⁻¹) trivial trivial (-k) q
      rw [← e6] at e5
      rw [e5]; exact h5 q (by omega) (by omega)

end EB
