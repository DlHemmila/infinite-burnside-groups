import InfiniteBurnside.Even.Rays

/-! Exchange and fork with ends of lines as arguments. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

theorem Adm.symm {u v : Obj S} (h : Adm u v) : Adm v u := by
  cases u <;> cases v <;> try trivial
  rintro ⟨c, hc⟩
  exact h ⟨-c, fun q => by rw [hc]; congr 1; ring⟩

/-- Exchange. -/
theorem T_ex (R : Rules S n) {u v u' v' : Obj S} (hu : u.ok) (hv : v.ok) (hu' : u'.ok) (hv' : v'.ok)
    (a1 : Adm u v) (a2 : Adm u' v') (a3 : Adm u v') {g : ℤ → S.E} (hg : Lin S g) {x c : ℤ} {m : ℕ}
    (hm : 7 * per g ≤ m) (h1 : On (T u v) g x (x + m)) (h2 : On (fun q => T u' v' (q + c)) g x (x + m)) :
    (∀ q < x + m, T u v' q = T u v q) ∧ (∀ q ≥ x, T u v' q = T u' v' (q + c)) := by
  have key : ∀ q₀ : ℤ, ∃ k : ℕ, (∀ q, min x q₀ ≤ q → q ≤ max (x + m) q₀ →
      gz (S.path (ap u k) (ap v k)) (q + off u k) = T u v q ∧
      gz (S.path (ap u' k) (ap v' k)) (q + (c + off u' k)) = T u' v' (q + c) ∧
      gz (S.path (ap u k) (ap v' k)) (q + off u k) = T u v' q) := by
    intro q₀
    obtain ⟨K1, h1⟩ := T_apx R hu hv a1 (min x q₀) (max (x + m) q₀)
    obtain ⟨K2, h2⟩ := T_apx R hu' hv' a2 (min x q₀ + c) (max (x + m) q₀ + c)
    obtain ⟨K3, h3⟩ := T_apx R hu hv' a3 (min x q₀) (max (x + m) q₀)
    refine ⟨K1 + K2 + K3, fun q hq hq' => ⟨h1 _ (by omega) _ (by omega) q hq hq', ?_, h3 _ (by omega) _ (by omega) q hq hq'⟩⟩
    rw [← add_assoc]; exact h2 _ (by omega) _ (by omega) (q + c) (by omega) (by omega)
  have key2 : ∀ q₀ : ℤ, (q₀ < x + m → T u v' q₀ = T u v q₀) ∧ (q₀ ≥ x → T u v' q₀ = T u' v' (q₀ + c)) := by
    intro q₀
    obtain ⟨k, hk⟩ := key q₀
    have := R.xz hg hm (a := ap u k) (b := ap v k) (a' := ap u' k) (b' := ap v' k) (o := off u k) (o' := c + off u' k) (x := x)
      (fun q hq hq' => by simp only; rw [(hk q (by omega) (by omega)).1]; exact h1 q hq hq')
      (fun q hq hq' => by simp only; rw [(hk q (by omega) (by omega)).2.1]; exact h2 q hq hq')
    obtain ⟨e1, e2, e3⟩ := hk q₀ (by omega) (by omega)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← e1, ← e3]; exact this.1 q₀ h
    · rw [← e2, ← e3]; exact this.2 q₀ h
  exact ⟨fun q hq => (key2 q).1 hq, fun q hq => (key2 q).2 hq⟩

/-- Exchange never produces a path from an end to itself. -/
theorem T_noret (R : Rules S n) {f f' : ℤ → S.E} {v u' : Obj S} (hu : Lin S f) (hv : v.ok) (hu' : u'.ok) (hv' : Lin S f')
    (a1 : Adm (.nd f) v) (a2 : Adm u' (.nd f')) (a3 : ¬ Adm (S := S) (.nd f) (.nd f')) {g : ℤ → S.E} (hg : Lin S g)
    {x c : ℤ} {m : ℕ} (hm : 7 * per g ≤ m) (h1 : On (T (.nd f) v) g x (x + m))
    (h2 : On (fun q => T u' (.nd f') (q + c)) g x (x + m)) : False := by
  have hp := hu.pos
  simp only [Adm, not_not] at a3
  obtain ⟨c₁, hc₁⟩ := a3
  obtain ⟨L, hL⟩ := T_head R hu hv a1
  obtain ⟨q₀, c₂, hq₀⟩ := T_tail R hu' hv' a2
  -- the block of f with first index i lies near the end, its reverse near the start
  set i : ℤ := max (max (q₀ + c₂ - c₁) (x + c + c₂ - c₁)) (max (-L) (-(x + m))) with hi
  obtain ⟨K1, k1⟩ := T_apx R (u := .nd f) hu hv a1 (min x (-i - 7 * per f)) (x + m)
  obtain ⟨K2, k2⟩ := T_apx R (v := .nd f') hu' hv' a2 (x + c) (max (x + c + m) (i + c₁ - c₂ + 7 * per f))
  set k := K1 + K2 with hk
  obtain ⟨e1, e2⟩ := R.xz hg hm (a := ap (S := S) (.nd f) k) (b := ap v k) (a' := ap u' k) (b' := ap (S := S) (.nd f') k)
    (o := off (S := S) (.nd f) k) (o' := c + off u' k) (x := x)
    (fun q hq hq' => by simp only; rw [k1 k (by omega) k (by omega) q (by omega) (by omega)]; exact h1 q hq hq')
    (fun q hq hq' => by
      simp only; rw [← add_assoc, k2 k (by omega) k (by omega) (q + c) (by omega) (by omega)]; exact h2 q hq hq')
  set P := S.path (ap (S := S) (.nd f) k) (ap (S := S) (.nd f') k)
  have b1 : On (fun q => gz P (q + off (S := S) (.nd f) k)) (rvl f) (-i - 7 * per f) (-i - 7 * per f + (7 * per f : ℕ)) := by
    intro q hq hq'
    simp only; rw [e1 q (by push_cast at *; omega), k1 k (by omega) k (by omega) q (by push_cast at *; omega) (by push_cast at *; omega)]
    exact hL q (by push_cast at *; omega)
  have b2 : On (fun q => gz P (q + (off (S := S) (.nd f) k + (c₁ - c₂ - c)))) f i (i + (7 * per f : ℕ)) := by
    intro q hq hq'
    simp only
    rw [show q + (off (S := S) (.nd f) k + (c₁ - c₂ - c)) = (q + (c₁ - c₂ - c)) + off (S := S) (.nd f) k by ring,
      e2 _ (by omega), show q + (c₁ - c₂ - c) + (c + off u' k) = (q + c₁ - c₂) + off u' k by ring,
      k2 k (by omega) k (by omega) _ (by omega) (by push_cast at *; omega), hq₀ _ (by omega), hc₁]
    congr 2; ring
  obtain ⟨_, a1⟩ := b1.at (by omega)
  obtain ⟨_, a2⟩ := b2.at (by omega)
  have : (-i - 7 * per f : ℤ) = -i - ((7 * per f : ℕ) : ℤ) := by push_cast; ring
  rw [this] at a1
  exact R.norev hu le_rfl a2 a1

/-- Two paths with the same start that share a block. -/
theorem T_same (R : Rules S n) {u v v' : Obj S} (hu : u.ok) (hv : v.ok) (hv' : v'.ok)
    (a1 : Adm u v) (a2 : Adm u v') {g : ℤ → S.E} (hg : Lin S g) {x c : ℤ} {m : ℕ}
    (hm : 7 * per g ≤ m) (h1 : On (T u v) g x (x + m)) (h2 : On (fun q => T u v' (q + c)) g x (x + m)) :
    c = 0 ∧ ∀ q < x + m, T u v q = T u v' q := by
  have key : ∀ q₀ : ℤ, c = 0 ∧ (q₀ < x + m → T u v q₀ = T u v' q₀) := by
    intro q₀
    obtain ⟨K1, k1⟩ := T_apx R hu hv a1 (min x q₀) (x + m)
    obtain ⟨K2, k2⟩ := T_apx R hu hv' a2 (min (x + c) q₀) (max (x + c + m) (x + m))
    set k := K1 + K2
    obtain ⟨e1, e2⟩ := R.sz hg hm (a := ap u k) (b := ap v k) (b' := ap v' k) (o := off u k) (o' := c + off u k) (x := x)
      (fun q hq hq' => by simp only; rw [k1 k (by omega) k (by omega) q (by omega) (by omega)]; exact h1 q hq hq')
      (fun q hq hq' => by
        simp only; rw [← add_assoc, k2 k (by omega) k (by omega) (q + c) (by omega) (by omega)]; exact h2 q hq hq')
    refine ⟨by omega, fun h => ?_⟩
    rw [← k1 k (by omega) k (by omega) q₀ (by omega) (by omega), ← k2 k (by omega) k (by omega) q₀ (by omega) (by omega)]
    exact e2 q₀ h
  exact ⟨(key 0).1, fun q hq => (key q).2 hq⟩

/-- Two blocks of one line. -/
theorem T_btw (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a1 : Adm u v) {g : ℤ → S.E} (hg : Lin S g)
    {x x' c : ℤ} {m m' : ℕ} (hm : 7 * per g ≤ m) (hm' : 7 * per g ≤ m') (h1 : On (T u v) g x (x + m))
    (h2 : On (fun q => T u v (q + c)) g x' (x' + m')) : c = 0 ∧ On (T u v) g x (x' + m') := by
  obtain ⟨K1, k1⟩ := T_apx R hu hv a1 (min x (x' + c)) (max (x + m) (max (x' + m') (x' + c + m')))
  obtain ⟨e1, e2⟩ := R.bz hg hm hm' (a := ap u K1) (b := ap v K1) (o := off u K1) (o' := c + off u K1) (x := x) (x' := x')
    (fun q hq hq' => by simp only; rw [k1 K1 (by omega) K1 (by omega) q (by omega) (by omega)]; exact h1 q hq hq')
    (fun q hq hq' => by
      simp only; rw [← add_assoc, k1 K1 (by omega) K1 (by omega) (q + c) (by omega) (by omega)]; exact h2 q hq hq')
  refine ⟨by omega, fun q hq hq' => ?_⟩
  rw [← k1 K1 (by omega) K1 (by omega) q (by omega) (by omega)]; exact e2 q hq hq'

/-- The other end. -/
theorem adm_rev (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) : Adm (S := S) (.nd (rvl f)) (.nd f) := by
  rintro ⟨c, hc⟩
  exact R.noflip hf c 0 (fun q _ _ => (hc q).symm)

theorem T_line (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) (q : ℤ) : T (S := S) (.nd (rvl f)) (.nd f) q = some (f q) := by
  have ha := adm_rev R hf
  obtain ⟨L, hL⟩ := T_head R hf.rvl (v := .nd f) hf ha
  obtain ⟨q₀, c, hq₀⟩ := T_tail R (u := .nd (rvl f)) hf.rvl hf ha
  rw [rvl_rvl] at hL
  have := (T_btw R (u := .nd (rvl f)) (v := .nd f) hf.rvl hf ha hf (c := -c) (m := 7 * per f) (m' := 7 * per f) le_rfl le_rfl
    (x := min q (L - 7 * per f)) (x' := max q (q₀ + c))
    (fun q hq hq' => hL q (by push_cast at hq'; omega))
    (fun q hq hq' => by simp only; rw [hq₀ _ (by omega)]; congr 2; ring)).2
  exact this q (by omega) (by push_cast; have := hf.pos; omega)

/-- The path to a point ends at a fixed place. -/
theorem T_len (R : Rules S n) {u : Obj S} (hu : u.ok) (b : G) : ∃ (D : ℤ) (K : ℕ), ∀ k ≥ K,
    (S.path (ap u k) b).length - off u k = D := by
  cases u with
  | pt a => exact ⟨(S.path a b).length, 0, fun k _ => by simp [ap, off]⟩
  | nd f =>
    have hf : Lin S f := hu
    have hp := hf.pos
    obtain ⟨L, K₀, h0, h1⟩ := heads R hf (v := .pt b) trivial trivial
    refine ⟨(S.path (sh f ^ K₀) b).length - off (S := S) (.nd f) K₀, K₀, fun k hk => ?_⟩
    have e2 : K₀ * per f ≤ k * per f := Nat.mul_le_mul_right _ hk
    have c1 := (h1 k hk K₀ le_rfl).mono (u' := L - 7 * per f) (v' := L - 7 * per f + (7 * per f : ℕ)) (by push_cast at *; omega) (by push_cast; omega)
    have c2 := (h1 K₀ le_rfl K₀ le_rfl).mono (u' := L - 7 * per f) (v' := L - 7 * per f + (7 * per f : ℕ)) (by push_cast at *; omega) (by push_cast; omega)
    have key := R.ez hf.rvl (by rw [per_rvl]) c1 c2
    simp only [ap] at key c1 c2 ⊢
    have l1 := gz_lt _ (c1 (L - 7 * per f) le_rfl (by push_cast; omega))
    have l2 := gz_lt _ (c2 (L - 7 * per f) le_rfl (by push_cast; omega))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨e, he⟩ := gz_isSome (S.path (sh f ^ K₀) b) (z := (S.path (sh f ^ k) b).length - off (S := S) (.nd f) k + off (S := S) (.nd f) K₀) (by omega) (by omega)
      rw [← key _ (by omega), gz_ge _ (by omega)] at he; cases he
    · obtain ⟨e, he⟩ := gz_isSome (S.path (sh f ^ k) b) (z := (S.path (sh f ^ K₀) b).length - off (S := S) (.nd f) K₀ + off (S := S) (.nd f) k) (by omega) (by omega)
      rw [key _ (by omega), gz_ge _ (by omega)] at he; cases he

/-- The fork rule with a gap, including ends. The common terminal ray
fixes the shift in the right alternative as the finite paths grow. -/
theorem T_cut (R : Rules S n) {u v w : Obj S} (hu : u.ok) (hv : v.ok) (hw : w.ok) (a1 : Adm u v) (a2 : Adm u w)
    (a3 : Adm w v) {g : ℤ → S.E} (hg : Lin S g) {x : ℤ} {m : ℕ} (hm : 15 * per g ≤ m)
    {d l : ℤ} (hcut : x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + m ∧ l ≤ x + m) (h1 : On (T u v) g x (x + m)) :
    (∀ q < d, T u w q = T u v q) ∨ (∃ s, ∀ q ≥ l, T w v (q + s) = T u v q) := by
  by_contra hc
  push_neg at hc
  obtain ⟨⟨q₁, hq₁, hne⟩, hc⟩ := hc
  obtain ⟨K1, k1⟩ := T_apx R hu hv a1 (min x q₁) (x + m)
  obtain ⟨K2, k2⟩ := T_apx R hu hw a2 q₁ q₁
  -- the second alternative holds for all large approximations
  have alt : ∀ k ≥ K1 + K2, ∃ o' : ℤ, (S.path (ap w k) (ap v k)).length - o' = (S.path (ap u k) (ap v k)).length - off u k ∧
      ∀ q ≥ l, gz (S.path (ap w k) (ap v k)) (q + o') = gz (S.path (ap u k) (ap v k)) (q + off u k) := by
    intro k hk
    rcases R.fz_cut (ap w k) hg hm hcut (a := ap u k) (b := ap v k) (o := off u k) (x := x)
      (fun q hq hq' => by simp only; rw [k1 k (by omega) k (by omega) q (by omega) (by omega)]; exact h1 q hq hq') with h | h
    · exfalso; apply hne
      rw [← k1 k (by omega) k (by omega) q₁ (by omega) (by omega), ← k2 k (by omega) k (by omega) q₁ le_rfl le_rfl]
      exact h q₁ hq₁
    · exact h
  -- the shift does not depend on the approximation
  have shift : ∃ (s : ℤ) (K : ℕ), ∀ k ≥ K, ∀ o' : ℤ, (S.path (ap w k) (ap v k)).length - o' = (S.path (ap u k) (ap v k)).length - off u k →
      (∀ q ≥ l, gz (S.path (ap w k) (ap v k)) (q + o') = gz (S.path (ap u k) (ap v k)) (q + off u k)) → o' = s + off w k := by
    cases v with
    | pt b =>
      obtain ⟨D1, K3, h3⟩ := T_len R hu b
      obtain ⟨D2, K4, h4⟩ := T_len R hw b
      refine ⟨D2 - D1, K3 + K4, fun k hk o' ho _ => ?_⟩
      have := h3 k (by omega); have := h4 k (by omega)
      simp only [ap] at *; omega
    | nd h =>
      have hh : Lin S h := hv
      have hp := hh.pos
      obtain ⟨q₂, c₂, t2⟩ := T_tail R hu hh a1
      obtain ⟨q₃, c₃, t3⟩ := T_tail R hw hh a3
      set y := max (max (q₂ + c₂) (x + m + c₂)) (q₃ + c₃) with hy
      obtain ⟨K3, k3⟩ := T_apx R (v := .nd h) hu hh a1 (y - c₂) (y - c₂ + 7 * per h)
      obtain ⟨K4, k4⟩ := T_apx R (v := .nd h) hw hh a3 (y - c₃) (y - c₃ + 7 * per h)
      refine ⟨c₂ - c₃, K3 + K4, fun k hk o' _ ho => ?_⟩
      have := (R.bz hh (m := 7 * per h) (m' := 7 * per h) le_rfl le_rfl (a := ap w k) (b := ap (S := S) (.nd h) k) (x := y) (x' := y) (o := o' - c₂) (o' := off w k - c₃)
        (fun q hq hq' => by
          simp only
          rw [show q + (o' - c₂) = (q - c₂) + o' by ring, ho _ (by omega), k3 k (by omega) k (by omega) _ (by omega) (by push_cast at hq'; omega), t2 _ (by omega)]
          congr 2; ring)
        (fun q hq hq' => by
          simp only
          rw [show q + (off w k - c₃) = (q - c₃) + off w k by ring, k4 k (by omega) k (by omega) _ (by omega) (by push_cast at hq'; omega), t3 _ (by omega)]
          congr 2; ring)).1
      omega
  obtain ⟨s, K, hs⟩ := shift
  obtain ⟨q₂, hq₂, hne2⟩ := hc s
  apply hne2
  obtain ⟨K3, k3⟩ := T_apx R hu hv a1 q₂ q₂
  obtain ⟨K4, k4⟩ := T_apx R hw hv a3 (q₂ + s) (q₂ + s)
  set k := K1 + K2 + K + K3 + K4
  obtain ⟨o', e1, e2⟩ := alt k (by omega)
  have e3 := hs k (by omega) o' e1 e2
  rw [← k3 k (by omega) k (by omega) q₂ le_rfl le_rfl, ← k4 k (by omega) k (by omega) (q₂ + s) le_rfl le_rfl, ← e2 q₂ hq₂, e3]
  congr 1; ring

end EB
