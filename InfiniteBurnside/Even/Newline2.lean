import InfiniteBurnside.Even.Newline

/-! The lift of a line without ties is a later line with the same laps. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem newline {F : ℤ → (newS R hn).E} (hF : Lin (newS R hn) F) (h0 : ∀ i, kq R hn (F i) = 0) {c : ℤ} {m : ℕ} (hm : 2 * per F ≤ m)
    {W : List S.E} (hW : (W.map NE.old).map (Orb.mk (KD R hn)) = seg F c m) (hC : Cn W) :
    ∃ Y : ℤ → S.E, Ltr Y ∧ per Y = per F ∧ (∀ i, Orb.mk (KD R hn) (.old (Y i)) = F i) ∧ W = seg Y c m := by
  have hp := hF.pos
  set r := per F with hr
  have hl : W.length = m := by have := congrArg List.length hW; simpa using this
  have wF : ∀ (j : ℕ) (hj : j < m), Orb.mk (KD R hn) (.old (W[j]'(by omega))) = F (c + j) := by
    intro j hj
    have := congrArg (fun l => l[j]?) hW
    simp only at this
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega), seg_get _ _ _ _ hj] at this
    exact Option.some.inj this
  -- an element that shifts the lift
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (sh F)
  have sF : ∀ i, (g₀ : QQ R hn) • F i = F (i + r) := fun i => by rw [hg₀]; exact hF.sh_spec i
  obtain ⟨δ, hδ, e⟩ := lift_old R hn ((W.take (m - r)).map (fun e => g₀ • e)) (W.drop r)
    (by intro h; have := congrArg List.length h; rw [List.length_map, List.length_take, List.length_nil] at this; omega)
    ((hC.sub (List.take_prefix _ _).isInfix).smul g₀) (hC.sub (List.drop_suffix _ _).isInfix) (by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < m - r
      · rw [List.getElem?_map, List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (by omega),
          List.getElem?_map, List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        rw [wF (r + j) (by omega), show c + ((r + j : ℕ) : ℤ) = c + j + r by push_cast; ring, ← sF, ← wF j (by omega)]; rfl
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)])
  set g := δ * g₀ with hg
  have gq : (g : QQ R hn) = sh F := by rw [hg, ← hg₀]; exact ((Orb.qeq _).mpr ⟨δ, hδ, rfl⟩).symm
  have shW : ∀ (j : ℕ) (hj : j + r < m), W[j + r]'(by omega) = g • W[j]'(by omega) := by
    intro j hj
    have := congrArg (fun l => l[j]?) e
    simp only at this
    rw [List.getElem?_drop, List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [hg, mul_smul, ← this]; congr 1; omega
  -- the periodic extension
  have ex : ∀ i : ℤ, ((i - c) % (r : ℤ)).toNat < W.length := fun i => by
    have := Int.emod_lt_of_pos (i - c) (show (0 : ℤ) < r by omega)
    have := Int.emod_nonneg (i - c) (show (r : ℤ) ≠ 0 by omega)
    omega
  let Y : ℤ → S.E := fun i => g ^ ((i - c) / (r : ℤ)) • W[((i - c) % (r : ℤ)).toNat]'(ex i)
  have Yval : ∀ (k : ℤ) (j : ℕ) (hj : j < r), Y (c + (j + k * r)) = g ^ k • W[j]'(by omega) := by
    intro k j hj
    have e1 : (c + ((j : ℤ) + k * r) - c) / (r : ℤ) = k := by
      rw [add_sub_cancel_left, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    have e2 : (c + ((j : ℤ) + k * r) - c) % (r : ℤ) = j := by
      rw [add_sub_cancel_left, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    show g ^ ((c + ((j : ℤ) + k * r) - c) / (r : ℤ)) • W[((c + ((j : ℤ) + k * r) - c) % (r : ℤ)).toNat]'_ = _
    rw [e1]; congr 1; simp only [e2, Int.toNat_natCast]
  have dec : ∀ i : ℤ, ∃ (k : ℤ) (j : ℕ), j < r ∧ i = c + (j + k * r) := fun i => by
    have h1 := Int.emod_lt_of_pos (i - c) (show (0 : ℤ) < r by omega)
    have h2 := Int.emod_nonneg (i - c) (show (r : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_add_mul_ediv (i - c) r
    refine ⟨(i - c) / r, ((i - c) % (r : ℤ)).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h2, mul_comm]; omega
  have Ysh : ∀ i, g • Y i = Y (i + r) := by
    intro i
    obtain ⟨k, j, hj, rfl⟩ := dec i
    rw [Yval k j hj, show c + ((j : ℤ) + k * r) + r = c + (j + (k + 1) * r) by ring, Yval (k + 1) j hj, zpow_add, zpow_one,
      ← mul_smul, ← zpow_one_add, ← zpow_add_one, add_comm]
  have YW : ∀ (j : ℕ) (hj : j < m), Y (c + j) = W[j]'(by omega) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    by_cases c1 : j < r
    · have := Yval 0 j c1; simpa using this
    · have h1 := ih (j - r) (by omega) (by omega)
      have h2 := shW (j - r) (by omega)
      simp only [show j - r + r = j by omega] at h2
      rw [h2, ← h1, Ysh]; congr 1; omega
  have Ymk : ∀ i, Orb.mk (KD R hn) (.old (Y i)) = F i := by
    intro i
    obtain ⟨k, j, hj, rfl⟩ := dec i
    rw [Yval k j hj]
    have : Orb.mk (KD R hn) (NE.old (g ^ k • W[j]'(by omega))) = ((g ^ k : G) : QQ R hn) • Orb.mk (KD R hn) (NE.old (W[j]'(by omega))) := rfl
    rw [this, wF j (by omega), QuotientGroup.mk_zpow, gq]
    refine (hF.sh_zpow k (c + j)).trans ?_; congr 1; rw [← hr]; ring
  have Yc : ∀ i, S.src (Y (i + 1)) = S.src (S.inv (Y i)) := by
    intro i
    obtain ⟨k, j, hj, rfl⟩ := dec i
    have base : S.src (W[j + 1]'(by omega)) = S.src (S.inv (W[j]'(by omega))) := by
      have : ∀ (l : List S.E) (j : ℕ) (h1 : j + 1 < l.length), Cn l → S.src (l[j + 1]'h1) = S.src (S.inv (l[j]'(by omega))) := by
        intro l
        induction l with
        | nil => intro j h1; simp at h1
        | cons e l ih =>
          intro j h1 h2
          cases l with
          | nil => simp at h1
          | cons e' l =>
            cases j with
            | zero => exact h2.1
            | succ j => exact ih j (by simpa using h1) h2.2
      exact this W j (by omega) hC
    have e1 : Y (c + (j + k * r) + 1) = g ^ k • W[j + 1]'(by omega) := by
      rw [show c + ((j : ℤ) + k * r) + 1 = (c + ((j + 1 : ℕ) : ℤ)) + k * r by push_cast; ring, ← shift_zpow (g := g) (s := r) Ysh k, YW (j + 1) (by omega)]
    rw [e1, Yval k j hj, S.smul_src, base, ← S.smul_inv, S.smul_src]
  -- every piece lifts to a path upstairs
  have big : ∀ (c' : ℤ) (m' : ℕ), 0 < m' → ∃ (a b : G) (δ : G) (M : List S.E), (rot R hn).Tight (.inl a) (.inl b) ∧ (Sum.inl a : OO S) ≠ .inl b ∧
      Gd (.inl a) (.inl b) M ∧ (seg Y c' m').map (fun e => δ • e) <:+: M := by
    intro c' m' hm'
    obtain ⟨q, q', hs⟩ := hF.occ c' m'
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q'
    obtain ⟨ε, h1, h2⟩ := tight_lift R hn a b
    have e1 : ((ε * b : G) : QQ R hn) = b := ((Orb.qeq _).mpr ⟨ε, h1, rfl⟩).symm
    have hs : seg F c' m' <:+: qpath R hn a b := hs
    rw [← e1, qpath_eq R hn h2] at hs
    obtain ⟨A, B, hs⟩ := hs
    obtain ⟨A', B', W', _, _, _, w1, w2, huv, M, m1, m2⟩ := piece_lift R hn h0 hm' h2 hs.symm
    have ne : seg Y c' m' ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨δ', _, e2⟩ := lift_old R hn (seg Y c' m') W' ne (seg_Cn Yc c' m') w2 (by
      rw [w1]; unfold seg; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro k _; exact Ymk _)
    exact ⟨a, ε * b, δ', M, h2, huv, m1, by rw [← e2]; exact m2⟩
  have hY : Lin S Y := by
    refine ⟨⟨r, hp, g, Ysh⟩, fun c' m' => ?_⟩
    obtain ⟨a, b, δ', M, _, _, m1, m2⟩ := big c' (m' + 1) (by omega)
    obtain ⟨x, hx⟩ := m1.1 true true
    have h1 : M <:+: S.path a b := pl_infix (by
      rintro rfl; obtain ⟨B, h3, h4⟩ := m1.2; have := h3.len; have := h4.length_le; rw [List.length_nil] at this; omega) hx
    have h2 := (m2.trans h1).map (fun e => δ'⁻¹ • e)
    rw [List.map_map] at h2
    have e3 : (seg Y c' (m' + 1)).map ((fun e => δ'⁻¹ • e) ∘ fun e => δ' • e) = seg Y c' (m' + 1) := by
      convert List.map_id _ using 2; funext e; simp
    rw [e3, ← S.smul_path] at h2
    refine ⟨_, _, List.IsInfix.trans ?_ h2⟩
    unfold seg; rw [List.range_succ, List.map_append]; exact (List.prefix_append _ _).isInfix
  have pY : per Y = r := by
    refine Nat.le_antisymm (per_le hp Ysh) (per_le hY.pos (g := ((sh (S := S) Y : G) : QQ R hn)) (fun i => ?_))
    rw [← Ymk i, ← Ymk]
    show Orb.mk (KD R hn) (NE.old (sh (S := S) Y • Y i)) = _
    rw [hY.sh_spec]
  refine ⟨Y, ⟨hY, fun hc => ?_⟩, pY, Ymk, ?_⟩
  · -- a current line does not have arbitrarily long runs on tight pairs
    have pos := hY.pos
    obtain ⟨a, b, δ', M, t1, t2, m1, m2⟩ := big 0 ((n + 400) * per Y) (by positivity)
    obtain ⟨x, hx⟩ := m1.1 true true
    obtain ⟨U, V, rfl⟩ := m2
    have h1 := (Pl.app.mp (Pl.app.mp hx).1).2
    have cY : Cur S (δ' • Y) := hc.smul δ'
    have hseg : (seg Y 0 ((n + 400) * per Y)).map (fun e => δ' • e) = seg (δ' • Y) 0 ((n + 400) * per Y) := by
      unfold seg; rw [List.map_map]; rfl
    rw [hseg] at h1
    have h2 := blk_on h1
    have := far_of_run R hn cY (X := mkL _ cY) (rp_mkL cY) (u := .inl a) (v := .inl b) (by simp) (by simp) t2 (x := x + U.length)
      (c := 0 - (x + U.length)) (K := n + 400) (by omega) (fun q h3 h4 => by
        rw [per_smul] at h4
        exact h2 q h3 (by push_cast; exact h4))
    have h3 := t1 (.inr (mkL _ cY)) ⟨_, rfl⟩ (by simp) (by simp)
    omega
  · apply List.ext_getElem?
    intro j
    by_cases hj : j < m
    · rw [seg_get _ _ _ _ hj, List.getElem?_eq_getElem (by omega), YW j hj]
    · rw [seg_get_none _ _ _ _ (by omega), List.getElem?_eq_none (by omega)]

end EB
