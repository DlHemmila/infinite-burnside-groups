import InfiniteBurnside.Even.Fork3
import InfiniteBurnside.Even.Strong

/-! Rigidity: an object that is seen well has far readings only on ties before the piece and on lines that are seen. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} {R : Rules S n} {hn : 239 < n}
variable {a b : G} {Y Z : ℤ → S.E} {w p p' : ℤ} {A B : List (NE S)} {σ κ E D : ℤ}

/-- A line on which an object is far from `a` and has the reading of `b` is a tie before the piece, or it is seen. -/
theorem Lf.tie (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {X₀ : Ln S} {q : OO S}
    (he : (rot R hn).p (.inr X₀) q = (rot R hn).p (.inr X₀) (.inl b)) (hd : 2 * n ≤ (rot R hn).d (.inr X₀) (.inl a) q) :
    InA R hn (.inl a) (.inl b) (seg Y w (15 * per Y)) (.inr X₀) ∨ Byd a b E (.inr X₀) := by
  have ht := L.cx.ht
  have hB := seg_blk L.cx.hY.1 w (show 7 * per Y ≤ 15 * per Y by omega)
  have hd' : (rot R hn).d (.inr X₀) (.inl a) (.inl b) = 2 * n := by
    have h4 : (rot R hn).d (.inr X₀) (.inl a) (.inl b) = (rot R hn).d (.inr X₀) (.inl a) q := by unfold Rot.d; rw [he]
    have := ht (.inr X₀) ⟨X₀, rfl⟩ (by simp) (by simp)
    omega
  have hT : (rot R hn).Tie (.inl a) (.inl b) (.inr X₀) := ⟨⟨X₀, rfl⟩, by simp, by simp, hd'⟩
  have h5 := L.cx.dec
  rw [RR_split R hn ht hT] at h5
  rcases split_mid (P := fun y => kd y = 0) h5.symm old_kd (by show kd (crO _ _ _) ≠ 0; rw [crO_kd R hn hT.1]; omega) with ⟨B₂, h6, _⟩ | ⟨A₂, h6, _⟩
  · right
    have g := gd_of R hn (tie_halves R hn ht hT).1 hT.2.1.symm hB h6
    intro η
    obtain ⟨x, hx⟩ := g.1 true η
    have s := (blk_start R (u := .pt a) (v := .pt b) trivial trivial (en_ok _ η) trivial trivial hB L.cx.pl hx).2
    rw [length_seg] at s
    obtain ⟨_, _, _, _, _, _, n6, _⟩ := L.nums
    exact fun q hq => s q (by push_cast; omega)
  · exact Or.inl ⟨hT, _, _, h6⟩

/-- **The reverse window.** `Y` has runs of 27 laps, but none of 46. The line `f` follows the path until `v₁`, its other end leaves before the guard, and `o` leaves by `v₁`.
Then `o` is reached from the other side as far as the other side needs. `v₁` is not behind the end of a big piece, because `f` would be the line of this piece. -/
theorem Lf.revwin (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {len K : ℤ} (hlen : len = (S.path a b).length) (hK : Pr len Y Z w σ K)
    (n46 : ¬ Has Y 46) {f : ℤ → S.E} (hf : Cur S f) {v₁ : ℤ} (h27 : Has Y 27) (hp : per f ≤ per Z)
    (b3 : ∀ i < v₁, T (S := S) (.pt a) (.pt b) i = T (.pt a) (.nd f) i) (h1 : bf (.pt a) f < E) (h2 : v₁ < w + 15 * per Y)
    {o : Obj S} (ho : o.ok) (h3 : ¬ Rc a b (v₁ + 1) o) : Rc b a K o := by
  obtain ⟨_, ℓ, j, l1, l2, l3, l4, l5, rfl⟩ := hK n46 h27
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, _⟩ := L.nums
  have hY := L.cx.hY
  have pY := hY.1.pos
  have pf := hf.1.pos
  have cZ := L.st.1.1
  have on1 := L.cx.on
  have sh := hY.short R cZ l2
  have bs := bf_spec R (u := .pt a) trivial hf.1 ⟨trivial, trivial⟩
  -- the copies of the big piece
  have cp : ∀ m q, Y (q + m * per Y) = tr Y m Z (q + m * per Y) ↔ Y q = Z q := fun m q => tr_iff hY.1 m q
  have full : ∀ m q, σ + m * per Y ≤ q → q < σ + m * per Y + ℓ → Y q = tr Y m Z q := fun m q h5 h6 => by
    have := (cp m (q - m * per Y)).mpr (l2 _ (by omega) (by omega))
    rwa [sub_add_cancel] at this
  have stop : ∀ m, Y (σ + m * per Y + ℓ) ≠ tr Y m Z (σ + m * per Y + ℓ) := fun m hc => l3 ((cp m (σ + ℓ)).mp (by
    rw [show σ + ℓ + m * per Y = σ + m * per Y + ℓ by ring]; exact hc))
  -- the run does not go on behind a copy
  have K1 : ∀ m, w ≤ σ + m * per Y → σ + m * per Y + ℓ < w + 15 * per Y → E + 12 * per Z ≤ σ + m * per Y + ℓ → v₁ ≤ σ + m * per Y + ℓ := by
    intro m g1 g2 g3
    by_contra hc
    obtain ⟨g, hg⟩ : ∃ g, g = σ + m * per Y := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = max g (E - 4 * per Z) := ⟨_, rfl⟩
    have cm := cur_tr (Y := Y) cZ m
    have pm : per (tr Y m Z) = per Z := per_tr m
    have both : ∀ q, g ≤ q → q < g + ℓ → T (.pt a) (.nd f) q = some (tr Y m Z q) := fun q h5 h6 => by
      rw [← b3 q (by omega), on1 q (by omega) (by omega), full m q (by omega) (by omega)]
    obtain ⟨s, hs⟩ := after_g R (u := .pt a) trivial hf.1 ⟨trivial, trivial⟩ cm.1 bs (x := x) (d := max g E) (l := x + 8 * per Z) (by omega)
      (by rw [pm]; omega) (fun q h5 h6 => by rw [pm] at h6; exact both q (by omega) (by omega))
    have eq : shf f s = tr Y m Z := R.contact (hf.1.shf s) cm.1 (a := x + 8 * per Z) (b := g + ℓ) (fun q h5 h6 => by
      have e1 := hs q h5
      rw [both q (by omega) h6] at e1; exact (Option.some.inj e1).symm) (by rw [per_shf, pm]; omega)
    have e1 := hs (g + ℓ) (by omega)
    rw [← b3 _ (by omega), on1 _ (by omega) (by omega)] at e1
    refine stop m ?_
    rw [← hg, Option.some.inj e1, ← eq]; rfl
  -- a fork step at a copy
  have K2 : ∀ m, w ≤ σ + m * per Y → σ + m * per Y + 15 * per Z ≤ w + 15 * per Y → v₁ + 1 ≤ σ + m * per Y + 7 * per Z →
      Rc b a ((S.path a b).length - (σ + m * per Y + 11 * per Z)) o := by
    intro m g1 g2 g3
    have pm : per (tr Y m Z) = per Z := per_tr m
    have mk : Mk Y 15 (tr Y m Z) (σ + m * per Y) := ⟨cur_tr cZ m, fun q h5 h6 => full m q h5 (by rw [pm] at h6; push_cast at h6; omega)⟩
    have := L.cx.cut ho mk (d := max (σ + m * per Y) (v₁ + 1)) (l := σ + m * per Y + 11 * per Z) g1 (by rw [pm]; exact g2) (by rw [pm]; omega)
    exact this.resolve_left (fun h => h3 (h.mono (le_max_right _ _)))
  -- the first copy behind the guard
  obtain ⟨i, i1, i2⟩ : ∃ i : ℤ, E ≤ σ + i * per Y ∧ σ + i * per Y < E + per Y := by
    refine ⟨(E - σ + per Y - 1) / per Y, ?_, ?_⟩
    · have := Int.lt_ediv_add_one_mul_self (E - σ + per Y - 1) (show (0 : ℤ) < per Y by omega)
      rw [add_mul, one_mul] at this; omega
    · have := Int.ediv_mul_le (E - σ + per Y - 1) (show (per Y : ℤ) ≠ 0 by omega)
      omega
  have i3 : 1 ≤ i := by by_contra hc; nlinarith
  have i4 : 1 * (per Y : ℤ) ≤ i * per Y := mul_le_mul_of_nonneg_right i3 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = j - i := ⟨_, rfl⟩
  have ek : j * (per Y : ℤ) = i * per Y + k * per Y := by rw [hk]; ring
  have k5 : 5 ≤ k := by
    by_contra hc
    have : k * (per Y : ℤ) ≤ 4 * per Y := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have em : (i - 1) * (per Y : ℤ) = i * per Y - per Y := by ring
  have ep : (i + 1) * (per Y : ℤ) = i * per Y + per Y := by ring
  rw [hlen]
  rcases eq_or_lt_of_le k5 with c | c
  · rw [← c] at ek
    have := K1 (i - 1) (by omega) (by omega) (by omega)
    exact (K2 i (by omega) (by omega) (by omega)).mono (by omega)
  · have k6 : 6 * (per Y : ℤ) ≤ k * per Y := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have := K1 i (by omega) (by omega) (by omega)
    exact (K2 (i + 1) (by omega) (by omega) (by omega)).mono (by omega)

theorem Lf.rigid (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {X₀ : Ln S} {q : OO S} (hq : q ≠ .inr X₀) {η : Bool}
    {N K : ℤ} (hK : Pr ((S.path a b).length) Y Z w σ K) (hN : N ≤ max (((S.path a b).length : ℤ) - (E + 2 * per Y)) K)
    (hN' : Has Y 46 → N ≤ ((S.path a b).length : ℤ) - (E + 2 * per Y))
    (deep : Dp a b D (E + 2 * per Y) N (en q η)) (hd : 2 * n ≤ (rot R hn).d (.inr X₀) (.inl a) q)
    (ho : ¬ InA R hn (.inl a) (.inl b) (seg Y w (15 * per Y)) (.inr X₀)) (hs : ¬ Byd a b E (.inr X₀)) :
    (rot R hn).d (.inr X₀) (.inl a) (.inl b) ≤ 239 := by
  by_contra big
  have fin : (rot R hn).p (.inr X₀) q = (rot R hn).p (.inr X₀) (.inl b) → False := fun he => (L.tie he hd).elim ho hs
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := L.nums
  have hY := L.cx.hY
  have pY := hY.1.pos
  have on1 := L.cx.on
  have haq : (.inl a : OO S) ≠ q := by rintro rfl; unfold Rot.d at hd; simp at hd; omega
  obtain ⟨f', hf', hfX', hr'⟩ := runs R hn (u := .inl a) (v := .inl b) (X := X₀) (by simp) (by simp) L.cx.hab (by omega)
  obtain ⟨b1, c', b2, b3, b4⟩ := hr' true true
  have b1 : 36 * (per f' : ℤ) ≤ Lv f' (.pt b) - Rv f' (.pt a) := b1
  have b2 : ∀ i, Rv f' (.pt a) ≤ i + c' → i + c' < Lv f' (.pt b) → T (.pt a) (.pt b) i = some (f' (i + c')) := b2
  have b3 : ∀ i, i + c' < Lv f' (.pt b) → T (.pt a) (.pt b) i = T (.pt a) (.nd f') i := b3
  have b4 : ∀ i, Rv f' (.pt a) ≤ i + c' → T (.pt a) (.pt b) i = pth f' (.pt b) (i + c') := b4
  have pf' := hf'.1.pos
  have ob : Off f' (.pt b) := ⟨trivial, trivial⟩
  have oa : Off f' (.pt a) := ⟨trivial, trivial⟩
  obtain ⟨v₀', hv₀'⟩ : ∃ v, v = Rv f' (.pt a) - c' := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v, v = Lv f' (.pt b) - c' := ⟨_, rfl⟩
  have bend : T (.pt a) (.pt b) v₁ ≠ some (f' (v₁ + c')) := by
    rw [b4 _ (by omega), show v₁ + c' = Lv f' (.pt b) by omega]; exact (Lv_spec R hf'.1 (z := .pt b) trivial ob).2
  have cF := hf'.shf c'
  have onb : On (T (S := S) (.pt a) (.pt b)) (shf f' c') v₀' v₁ := fun i h1 h2 => b2 i (by omega) (by omega)
  have yF : ∀ i, v₀' ≤ i → i < v₁ → w ≤ i → i < w + 15 * per Y → Y i = shf f' c' i := fun i h1 h2 h3 h4 => by
    have e1 := on1 i h3 h4
    rw [onb i h1 h2] at e1; exact (Option.some.inj e1).symm
  -- the run does not reach the end of the piece
  obtain ⟨F, hF⟩ : ∃ F, F = E + (31 * (per Y : ℤ) + 7) / 8 := ⟨_, rfl⟩
  have both := L.both hs (F := F) (by omega)
  have s1 : v₁ < F + 7 * per f' := by
    by_contra hc
    -- both ends of the line are reached from `b` along the run
    have rb : ∀ U, (U = f' ∨ U = rvl f') → Rc b a ((S.path a b).length - F) (.nd U) := by
      intro U hU
      have : ∃ ε, en (.inr X₀ : OO S) ε = .nd U := by
        rcases hU with rfl | rfl
        · exact (ends_of hfX').1
        · exact (ends_of hfX').2
      obtain ⟨ε, h⟩ := this; rw [← h]; exact both ε
    have bs := bf_spec R (u := .pt b) trivial hf'.1.rvl (ob.rvl)
    have h1 : ((S.path a b).length : ℤ) - F ≤ bf (.pt b) (rvl f') := by
      by_contra h2
      exact bs.2 ((rb _ (Or.inr rfl) _ (by omega)).trans (by rw [rvl_rvl]; exact (rb _ (Or.inl rfl) _ (by omega)).symm))
    have h2 := after_a R (u := .pt b) trivial hf'.1.rvl ob.rvl (x := (S.path a b).length - v₁) (c := - c' - (S.path a b).length) bs (m := 7 * per f')
      (by rw [per_rvl]) (fun i h3 h4 => by
        push_cast at h4
        rw [rb _ (Or.inr rfl) i (by omega), T_pt, gz_rev a b, ← T_pt, b2 _ (by omega) (by omega)]
        simp only [Option.map_some, rvl_apply]; congr 3; ring)
    push_cast at h2; omega
  have s2 : v₁ < w + 15 * per Y := by
    by_contra hc
    have := short3 R hY cF (x := max v₀' w) (y := w + 15 * per Y) (fun i h1 h2 => yF i (by omega) (by omega) (by omega) h2)
    omega
  -- a run that starts before the piece ends early
  have early : ∀ v, v ≤ w → On (T (S := S) (.pt a) (.pt b)) (shf f' c') v v₁ → v + 7 * per f' ≤ v₁ → False := fun v h1 h2 h3 =>
    fin (early_read R hn hY on1 hf' hfX' (c := c') (v₀ := v) (by omega) (fun i h5 h6 => h2 i h5 (by omega)) L.kk h1 (ℓ := w + κ) le_rfl (by omega)
      hq (deep.1.mono n9))
  by_cases c0 : v₀' ≤ w
  · exact early v₀' c0 onb (by omega)
  -- the run lies inside the piece
  have h36 : Mk Y 36 (shf f' c') v₀' := ⟨cF, fun i h1 h2 => by rw [per_shf] at h2; push_cast at h2; exact yF i h1 (by omega) (by omega) (by omega)⟩
  have bd := h36.bound R hY
  rw [per_shf] at bd; push_cast at bd
  -- it ends soon after the guard, since one end of the line leaves before
  have bs := bf_spec R (u := .pt a) trivial hf'.1 oa
  have bE : E ≤ v₁ → bf (.pt a) f' < E := by
      intro hc
      by_contra h1
      apply hs
      have r1 : Rc a b E (.nd f') := fun i hi => (b3 i (by omega)).symm
      have r2 : Rc a b E (.nd (rvl f')) := fun i hi => by rw [← bs.1 i (by omega)]; exact r1 i hi
      intro η
      have : en (.inr X₀ : OO S) η = .nd f' ∨ en (.inr X₀ : OO S) η = .nd (rvl f') := by
        rcases hfX' with rfl | rfl <;> cases η
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (by rw [rvl_rvl]; rfl)
      rcases this with h | h <;> rw [h]
      · exact r1
      · exact r2
  have s3 : v₁ < E + per Y + 15 * per f' := by
    by_contra hc
    have h1 := bE (by omega)
    have m15 : Mk Y 15 (shf f' c') (v₁ - 15 * per f') := ⟨cF, fun i h1 h2 => by rw [per_shf] at h2; push_cast at h2; exact yF i (by omega) (by omega) (by omega) (by omega)⟩
    obtain ⟨Z', p', m'⟩ := m15.shift hY.1 (-1)
    rw [per_shf] at p'
    obtain ⟨s, hs⟩ := after_b R (u := .pt a) trivial hf'.1 oa m'.1.1 bs (x := v₁ - 15 * per f' + -1 * per Y) (m := 15 * per f') (by omega) (by rw [p'])
      (fun i h3 h4 => by
        push_cast at h4
        rw [← b3 i (by omega), on1 i (by omega) (by omega), m'.2 i h3 (by rw [p']; push_cast; exact h4)])
    have := hY.short R (hf'.shf s) (x := v₁ - 7 * per f' - per Y) (y := v₁) (fun i h3 h4 => by
      have e1 := hs i (by rw [p']; omega)
      rw [← b3 i (by omega), on1 i (by omega) (by omega)] at e1; exact Option.some.inj e1)
    rw [per_shf] at this; omega
  -- one lap later the path follows the translate of the line
  have cV := cur_tr (Y := Y) cF 1
  have pV : per (tr Y 1 (shf f' c')) = per f' := by rw [per_tr, per_shf]
  have yV : ∀ i, v₀' + per Y ≤ i → i < v₁ + per Y → Y i = tr Y 1 (shf f' c') i := fun i h1 h2 => by
    have := (tr_iff (f := shf f' c') hY.1 1 (i - per Y)).mpr (yF _ (by omega) (by omega) (by omega) (by omega))
    rwa [one_mul, sub_add_cancel] at this
  have sh := hY.short R cF (x := v₀') (y := v₁) (fun i h1 h2 => yF i h1 h2 (by omega) (by omega))
  rw [per_shf] at sh
  obtain ⟨d₁, hd₁⟩ : ∃ d, d = max (v₁ + 1) (v₀' + per Y) := ⟨_, rfl⟩
  -- `q` does not leave by the end of the run: a fork step there shows that it would not be seen well
  have r1 : Rc a b (v₁ + 1) (en q η) := by
    by_contra r1
    have this := cut_reaches R (a := a) (b := b) (en_ok q η) cV.1 (u := d₁) (d := d₁) (l := d₁ + 8 * per f') (m := 15 * per f') (by rw [pV])
      (by rw [pV]; push_cast; omega) (fun i h5 h6 => by push_cast at h6; rw [on1 i (by omega) (by omega), yV i (by omega) (by omega)])
    have this := this.resolve_left (fun h => r1 (h.mono (by omega)))
    have vE : E ≤ v₁ := by by_contra hc; exact r1 (deep.1.mono (by omega))
    refine deep.2.elim (fun h => r1 (h.mono (by omega))) (fun h => h ?_)
    by_cases h46 : Has Y 46
    · exact this.mono (by have := hN' h46; omega)
    · have h27 := h36.mono (M := 27) (by norm_num)
      have pr := (hK h46 ⟨_, _, h27⟩).1 _ _ h27
      rw [per_shf] at pr
      have := L.revwin rfl hK h46 hf' (v₁ := v₁) ⟨_, _, h27⟩ pr (fun i hi => b3 i (by omega)) (bE vE) s2 (en_ok q η) r1
      rcases le_max_iff.mp hN with h5 | h5
      · exact Rc.mono ‹Rc b a (((S.path a b).length : ℤ) - (d₁ + 8 * per f')) (en q η)› (by omega)
      · exact this.mono h5
  -- compare with the run on the path to `q`
  obtain ⟨f, hf, hfX, q1, c, q2⟩ := runs_half R hn (u := .inl a) (v := q) (X := X₀) (by simp) hq haq hd true η
  have q1 : 96 * (per f : ℤ) ≤ Lv f (en q η) - Rv f (.pt a) := q1
  have q2 : ∀ i, Rv f (.pt a) ≤ i + c → i + c < Lv f (en q η) → T (.pt a) (en q η) i = some (f (i + c)) := q2
  have pf := hf.1.pos
  have okq := en_ok q η
  have aq : Adm (.pt a) (en q η) := by cases en q η <;> trivial
  have oq := off_f hfX hq η
  have sl : SL (shf f' c') (shf f c) := ((SL.shf f' c').symm.trans ((SL_of hfX').symm.trans (SL_of hfX))).trans (SL.shf f c)
  have ep : per f = per f' := by have := per_SL sl; rwa [per_shf, per_shf] at this
  have eF : shf f' c' = shf f c := one_run R (u := .pt a) (z := en q η) trivial okq aq cF.1 (Off.shf oa c') sl (x := v₀') (x' := Rv f (.pt a) - c)
    (fun i h1 h2 => by rw [per_shf] at h2; rw [r1 i (by omega)]; exact onb i h1 (by omega))
    (fun i h1 h2 => by rw [per_shf] at h2; exact q2 i (by omega) (by omega))
  have onq : ∀ i, Rv f (.pt a) - c ≤ i → i < Lv f (en q η) - c → T (.pt a) (en q η) i = some (shf f' c' i) := fun i h1 h2 => by
    rw [eF]; exact q2 i (by omega) (by omega)
  have s4 : Lv f (en q η) - c ≤ v₁ := by
    by_contra hc
    have := (T_btw R (u := .pt a) (v := en q η) trivial okq aq cF.1 (x := v₀') (x' := Lv f (en q η) - c - 7 * per f') (c := 0)
      (m := 7 * per f') (m' := 7 * per f') (by rw [per_shf]) (by rw [per_shf])
      (fun i h1 h2 => by push_cast at h2; rw [r1 i (by omega)]; exact onb i h1 (by omega))
      (fun i h1 h2 => by push_cast at h2; simp only [add_zero]; exact onq i (by omega) (by omega))).2 v₁ (by omega) (by push_cast; omega)
    rw [r1 v₁ (by omega)] at this
    exact bend this
  obtain ⟨v, hv⟩ : ∃ v, v = Rv f (.pt a) - c := ⟨_, rfl⟩
  have onq' := (T_btw R (u := .pt a) (v := en q η) trivial okq aq cF.1 (x := v) (x' := v₁ - 7 * per f') (c := 0)
      (m := 7 * per f') (m' := 7 * per f') (by rw [per_shf]) (by rw [per_shf])
      (fun i h1 h2 => by push_cast at h2; exact onq i (by omega) (by omega))
      (fun i h1 h2 => by push_cast at h2; simp only [add_zero]; rw [r1 i (by omega)]; exact onb i (by omega) (by omega))).2
  have onb' : On (T (S := S) (.pt a) (.pt b)) (shf f' c') v v₁ := fun i h1 h2 => by rw [← r1 i (by omega)]; exact onq' i h1 (by push_cast; omega)
  by_cases c1 : v ≤ w
  · exact early v c1 onb' (by omega)
  -- this run has 96 laps, and one lap later both paths follow the translate
  have yF' : ∀ i, v ≤ i → i < v₁ → Y i = shf f' c' i := fun i h1 h2 => by
    have e1 := on1 i (by omega) (by omega)
    rw [onb' i h1 h2] at e1; exact (Option.some.inj e1).symm
  have sh' := hY.short R cF yF'
  rw [per_shf] at sh'
  have yV' : ∀ i, v + per Y ≤ i → i < v₁ + per Y → Y i = tr Y 1 (shf f' c') i := fun i h1 h2 => by
    have := (tr_iff (f := shf f' c') hY.1 1 (i - per Y)).mpr (yF' _ (by omega) (by omega))
    rwa [one_mul, sub_add_cancel] at this
  have h46 : Has Y 46 := ⟨_, v, cF, fun i h1 h2 => yF' i h1 (by rw [per_shf] at h2; push_cast at h2; omega)⟩
  have hN'' := hN' h46
  obtain ⟨x, hx⟩ : ∃ x, x = max (v₁ + 1) (v + per Y) := ⟨_, rfl⟩
  by_cases r2 : Rc a b (x + 61 * per f') (en q η)
  swap
  · have := cut_reaches R (a := a) (b := b) okq cV.1 (u := x + 61 * per f') (d := x + 61 * per f') (l := x + 69 * per f') (m := 15 * per f') (by rw [pV])
      (by rw [pV]; push_cast; omega) (fun i h5 h6 => by push_cast at h6; rw [on1 i (by omega) (by omega), yV' i (by omega) (by omega)])
    have := this.resolve_left r2
    rcases deep.2 with h | h
    · exact r2 (h.mono (by omega))
    · exact h (this.mono (by omega))
  have hon : On (T (S := S) (.pt a) (.pt b)) (tr Y 1 (shf f' c')) x (x + 61 * per (tr Y 1 (shf f' c'))) := fun i h1 h2 => by
    rw [pV] at h2; rw [on1 i (by omega) (by omega), yV' i (by omega) (by omega)]
  have kb : (Obj.pt b : Obj S).ck := trivial
  have l1 : Lv (shf f' c') (.pt b) = v₁ := by rw [Lv_shf R hf' (z := .pt b) trivial ob]; omega
  have l2 : Lv (shf f' c') (en q η) ≤ v₁ := by rw [eF, Lv_shf R hf okq oq]; exact s4
  have g1 := same_long R cF (u := .pt a) (b := .pt b) trivial kb ⟨trivial, trivial⟩ trivial cV (i := v) (x := x)
    (onb'.mono le_rfl (by rw [per_shf]; omega)) hon (by omega) (by omega)
  have g2 := same_long R cF (u := .pt a) (b := en q η) trivial (en_ck q η) (Off.shf (off_f hfX' hq η) c') aq cV (i := v) (x := x)
    (onq'.mono le_rfl (by rw [per_shf]; push_cast; omega)) (fun i h1 h2 => by
      have h3 := h2
      rw [pV] at h3; rw [r2 i (by omega)]; exact hon i h1 h2) (by omega) (by omega)
  exact fin (pp_en R hn (z := .inl b) (by simp) hq hfX' c' (ε := true) (ε' := η) (g2.trans g1.symm))

end EB
