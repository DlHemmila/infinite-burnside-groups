import InfiniteBurnside.Even.Exch

/-! Preparations for the fork rule: readings of points that follow a path for some time. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

/-- The tie `X` comes before the piece `W`. -/
def InA (u v : OO S) (W : List S.E) (X : OO S) : Prop :=
  (rot R hn).Tie u v X ∧ ∃ A₁ B₁, RR R hn X v = A₁ ++ W.map NE.old ++ B₁

/-- Equal readings at any ends and for any parametrization give equal readings. -/
theorem pp_en {X : Ln S} {z z' : OO S} (hz : z ≠ .inr X) (hz' : z' ≠ .inr X) {f : ℤ → S.E} (hf : f = rp X ∨ f = rvl (rp X)) (c : ℤ)
    {ε ε' : Bool} (h : vv (shf f c) (en z' ε') = vv (shf f c) (en z ε)) : (rot R hn).p (.inr X) z' = (rot R hn).p (.inr X) z := by
  have hX := rp_cur X
  have cf : Cur S f := by rcases hf with rfl | rfl; exact hX; exact hX.rvl
  rw [vv_shf R cf (en_ck z ε) (off_f hf hz ε), vv_shf R cf (en_ck z' ε') (off_f hf hz' ε')] at h
  have : vv (rp X) (toO z') = vv (rp X) (toO z) := by
    rw [← vv_en R hz ε, ← vv_en R hz' ε']
    rcases hf with rfl | rfl
    · omega
    · rw [vv_rvl R hX (en_ck z ε) (off_en hz ε), vv_rvl R hX (en_ck z' ε') (off_en hz' ε')] at h; omega
  show rd _ _ = rd _ _
  rw [this]

/-- `o` follows the path from `a` to `b` up to the place `x`. -/
def Rc (a b : G) (x : ℤ) (o : Obj S) : Prop := ∀ q < x, T (.pt a) o q = T (S := S) (.pt a) (.pt b) q

theorem Rc.mono {a b : G} {x y : ℤ} {o : Obj S} (h : Rc a b y o) (hxy : x ≤ y) : Rc a b x o := fun q hq => h q (by omega)

/-- If a piece of a later line lies on the path from an end of `X` to `b`, all objects that follow the path from `a` to `b`
long enough on this piece have the same reading on `X`. -/
theorem head_read {a b : G} {Y : ℤ → S.E} (hY : Ltr Y) {w w₁ : ℤ} (on1 : On (T (.pt a) (.pt b)) Y w w₁)
    {X : Ln S} {f : ℤ → S.E} (hf : Cur S f) (hfX : f = rp X ∨ f = rvl (rp X)) {s : ℤ}
    (hs : ∀ q ≥ w, pth f (.pt b) (q + s) = T (.pt a) (.pt b) q)
    {Z : ℤ → S.E} {σ D ℓ : ℤ} (hk : KK Y Z w σ D) (hℓ : w + D ≤ ℓ) (hℓ' : ℓ ≤ w₁) {y : OO S} (hy : y ≠ .inr X) {η : Bool}
    (hag : Rc a b ℓ (en y η)) : (rot R hn).p (.inr X) y = (rot R hn).p (.inr X) (.inl b) := by
  have pY := hY.1.pos
  have ob : Off f (.pt b) := ⟨trivial, trivial⟩
  have oy := off_f hfX hy η
  have kb : (Obj.pt b : Obj S).ck := trivial
  obtain ⟨m7, h7⟩ : Mk Y 7 Z σ ∧ σ + 7 * per Z ≤ w + D := by
    have pZ : 0 < per Z := by rcases hk.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.1.1.1.pos
    rcases hk.2.2 with ⟨h, _, e⟩ | ⟨h, _, e⟩ | ⟨h, e⟩ <;> exact ⟨h.1.mono (by norm_num), by omega⟩
  have hk0 := hk
  obtain ⟨k1, k2, _⟩ := hk0
  have pZ := m7.1.1.pos
  have mz := m7.2
  push_cast at mz
  -- the path from the end of `f` to `y`
  have ex := T_ex R (u := .nd (rvl f)) (v := .pt b) (u' := .pt a) (v' := en y η) hf.1.rvl trivial trivial (en_ok y η) ob.2
    (by cases en y η <;> trivial) oy.2 (m7.1.1.shf (-s)) (x := σ + s) (c := -s) (m := 7 * per Z) (by rw [per_shf])
    (fun q q1 q2 => by
      push_cast at q2
      have e1 := hs (q - s) (by omega)
      unfold pth at e1
      rw [sub_add_cancel, on1 _ (by omega) (by omega), mz _ (by omega) (by omega)] at e1
      rw [e1]; simp only [shf_apply]; congr 2)
    (fun q q1 q2 => by
      push_cast at q2
      simp only
      rw [hag _ (by omega), on1 _ (by omega) (by omega), mz _ (by omega) (by omega)]; rfl)
  have ag : ∀ q < ℓ + s, pth f (en y η) q = pth f (.pt b) q := fun q hq => by
    by_cases c : q < σ + s + 7 * per Z
    · unfold pth; exact ex.1 q (by push_cast; omega)
    · have e1 := ex.2 q (by omega)
      have e2 := hs (q - s) (by omega)
      rw [sub_add_cancel] at e2
      rw [e2]; unfold pth; rw [e1, hag _ (by omega)]; rfl
  have hk' : KK (shf Y (-s)) (shf Z (-s)) (w + s) (σ + s) D := by
    obtain ⟨_, _, h⟩ := hk
    have st : ∀ N, Sta Y N Z σ → Sta (shf Y (-s)) N (shf Z (-s)) (σ + s) := fun N h => by
      have := h.shf (-s); rwa [sub_neg_eq_add] at this
    refine ⟨by omega, by rw [per_shf]; omega, ?_⟩
    rw [per_shf, per_shf]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩
    · exact Or.inl ⟨st _ h1, fun h => h2 h.of_shf, by omega⟩
    · refine Or.inr (Or.inl ⟨st _ h1, fun Z' e' h => ?_, by omega⟩)
      have := h.shf s
      rw [show shf (shf Y (-s)) s = Y by funext q; simp only [shf_apply]; congr 1; ring] at this
      have := h2 _ _ this; rwa [per_shf] at this
    · exact Or.inr (Or.inr ⟨st _ h1, by omega⟩)
  have k := window R hf (hY.shf (-s)) (b := .pt b) (b' := en y η) trivial ob (en_ok y η) oy hk' (y := ℓ + s) (fun q q1 q2 => by
    have e2 := hs (q - s) (by omega)
    rw [sub_add_cancel] at e2
    rw [e2, on1 _ (by omega) (by omega)]; rfl) (by omega) ag (vv_rd R hf kb ob)
  have z0 : shf f 0 = f := by funext q; simp
  exact pp_en R hn (z := .inl b) (by simp) hy hfX 0 (ε := true) (by rw [z0]; exact vv_eq R k)

/-- The case of a run that starts before the piece. -/
theorem early_read {a b : G} {Y : ℤ → S.E} (hY : Ltr Y) {w w₁ : ℤ} (on1 : On (T (.pt a) (.pt b)) Y w w₁)
    {X : Ln S} {f : ℤ → S.E} (hf : Cur S f) (hfX : f = rp X ∨ f = rvl (rp X)) {c v₀ : ℤ}
    (r1 : v₀ + 7 * per f ≤ Lv f (.pt b) - c) (r2 : ∀ q, v₀ ≤ q → q + c < Lv f (.pt b) → T (.pt a) (.pt b) q = some (f (q + c)))
    {Z : ℤ → S.E} {σ D ℓ : ℤ} (hk : KK Y Z w σ D) (h0 : v₀ ≤ w)
    (hℓ : w + D ≤ ℓ) (hℓ' : ℓ ≤ w₁) {y : OO S} (hy : y ≠ .inr X) {η : Bool} (hag : Rc a b ℓ (en y η)) :
    (rot R hn).p (.inr X) y = (rot R hn).p (.inr X) (.inl b) := by
  have ex := T_ex R (u := .nd (rvl f)) (v := .nd f) (u' := .pt a) (v' := .pt b) hf.1.rvl hf.1 trivial trivial (adm_rev R hf.1) trivial
    (show Adm (.nd (rvl f)) (.pt b) from trivial) hf.1 (x := v₀ + c) (c := -c) (m := 7 * per f) le_rfl (fun q _ _ => T_line R hf.1 q)
    (fun q q1 q2 => by
      push_cast at q2
      simp only; rw [r2 _ (by omega) (by omega)]; congr 2; ring)
  refine head_read R hn hY on1 hf hfX (s := c) (fun q hq => ?_) hk hℓ hℓ' hy hag
  unfold pth; rw [ex.2 _ (by omega)]; congr 1; ring

/-- A tie before `W` has the same reading for all objects that follow the path long enough. -/
theorem inA_read {a b : G} (hab : (.inl a : OO S) ≠ .inl b) (ht : (rot R hn).Tight (.inl a) (.inl b)) {Y : ℤ → S.E} (hY : Ltr Y)
    {c₀ : ℤ} {m : ℕ} (hm : 7 * per Y ≤ m)
    {X : OO S} (hX : InA R hn (.inl a) (.inl b) (seg Y c₀ m) X) {w : ℤ} (hw : Pl (T (.pt a) (.pt b)) (seg Y c₀ m) w)
    {Z : ℤ → S.E} {σ D ℓ : ℤ} (hk : KK (shf Y (c₀ - w)) Z w σ D)
    (hℓ : w + D ≤ ℓ) (hℓ' : ℓ ≤ w + m) {y : OO S} (hy : y ≠ X) {η : Bool} (hag : Rc a b ℓ (en y η)) :
    (rot R hn).p X y = (rot R hn).p X (.inl b) := by
  obtain ⟨hT, A₁, B₁, hA⟩ := hX
  obtain ⟨X₀, rfl⟩ := hT.1
  have hB := seg_blk hY.1 c₀ hm
  have hX := rp_cur X₀
  have gX := gd_of R hn (tie_halves R hn ht hT).2 hT.2.2.1 hB hA
  obtain ⟨x₀, hx₀⟩ := gX.1 false true
  have hx₀ : Pl (T (.nd (rvl (rp X₀))) (.pt b)) (seg Y c₀ m) x₀ := hx₀
  have be := blk_end R (u := .pt a) (v := .pt b) (u' := .nd (rvl (rp X₀))) trivial trivial hX.1.rvl trivial trivial hB hw hx₀
  exact head_read R hn (hY.shf (c₀ - w)) (blk_on hw) hX (Or.inl rfl) (s := x₀ - w) (fun q hq => be q hq) hk hℓ hℓ' hy hag

/-- Both paths to the ends of `X` follow the path from `a` to `b` up to the place `E₀`. -/
def Byd (a b : G) (E₀ : ℤ) (X : OO S) : Prop := ∀ η, Rc a b E₀ (en X η)

/-- No tie before `W` is beyond a block of `W`. -/
theorem byd_a (R : Rules S n) (hn : 239 < n) {a b : G} (ht : (rot R hn).Tight (.inl a) (.inl b)) {W M : List S.E} (hM : Blk S M) (hMW : M <:+: W) (hW : Blk S W)
    {E₀ x : ℤ} (hx : Pl (T (.pt a) (.pt b)) M x) (hE : x + M.length ≤ E₀)
    {X : OO S} (hX : InA R hn (.inl a) (.inl b) W X) : ¬ Byd a b E₀ X := by
  intro hb
  obtain ⟨hT, A₁, B₁, hA⟩ := hX
  have g1 := (gd_of R hn (tie_halves R hn ht hT).2 hT.2.2.1 hW hA).sub hMW ⟨M, hM, List.infix_rfl⟩
  refine gd_noret R (u := .inl a) (X := X) (v := .inl b) hT.2.1.symm hT.2.2.1 hM ⟨fun ε η => ⟨x, ?_⟩, ⟨M, hM, List.infix_rfl⟩⟩ g1
  have := hx.congr (k := 0) (t' := T (.pt a) (en X η)) (fun q _ h2 => by rw [add_zero]; exact hb η q (by omega))
  rwa [add_zero] at this

/-- What is reached through a line beyond `E₀` is beyond `E₀`. -/
theorem byd_b (R : Rules S n) (hn : 239 < n) {a b : G} {E₀ : ℤ} {X y : OO S} (hX : (rot R hn).L X) (hb : Byd a b E₀ X) (hy : y ≠ X) (hay : (.inl a : OO S) ≠ y)
    (hd : 239 < (rot R hn).d X (.inl a) y) : Byd a b E₀ y := by
  obtain ⟨X₀, rfl⟩ := hX
  intro η q hq
  obtain ⟨f, hf, hfX, hr⟩ := runs R hn (u := .inl a) (v := y) (X := X₀) (by simp) hy hay hd
  obtain ⟨r1, c, r2, r3, _⟩ := hr true η
  have r1 : 36 * (per f : ℤ) ≤ Lv f (en y η) - Rv f (.pt a) := r1
  have r2 : ∀ q, Rv f (.pt a) ≤ q + c → q + c < Lv f (en y η) → T (.pt a) (en y η) q = some (f (q + c)) := r2
  have r3 : ∀ q, q + c < Lv f (en y η) → T (.pt a) (en y η) q = T (.pt a) (.nd f) q := r3
  have pf := hf.1.pos
  have oa : Off f (.pt a) := ⟨trivial, trivial⟩
  obtain ⟨⟨ε, hε⟩, ε', hε'⟩ := ends_of hfX
  have b1 : ∀ q < E₀, T (.pt a) (.nd f) q = T (S := S) (.pt a) (.pt b) q := fun q hq => by rw [← hε]; exact hb ε q hq
  have b2 : ∀ q < E₀, T (.pt a) (.nd (rvl f)) q = T (S := S) (.pt a) (.pt b) q := fun q hq => by rw [← hε']; exact hb ε' q hq
  have bs := bf_spec R (u := .pt a) trivial hf.1 oa
  have h1 : E₀ ≤ bf (.pt a) f := by
    by_contra hc
    exact bs.2 ((b1 _ (by omega)).trans (b2 _ (by omega)).symm)
  have h2 := after_a R (u := .pt a) trivial hf.1 oa (x := Rv f (.pt a) - c) (c := c) bs (m := 7 * per f) le_rfl (fun q q1 q2 => by
    push_cast at q2; rw [← r3 q (by omega)]; exact r2 q (by omega) (by omega))
  push_cast at h2
  rw [r3 q (by omega)]; exact b1 q hq

end EB
