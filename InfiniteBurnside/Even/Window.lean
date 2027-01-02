import InfiniteBurnside.Even.Gate

/-! A window on a later line fixes the reading. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V f f' : ℤ → S.E} {b b' : Obj S} {s s' : St S} {a a' : ℤ} {r : ℕ}

theorem cnt_cons {p : ℕ} (h : List ℕ) (hp : p ≤ r) : cnt r (p :: h) = cnt r h + if p = r then 1 else 0 := by
  unfold cnt
  rw [List.takeWhile_cons, if_pos (by simpa using hp), List.count_cons]
  by_cases h1 : p = r <;> simp [h1]

theorem Wi.two (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {w σ E : ℤ} (W : Wi X b Y Z 34 w σ E) (h0' : 0 ≤ σ + 23 * per Z)
    (hE : σ + 5 * per Y + 15 * per Z ≤ E) (m2 : ∀ Z' e', Mk Y 34 Z' e' → per Z' ≤ per Z) :
    ∀ s, Ch X b s → ¬ On (Pi X b) s.f s.a E := by
  intro t ht hlong
  have lo := W.lo
  have h0 := W.h0
  have hL := W.hL
  have hY := W.hY
  have hp := hY.1.pos
  have b1 := W.st.1.bound R hY
  have pZ := W.st.1.1.1.pos
  push_cast at b1
  set r := per Z with hr
  -- the first big piece
  obtain ⟨a₀, B₀, l0⟩ : ∃ a₀, Big Y r a₀ ∧ a₀ = σ + per Y := by
    refine ⟨_, ?_, rfl⟩
    have : Big Y r σ := ⟨Z, ⟨W.st.1.1, fun q h1 h2 => W.st.1.2 q h1 (by push_cast; exact h2), W.st.2⟩, rfl⟩
    have := this.sh hY.1 1; rwa [one_mul] at this
  have pl : ∀ f a, Str Y f a → per f ≤ r := fun f a h => m2 f a ⟨h.1, fun q h1 h2 => h.2.1 q h1 (by push_cast at h2; exact h2)⟩
  obtain ⟨Z₅, p5, m5⟩ := W.st.lap hY.1 5
  -- a current line that goes on until `E` begins late
  have piece : ∀ V a, Cur S V → a < σ + 5 * per Y → ¬ On (Pi X b) V a E := fun V a hV ha h => by
    have := stp R m5 (by norm_num) hV (g := max a (max 0 w)) (t := E) (by omega) (fun q h3 h4 => by
      have e1 := h q (by omega) h4
      rw [W.on q (by omega) h4] at e1; exact Option.some.inj e1)
    rw [p5] at this; omega
  have toS : ∀ f a, a₀ ≤ a → a ≤ a₀ + 3 * per Y → Str Y f a → Sg X (Pi X b) f a := fun f a h1 h2 h => by
    have := pl f a h
    exact (W.sg R hX hb o (by omega) (by omega) (by omega)).mpr h
  have ofS : ∀ f a, a₀ ≤ a → a ≤ a₀ + 3 * per Y → Sg X (Pi X b) f a → Str Y f a := fun f a h1 h2 h => by
    refine (W.sg R hX hb o (by omega) (by omega) ?_).mp h
    by_contra hc
    exact piece f a h.1 (by omega) (h.2.2.1.mono le_rfl (by omega))
  have far : a₀ + 3 * per Y < t.a := by
    by_contra hc
    exact piece t.f t.a ht.sg.1 (by omega) hlong
  have B₀' := B₀
  obtain ⟨f₀, s0, p0⟩ := B₀'
  obtain ⟨S₀, c0, a0, _⟩ := ht.all R (toS _ _ (by omega) (by omega) s0) (by omega)
  -- the number of earlier lines with the largest period
  have count : ∀ s, Ch X b s → a₀ ≤ s.a → s.a ≤ a₀ + 3 * per Y → cnt r s.h = cnt r S₀.h + Kn Y r a₀ s.a := by
    intro s hs
    induction hs with
    | ini x g h h1 =>
      intro l1 _
      have := h.2.2 _ _ c0.sg (by have := c0.sg.nn; omega)
      have := (Ch.ini x g h h1).eq R c0 (by simp only [St.ini] at l1 ⊢; omega)
      rw [this, a0, kn_self, add_zero]
    | nxt s x g h h1 h2 ih =>
      intro l1 l2
      simp only [St.nx] at l1 l2
      rcases lt_or_eq_of_le l1 with c | c
      · have l3 : a₀ ≤ s.a := by
          by_contra hc; have := h1.2.2 _ _ c0.sg (by omega); omega
        have l4 := h1.2.1
        have hs := ofS _ _ (by omega) (by omega) h.sg
        show cnt r (per s.f :: s.h) = cnt r S₀.h + Kn Y r a₀ x
        rw [cnt_cons _ (pl _ _ hs), ih l3 (by omega), kn_step l3 l4 (fun u h3 h4 ⟨g', h5, _⟩ => by
          have := h1.2.2 _ _ (toS _ _ (by omega) (by omega) h5) h3; omega)]
        have : (per s.f = r) ↔ Big Y r s.a := ⟨fun h => ⟨_, hs, h⟩, fun ⟨g', h5, h6⟩ => by rw [hs.uniq R h5]; exact h6⟩
        simp only [this]; ring
      · have := (Ch.nxt s x g h h1 h2).eq R c0 (by simp only [St.nx]; omega)
        rw [this, a0, kn_self, add_zero]
  -- the same gate one lap later
  have pos : 0 < Kn Y r a₀ (a₀ + per Y) := by
    unfold Kn; rw [Set.ncard_pos (kn_fin a₀ _)]; exact ⟨a₀, ⟨le_rfl, by omega⟩, B₀⟩
  refine EWords.tm_no_overlap _ pos (cnt r S₀.h) (fun i hi' => ?_)
  obtain ⟨a, ⟨f, h1, h2⟩, h3, h4, h5⟩ := kn_enum hY.1 B₀ i hi'
  have h1' := h1.tr hY.1 1
  rw [one_mul] at h1'
  obtain ⟨s, c1, a1, f1⟩ := ht.all R (toS _ _ (by omega) (by omega) h1) (by omega)
  obtain ⟨s', c1', a1', f1'⟩ := ht.all R (toS _ _ (by omega) (by omega) h1') (by omega)
  obtain ⟨x, g, N, L⟩ := ht.next R c1 (by omega)
  obtain ⟨x', g', N', L'⟩ := ht.next R c1' (by omega)
  have u1 := N.2.1
  have u2 := N'.2.1
  have v1 := N.2.2 _ _ c1'.sg (by omega)
  have h1'' := h1.tr hY.1 2
  have v2 := N'.2.2 _ _ (toS _ _ (by omega) (by omega) h1'') (by omega)
  have sg := ofS _ _ (by omega) (by omega) N.1
  have sg' := ofS _ _ (by omega) (by omega) N'.1
  have sgt := sg.tr hY.1 1
  rw [one_mul] at sgt
  have sgt' := sg'.tr hY.1 (-1)
  have w1 := N'.2.2 _ _ (toS _ _ (by omega) (by omega) sgt) (by omega)
  have w2 := N.2.2 _ _ (toS _ _ (by omega) (by omega) sgt') (by omega)
  have ex : x' = x + per Y := by omega
  subst ex
  have eg : g' = tr Y 1 g := sg'.uniq R sgt
  subst eg
  have pf : per s.f = r := by rw [f1]; exact h2
  have pf' : per s'.f = r := by rw [f1', per_tr]; exact h2
  have G := gate_per R hX hb o c1 c1' (by omega) (by rw [f1', f1]) N L N' L' (by rw [pf]; exact pl _ _ sg)
  have k1 := count s c1 (by omega) (by omega)
  have k2 := count s' c1' (by omega) (by omega)
  rw [a1, h5] at k1
  rw [a1', kn_per hY.1 h3, h5] at k2
  unfold St.g at G
  rw [pf, pf', k1, k2, ← add_assoc] at G
  by_contra hne
  cases h6 : EWords.tm (cnt r S₀.h + i) <;> cases h7 : EWords.tm (cnt r S₀.h + i + Kn Y r a₀ (a₀ + per Y)) <;>
    rw [h6, h7] at G hne <;> simp at G hne

/-- The three types of a later line, with the first start `σ` after `w`. `D` is the length that fixes a reading. -/
def KK (Y Z : ℤ → S.E) (w σ D : ℤ) : Prop := w < σ ∧ σ ≤ w + per Y ∧
  ((Sta Y 15 Z σ ∧ ¬ Has Y 34 ∧ D = σ - w + 4 * per Y + 15 * per Z) ∨
   (Sta Y 34 Z σ ∧ (∀ Z' e', Mk Y 34 Z' e' → per Z' ≤ per Z) ∧ D = σ - w + 5 * per Y + 15 * per Z) ∨
   (Sta Y 53 Z σ ∧ D = σ - w + per Y + 53 * per Z))

theorem kk_at (R : Rules S n) (hY : Ltr Y) (w : ℤ) : ∃ Z σ D, KK Y Z w σ D ∧ 8 * D ≤ 55 * per Y := by
  by_cases h1 : Has Y 53
  · obtain ⟨Z, e, h⟩ := h1
    obtain ⟨Z', σ, _, m, a, b⟩ := sta_at R hY h w
    have bd := m.1.bound R hY
    push_cast at bd
    exact ⟨Z', σ, _, ⟨a, b, Or.inr (Or.inr ⟨m, rfl⟩)⟩, by omega⟩
  by_cases h2 : Has Y 34
  · obtain ⟨m, ⟨Z₁, e₁, h1, h2⟩, hm⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ Z' e', Mk Y 34 Z' e' ∧ (per Z' : ℤ) = m)
      ⟨per Y, fun m hm => by obtain ⟨Z', e', h1, h2⟩ := hm; have := h1.bound R hY; push_cast at this; omega⟩
      (by obtain ⟨Z', e', h⟩ := h2; exact ⟨_, Z', e', h, rfl⟩)
    obtain ⟨Z', σ, p, m', a, b⟩ := sta_at R hY h1 w
    have bd := m'.1.bound R hY
    push_cast at bd
    exact ⟨Z', σ, _, ⟨a, b, Or.inr (Or.inl ⟨m', fun Z' e' h => by have := hm _ ⟨Z', e', h, rfl⟩; omega, rfl⟩)⟩, by omega⟩
  · obtain ⟨Z, e, h⟩ := hY.has R
    obtain ⟨Z', σ, _, m, a, b⟩ := sta_at R hY h w
    have bd := m.1.bound R hY
    push_cast at bd
    exact ⟨Z', σ, _, ⟨a, b, Or.inl ⟨m, h2, rfl⟩⟩, by omega⟩

/-- Two objects behind the same path, when the paths from the other end of `X` join at the place `u`, before an arc. -/
theorem win_set (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b') {y u A : ℤ} {g : ℤ → S.E}
    (hg : Lin S g) (h1 : On (pth X b) g A (A + 7 * per g)) (hu : u ≤ A) (hA : A + 7 * per g ≤ y) (hag : ∀ q < y, pth X b' q = pth X b q)
    (hL : Lv X b < y) (j : ∃ σ : ℤ, ∀ q ≥ u, pth (rvl X) b (q + σ) = pth X b q) (j' : ∃ σ : ℤ, ∀ q ≥ u, pth (rvl X) b' (q + σ) = pth X b' q) :
    cw X b ≤ u ∧ cw X b' = cw X b ∧ (∀ q < y - cw X b, Pi X b' q = Pi X b q) ∧ bt X b' = bt X b := by
  have pg := hg.pos
  have h1' : On (pth X b') g A (A + 7 * per g) := fun q h2 h3 => by rw [hag q (by omega)]; exact h1 q h2 h3
  have setup : ∀ b : Obj S, b.ok → Off X b → On (pth X b) g A (A + 7 * per g) → (∃ σ : ℤ, ∀ q ≥ u, pth (rvl X) b (q + σ) = pth X b q) →
      cw X b ≤ u ∧ (∀ q ≥ u, pth (rvl X) b (q + (cw (rvl X) b - cw X b)) = pth X b q) := by
    rintro b hb o h1 ⟨σ, h2⟩
    have C := cw_spec R hX.1 hb o
    obtain ⟨c1, c2⟩ := C.key R hX.1 hb o hg (x := A) (c := σ) h1 (fun q h3 h4 => by simp only; rw [h2 q (by omega)]; exact h1 q h3 h4)
    have w1 : cw X b ≤ u := by
      by_contra hc
      have := h2 (cw X b - 1) (by omega)
      rw [c1, show cw X b - 1 + (cw (rvl X) b - cw X b) = cw (rvl X) b - 1 by ring] at this
      exact C.ne this.symm
    exact ⟨w1, by rw [← c1]; exact h2⟩
  obtain ⟨w1, j1⟩ := setup b hb o h1 j
  obtain ⟨_, j2⟩ := setup b' hb' o' h1' j'
  set w := cw X b with hw
  set σ := cw (rvl X) b - w with hσ
  set σ' := cw (rvl X) b' - cw X b' with hσ'
  -- both paths from the other end agree, too
  have both : ∀ q < y + σ, pth (rvl X) b' q = pth (rvl X) b q := by
    have pX : ∀ b q, pth (rvl X) b q = T (S := S) (.nd X) b q := fun b q => by unfold pth; rw [rvl_rvl]
    have key := T_same R (u := .nd X) (v := b) (v' := b') hX.1 hb hb' o.1 o'.1 (hg.shf (-σ)) (x := A + σ) (c := σ' - σ)
      (m := 7 * per g) (by rw [per_shf])
      (fun q h3 h4 => by
        push_cast at h4
        have e1 := j1 (q - σ) (by omega)
        rw [pX, sub_add_cancel, h1 _ (by omega) (by omega)] at e1; rw [e1]; rfl)
      (fun q h3 h4 => by
        push_cast at h4
        have e1 := j2 (q - σ) (by omega)
        rw [pX, h1' _ (by omega) (by omega)] at e1
        simp only; rw [show q + (σ' - σ) = q - σ + σ' by ring, e1]; rfl)
    intro q hq
    by_cases c : q < A + σ + 7 * per g
    · rw [pX, pX]; exact (key.2 q (by push_cast; omega)).symm
    · have e1 := j1 (q - σ) (by omega)
      have e2 := j2 (q - σ) (by omega)
      rw [show q - σ + σ' = q by omega, hag _ (by omega), ← e1, sub_add_cancel] at e2
      exact e2
  have cl : Cl X b b' (y - w) := ⟨fun q hq => hag q (by omega), fun q hq => both q (by omega)⟩
  have bl : On (Pi X b) (shf g w) (A - w) (A - w + 7 * per (shf g w)) := fun q h2 h3 => by
    rw [per_shf] at h3
    rw [Pi_nn (by omega), h1 _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring
  have cc := cl.cw R hX.1 hb o hb' o' (hg.shf w) (by rw [per_shf]; omega) bl
  exact ⟨w1, cc.1, cl.pi R hX.1 hb o hb' o' (hg.shf w) (by rw [per_shf]; omega) bl,
    cl.bt R hX.1 hb o hb' o' cc (by omega) (Or.inl (by omega))⟩

/-- **Window.** Two objects behind the same window have the same reading. -/
theorem window (R : Rules S n) (hX : Cur S X) (hY : Ltr Y) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b') {w σ D y : ℤ}
    (hk : KK Y Z w σ D) (hon : On (pth X b) Y w y) (hy : w + D ≤ y) (hag : ∀ q < y, pth X b' q = pth X b q)
    {v : ℤ} (hv : Rd X b v) : Rd X b' v := by
  obtain ⟨lo, hi, hk⟩ := hk
  have pY := hY.1.pos
  obtain ⟨N, hN, st⟩ : ∃ N, 15 ≤ N ∧ Sta Y N Z σ := by
    rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨15, le_rfl, h⟩
    · exact ⟨34, by norm_num, h⟩
    · exact ⟨53, by norm_num, h⟩
  have pZ := st.1.1.1.pos
  have bd := (st.1.mono hN).bound R hY
  push_cast at bd
  have hy2 : σ + per Y + 53 * per Z ≤ y ∨ σ + 4 * per Y + 15 * per Z ≤ y := by
    rcases hk with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  have hys : σ + 15 * per Z ≤ y := by omega
  have hL := Lv_spec R hX.1 hb o
  have hon' : On (pth X b') Y w y := fun q h1 h2 => by rw [hag q h2]; exact hon q h1 h2
  -- `X` is left soon
  have l0 : Lv X b < σ + 15 * per Z := by
    by_contra hc
    have := stp R st hN hX (g := w) (t := σ + 15 * per Z) lo (fun q h1 h2 => by
      have e1 := hL.1 q (by omega)
      rw [hon q h1 (by omega)] at e1; exact Option.some.inj e1)
    omega
  have l0' : Lv X b' = Lv X b := (hL.agree (e := y) (by omega) hag).eq
  have join : ∀ b : Obj S, b.ok → Off X b → Lv X b < σ + 15 * per Z → ∀ {g : ℤ → S.E}, Lin S g → ∀ {x d l : ℤ}, Lv X b < d →
      (x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + 15 * per g ∧ l ≤ x + 15 * per g) →
      On (pth X b) g x (x + 15 * per g) → ∃ s : ℤ, ∀ q ≥ l, pth (rvl X) b (q + s) = pth X b q := by
    intro b hb o _ g hg x d l hd hc h
    have hL := Lv_spec R hX.1 hb o
    rcases T_cut R (u := .nd (rvl X)) (v := b) (w := .nd X) hX.1.rvl hb hX.1 o.2 (adm_rev R hX.1) o.1 hg (x := x)
      (m := 15 * per g) le_rfl (d := d) (l := l) (by push_cast; omega) (fun q h1 h2 => by
        push_cast at h2; exact h q h1 h2) with h | ⟨s, h⟩
    · exact absurd (by have := h _ hd; rw [T_line R hX.1] at this; exact this.symm) hL.2
    · exact ⟨s, fun q hq => by unfold pth; rw [rvl_rvl]; exact h q hq⟩
  obtain ⟨Z₁, p1, m1⟩ := st.lap hY.1 1
  rcases hk with ⟨hm, h34, hD⟩ | hk
  · -- no long runs
    obtain ⟨Z₂, p2, m2⟩ := st.lap hY.1 2
    have jn : ∀ b : Obj S, b.ok → Off X b → Lv X b < σ + 15 * per Z → On (pth X b) Y w y →
        ∃ s : ℤ, ∀ q ≥ σ + per Y + 11 * per Z, pth (rvl X) b (q + s) = pth X b q := fun b hb o h hon =>
      join b hb o h m1.1.1.1 (x := σ + 1 * per Y) (d := max (σ + 1 * per Y) (Lv X b + 1)) (by omega) (by rw [p1]; omega) (fun q h1 h2 => by
        rw [p1] at h2
        rw [hon q (by omega) (by omega), m1.1.2 q h1 (by
          have : (15 : ℤ) * per Z₁ ≤ N * per Z₁ := by have := Nat.mul_le_mul_right (per Z₁) hN; exact_mod_cast this
          rw [p1] at this ⊢; omega)])
    have h15 : (15 : ℤ) * per Z₂ ≤ N * per Z₂ := by have := Nat.mul_le_mul_right (per Z₂) hN; exact_mod_cast this
    obtain ⟨w1, w2, w3, w4⟩ := win_set R hX hb o hb' o' (y := y) (u := σ + per Y + 11 * per Z) (A := σ + 2 * per Y + 3 * per Z) m2.1.1.1
      (fun q h1 h2 => by
        rw [hon q (by omega) (by rw [p2] at h2; omega), m2.1.2 q (by omega) (by rw [p2] at h2 h15 ⊢; omega)])
      (by omega) (by rw [p2]; omega) hag (by omega) (jn b hb o l0 hon) (jn b' hb' o' (by omega) hon')
    have mkW : ∀ b : Obj S, b.ok → Off X b → cw X b = cw X b' → On (pth X b) Y w y → Lv X b = Lv X b' →
        ∀ s, Ch X b s → ¬ On (Pi X b) s.f s.a (y - cw X b') := by
      intro b hb o e1 hon e2
      have W : Wi X b (shf Y (cw X b')) (shf Z (cw X b')) 15 (w - cw X b') (σ - cw X b') (y - cw X b') :=
        ⟨hY.shf _, hm.shf _, le_rfl, fun q h1 h2 => by
          rw [Pi_nn (by omega), e1, hon _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring,
          by omega, by rw [per_shf, per_shf]; omega, by rw [per_shf]; omega⟩
      exact W.one R hX hb o (by rw [per_shf, per_shf]; omega) (fun h => h34 h.of_shf)
    exact rd_same R (E := y - cw X b') (fun q hq => w3 q (by omega)) w4 (mkW b hb o w2.symm hon l0'.symm) (mkW b' hb' o' rfl hon' rfl) hv
  -- a line with long runs
  obtain ⟨M, hM, stM, hDM⟩ : ∃ M, 34 ≤ M ∧ Sta Y M Z σ ∧ σ + per Y + 53 * per Z ≤ y := by
    rcases hk with ⟨h, _, h'⟩ | ⟨h, h'⟩
    · have bd := h.1.bound R hY
      push_cast at bd
      exact ⟨34, le_rfl, h, by omega⟩
    · exact ⟨53, by norm_num, h, by omega⟩
  have bM := (stM.1.mono hM).bound R hY
  push_cast at bM
  have jn : ∀ b : Obj S, b.ok → Off X b → Lv X b < σ + 15 * per Z → On (pth X b) Y w y →
      ∃ s : ℤ, ∀ q ≥ σ + 23 * per Z, pth (rvl X) b (q + s) = pth X b q := fun b hb o h hon => by
    obtain ⟨s, hs⟩ := join b hb o h (stM.1.mono hM).1.1 (x := max σ (Lv X b + 1)) (d := max σ (Lv X b + 1))
      (l := max σ (Lv X b + 1) + 8 * per Z) (by omega) (by omega) (fun q h1 h2 => by
        rw [hon q (by omega) (by omega), (stM.1.mono hM).2 q (by omega) (by push_cast; omega)])
    exact ⟨s, fun q hq => hs q (by omega)⟩
  obtain ⟨Z₁, p1, m1⟩ := stM.lap hY.1 1
  have m1' := m1.1.mono hM
  obtain ⟨w1, w2, w3, w4⟩ := win_set R hX hb o hb' o' (y := y) (u := σ + 23 * per Z) (A := σ + 1 * per Y) m1'.1.1
    (fun q h1 h2 => by
      rw [p1] at h2
      rw [hon q (by omega) (by omega), m1'.2 q h1 (by rw [p1]; push_cast; omega)])
    (by omega) (by rw [p1]; omega) hag (by omega) (jn b hb o l0 hon) (jn b' hb' o' (by omega) hon')
  rcases hk with ⟨hm, mx, hD⟩ | ⟨hm, hD⟩
  · have mkW : ∀ b : Obj S, b.ok → Off X b → cw X b = cw X b' → On (pth X b) Y w y → Lv X b = Lv X b' →
        ∀ s, Ch X b s → ¬ On (Pi X b) s.f s.a (y - cw X b') := by
      intro b hb o e1 hon e2
      have W : Wi X b (shf Y (cw X b')) (shf Z (cw X b')) 34 (w - cw X b') (σ - cw X b') (y - cw X b') :=
        ⟨hY.shf _, hm.shf _, by norm_num, fun q h1 h2 => by
          rw [Pi_nn (by omega), e1, hon _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring,
          by omega, by rw [per_shf, per_shf]; omega, by rw [per_shf]; omega⟩
      refine W.two R hX hb o (by rw [per_shf]; omega) (by rw [per_shf, per_shf]; omega) (fun Z' e' h => ?_)
      have := h.shf (-(cw X b'))
      rw [show shf (shf Y (cw X b')) (-(cw X b')) = Y by funext q; simp only [shf_apply]; congr 1; ring] at this
      have := mx _ _ this
      rwa [per_shf] at this ⊢
    exact rd_same R (E := y - cw X b') (fun q hq => w3 q (by omega)) w4 (mkW b hb o w2.symm hon l0'.symm) (mkW b' hb' o' rfl hon' rfl) hv
  · -- one long run
    obtain ⟨Z₂, p2, m2⟩ := hm.lap hY.1 1
    have on2 : On (pth X b) Z₂ (σ + 1 * per Y) (σ + 1 * per Y + 53 * per Z₂) := fun q h1 h2 => by
      rw [p2] at h2
      rw [hon q (by omega) (by omega), m2.1.2 q h1 (by rw [p2]; push_cast; exact h2)]
    have nS2 : ¬ SL X Z₂ := not_SL R hX hb o m2.1.1 (x := σ + 1 * per Y) (by omega) (on2.mono le_rfl (by omega))
    have hk : (Obj.nd Z₂).ck := m2.1.1
    obtain ⟨v₂, hv₂⟩ := rd_exists R hX hk (off_nd nS2)
    have nS3 : ¬ SL X (shf Z₂ (cw X b)) := fun h => nS2 (h.trans (SL.shf Z₂ _).symm)
    have hv₃ := rd_shf R hX m2.1.1 nS2 (cw X b) hv₂
    have l1 := long' R hX hb o (m2.1.1.shf (cw X b)) nS3 (x := σ + 1 * per Y - cw X b) (fun q h2 h3 => by
      rw [per_shf] at h3
      rw [Pi_nn (by omega), on2 _ (by omega) (by omega)]
      simp only [shf_apply]; congr 2; ring) hv₃
    have l2 := long' R hX hb' o' (m2.1.1.shf (cw X b)) nS3 (x := σ + 1 * per Y - cw X b) (fun q h2 h3 => by
      rw [per_shf] at h3
      rw [w3 q (by rw [p2] at h3; omega), Pi_nn (by omega), on2 _ (by omega) (by omega)]
      simp only [shf_apply]; congr 2; ring) hv₃
    rw [hv.uniq R l1]; exact l2

/-- Seven laps of a later line fix the reading on every line `X` from which the path comes. -/
theorem window' (R : Rules S n) (hX : Cur S X) (hY : Ltr Y) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b') {w y : ℤ}
    (hon : On (pth X b) Y w y) (hy : 8 * w + 55 * per Y ≤ 8 * y) (hag : ∀ q < y, pth X b' q = pth X b q)
    {v : ℤ} (hv : Rd X b v) : Rd X b' v := by
  obtain ⟨Z, σ, D, hk, hD⟩ := kk_at R hY w
  exact window R hX hY hb o hb' o' hk hon (by omega) hag hv

end EB
