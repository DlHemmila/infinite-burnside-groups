import InfiniteBurnside.Even.Markers

/-! The common end `Pi X z` of the two paths from the ends of `X` to an object `z`. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

theorem inv_inj (S : PathSys G) : Function.Injective S.inv := fun a b h => by
  have := congrArg S.inv h; rwa [S.inv_inv, S.inv_inv] at this

theorem map_inv_inj {x y : Option S.E} (h : x.map S.inv = y.map S.inv) : x = y :=
  Option.map_injective (inv_inj S) h

/-- `pth X z` is the reverse of the path from `z`, with the shift `s`. -/
def Bk (X : ℤ → S.E) (z : Obj S) (s : ℤ) : Prop := ∀ q, pth X z q = (T z (.nd (rvl X)) (s - q)).map S.inv

theorem Bk.uniq (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Lin S X) (hz : z.ok) (o : Off X z) {s s' : ℤ}
    (h : Bk X z s) (h' : Bk X z s') : s = s' := by
  obtain ⟨q₀, c, ht⟩ := T_tail R (u := z) hz hX.rvl o.2.symm
  have := R.noshift hX.rvl (c := s' - s) (x := q₀ + c + (s' - s).natAbs) (fun q hq _ => by
    have e1 := h (s - (q - c))
    rw [h' (s - (q - c)), show s - (s - (q - c)) = q - c by ring, show s' - (s - (q - c)) = q - c + (s' - s) by ring] at e1
    have e2 := map_inv_inj e1
    rw [ht _ (by omega), ht _ (by omega)] at e2
    have := Option.some.inj e2
    rw [show q - c + (s' - s) + c = q + (s' - s) by ring, show q - c + c = q by ring] at this; exact this)
  omega

/-- The common end starts at the place `w` of `pth X z` and at the place `w'` of `pth (rvl X) z`. -/
def Com (X : ℤ → S.E) (z : Obj S) (w w' : ℤ) : Prop :=
  ∃ s s' b, Bk X z s ∧ Bk (rvl X) z s' ∧ Dif (T z (.nd X)) (T z (.nd (rvl X))) b ∧ w = s - b + 1 ∧ w' = s' - b + 1

variable {X : ℤ → S.E} {z z' : Obj S} {w w' v v' : ℤ}

theorem com_exists (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) : ∃ w w', Com X z w w' := by
  obtain ⟨s, hs⟩ := T_rev R (u := z) (v := .nd (rvl X)) hz hX.rvl o.2.symm
  obtain ⟨s', hs'⟩ := T_rev R (u := z) (v := .nd X) hz hX o.1.symm
  obtain ⟨b, hb⟩ := bf_exists R (u := z) hz hX o
  exact ⟨_, _, s, s', b, hs, fun q => by unfold pth; rw [rvl_rvl]; exact hs' q, hb, rfl, rfl⟩

theorem Com.uniq (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (h : Com X z w w') (h' : Com X z v v') :
    w = v ∧ w' = v' := by
  obtain ⟨s, s', b, h1, h2, h3, rfl, rfl⟩ := h
  obtain ⟨t, t', d, k1, k2, k3, rfl, rfl⟩ := h'
  have e1 := h1.uniq R hX hz o k1
  have e2 := h2.uniq R hX.rvl hz o.rvl k2
  have e3 := h3.uniq k3
  omega

theorem Com.rv (h : Com X z w w') : Com (rvl X) z w' w := by
  obtain ⟨s, s', b, h1, h2, h3, rfl, rfl⟩ := h
  exact ⟨s', s, b, h2, by rwa [rvl_rvl], by rw [rvl_rvl]; exact h3.symm, rfl, rfl⟩

theorem Com.eq (h : Com X z w w') {q : ℤ} (hq : w ≤ q) : pth X z q = pth (rvl X) z (q + (w' - w)) := by
  obtain ⟨s, s', b, h1, h2, h3, rfl, rfl⟩ := h
  rw [h1, h2, rvl_rvl, h3.1 _ (by omega)]; congr 2; ring

theorem Com.ne (h : Com X z w w') : pth X z (w - 1) ≠ pth (rvl X) z (w' - 1) := by
  obtain ⟨s, s', b, h1, h2, h3, rfl, rfl⟩ := h
  rw [h1, h2, rvl_rvl, show s - (s - b + 1 - 1) = b by ring, show s' - (s' - b + 1 - 1) = b by ring]
  exact fun e => h3.2 (map_inv_inj e).symm

/-- A common block lies on the common end. -/
theorem Com.key (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (h : Com X z w w') {g : ℤ → S.E} (hg : Lin S g)
    {x c : ℤ} (h1 : On (pth X z) g x (x + 7 * per g)) (h2 : On (fun q => pth (rvl X) z (q + c)) g x (x + 7 * per g)) :
    c = w' - w ∧ w ≤ x := by
  obtain ⟨s, s', b, k1, k2, h3, rfl, rfl⟩ := h
  have hp := hg.pos
  have := T_same R (u := z) (v := .nd (rvl X)) (v' := .nd X) hz hX.rvl hX o.2.symm o.1.symm (hg.rvl.shf (-1 - s))
    (x := s - x + 1 - 7 * per g) (c := s' - s - c) (m := 7 * per g) (by rw [per_shf, per_rvl])
    (fun q hq hq' => by
      push_cast at hq'
      have e1 := h1 (s - q) (by omega) (by omega)
      rw [k1, show s - (s - q) = q by ring] at e1
      have e2 := congrArg (Option.map S.inv) e1
      rw [Option.map_map, show S.inv ∘ S.inv = id from funext S.inv_inv, Option.map_id, id] at e2
      rw [e2]; simp only [Option.map_some, shf_apply, rvl_apply]; congr 3; ring)
    (fun q hq hq' => by
      push_cast at hq'
      have e1 := h2 (s - q) (by omega) (by omega)
      simp only at e1
      rw [k2, rvl_rvl, show s' - (s - q + c) = q + (s' - s - c) by ring] at e1
      have e2 := congrArg (Option.map S.inv) e1
      rw [Option.map_map, show S.inv ∘ S.inv = id from funext S.inv_inv, Option.map_id, id] at e2
      simp only; rw [e2]; simp only [Option.map_some, shf_apply, rvl_apply]; congr 3; ring)
  refine ⟨by omega, ?_⟩
  have hb : s - x + 1 ≤ b := by
    by_contra hc
    exact h3.2 (this.2 b (by push_cast; omega)).symm
  omega

/-- Objects with the same paths up to a common block have the same common end up to there. -/
theorem Com.cong (R : Rules S n) (hX : Lin S X) (hz' : z'.ok) (o' : Off X z') (h : Com X z w w') (h' : Com X z' v v')
    {e : ℤ} (h1 : ∀ q < e, pth X z' q = pth X z q) (h2 : ∀ q < e + (w' - w), pth (rvl X) z' q = pth (rvl X) z q)
    {g : ℤ → S.E} (hg : Lin S g) {x : ℤ} (hx : w ≤ x) (he : x + 7 * per g ≤ e) (hb : On (pth X z) g x (x + 7 * per g)) :
    v = w ∧ v' = w' := by
  have hp := hg.pos
  obtain ⟨k1, k2⟩ := h'.key R hX hz' o' hg (x := x) (c := w' - w) (fun q hq hq' => by rw [h1 q (by omega)]; exact hb q hq hq')
    (fun q hq hq' => by simp only; rw [h2 _ (by omega), ← h.eq (by omega)]; exact hb q hq hq')
  rcases lt_trichotomy v w with c | c | c
  · exfalso
    have e1 := h'.eq (q := w - 1) (by omega)
    rw [h1 _ (by omega), h2 _ (by omega), show w - 1 + (v' - v) = w' - 1 by omega] at e1
    exact h.ne e1
  · omega
  · exfalso
    have e1 := h.eq (q := v - 1) (by omega)
    rw [← h1 _ (by omega), ← h2 _ (by omega), show v - 1 + (w' - w) = v' - 1 by omega] at e1
    exact h'.ne e1

open Classical in
noncomputable def cw (X : ℤ → S.E) (z : Obj S) : ℤ := if h : ∃ w w', Com X z w w' then h.choose else 0

theorem Com.cw (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (h : Com X z w w') : cw X z = w := by
  have ex : ∃ w w', Com X z w w' := ⟨w, w', h⟩
  unfold EB.cw; rw [dif_pos ex]; exact (ex.choose_spec.choose_spec.uniq R hX hz o h).1

theorem cw_spec (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) : Com X z (cw X z) (cw (rvl X) z) := by
  obtain ⟨w, w', h⟩ := com_exists R hX hz o
  rw [h.cw R hX hz o, h.rv.cw R hX.rvl hz o.rvl]; exact h

/-- The common end, as a path that starts at the place 0. -/
noncomputable def Pi (X : ℤ → S.E) (z : Obj S) (q : ℤ) : Option S.E := if 0 ≤ q then pth X z (cw X z + q) else none

theorem Pi_nn {q : ℤ} (h : 0 ≤ q) : Pi X z q = pth X z (cw X z + q) := by unfold Pi; rw [if_pos h]
theorem Pi_neg {q : ℤ} (h : q < 0) : Pi X z q = none := by unfold Pi; rw [if_neg (by omega)]
theorem Pi_some {q : ℤ} {e : S.E} (h : Pi X z q = some e) : 0 ≤ q := by
  by_contra hc; rw [Pi_neg (by omega)] at h; cases h

theorem Pi_rvl (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) : Pi (rvl X) z = Pi X z := by
  funext q
  by_cases h : 0 ≤ q
  · rw [Pi_nn h, Pi_nn h, (cw_spec R hX hz o).eq (by omega)]; congr 1; ring
  · rw [Pi_neg (by omega), Pi_neg (by omega)]

theorem Lvs.agree {X : ℤ → S.E} {z z' : Obj S} {L e : ℤ} (h : Lvs X z L) (he : L < e)
    (h1 : ∀ q < e, pth X z' q = pth X z q) : Lvs X z' L :=
  ⟨fun q hq => by rw [h1 q (by omega)]; exact h.1 q hq, by rw [h1 L he]; exact h.2⟩

/-- The first place of the common end where at least one of the two rays of `X` has ended. -/
noncomputable def md (X : ℤ → S.E) (z : Obj S) : ℤ := max 0 (min (Lv X z - cw X z) (Lv (rvl X) z - cw (rvl X) z))

/-- The ray of `X`, cut at this place. -/
noncomputable def Lc (X : ℤ → S.E) (z : Obj S) : ℤ := min (Lv X z) (cw X z + md X z)

/-- Twice the position of `z` on `X`, in edges. It depends only on the part of the paths before the place `md`. If only one ray
has been left alone, this ray decides. -/
noncomputable def bt (X : ℤ → S.E) (z : Obj S) : ℤ :=
  if - (Lc X z + Lc (rvl X) z) ≤ 4 * per X + 1 then Lc X z - Lc (rvl X) z
  else if Lc X z = Lv X z then 2 * Lv X z + 4 * per X + 1 else - (2 * Lv (rvl X) z + 4 * per X + 1)

theorem md_rvl : md (rvl X) z = md X z := by unfold md; rw [rvl_rvl, min_comm]

theorem bt_rvl (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) : bt (rvl X) z = - bt X z := by
  have h := (LR R hX hz o).2
  unfold Rv at h
  have e : Lc X z = Lv X z ∨ Lc (rvl X) z = Lv (rvl X) z := by unfold Lc; rw [md_rvl]; unfold md; omega
  unfold bt; rw [rvl_rvl, per_rvl]
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- The piece that is cut off has at most seven laps. -/
theorem Lc_cut (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) : Lc X z ≤ Lv X z ∧ Lv X z ≤ Lc X z + 7 * per X := by
  refine ⟨min_le_left _ _, ?_⟩
  by_contra hc
  have p := hX.1.pos
  have C := cw_spec R hX.1 hz o
  have hL := Lv_spec R hX.1 hz o
  have m0 : 0 ≤ md X z := le_max_left _ _
  have e1 : Lc X z = cw X z + md X z := by unfold Lc at hc ⊢; omega
  have e2 : Lv (rvl X) z ≤ cw (rvl X) z + md X z := by
    by_contra h; unfold md at e1 h; omega
  refine not_SL R hX.rvl hz o.rvl (V := shf X (cw X z - cw (rvl X) z)) (hX.shf _) (x := cw (rvl X) z + md X z + 1) (by omega) (fun q h1 h2 => ?_)
    ((SL.rvl X).symm.trans (SL.shf X _))
  rw [per_shf] at h2
  have := C.eq (q := q + (cw X z - cw (rvl X) z)) (by omega)
  rw [show q + (cw X z - cw (rvl X) z) + (cw (rvl X) z - cw X z) = q by ring] at this
  rw [← this, hL.1 _ (by omega)]; rfl

/-- The position is close to both rays. -/
theorem bt_bd (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) :
    bt X z ≤ 2 * Lv X z + 4 * per X + 1 ∧ 2 * Rv X z - 4 * per X - 1 ≤ bt X z ∧
      2 * Lv X z - 14 * per X ≤ bt X z ∧ bt X z ≤ 2 * Rv X z + 14 * per X := by
  have h := LR R hX.1 hz o
  have c1 := Lc_cut R hX hz o
  have c2 := Lc_cut R hX.rvl hz o.rvl
  rw [per_rvl] at c2
  have e : Lc X z = Lv X z ∨ Lc (rvl X) z = Lv (rvl X) z := by unfold Lc; rw [md_rvl]; unfold md; omega
  have p := hX.1.pos
  unfold Rv at h ⊢
  unfold bt
  split
  · omega
  · split <;> omega

/-- The two paths to `z'` agree with those to `z` up to the place `e` of the common end of `z`. -/
def Cl (X : ℤ → S.E) (z z' : Obj S) (e : ℤ) : Prop :=
  (∀ q < cw X z + e, pth X z' q = pth X z q) ∧ (∀ q < cw (rvl X) z + e, pth (rvl X) z' q = pth (rvl X) z q)

theorem Cl.cw (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (hz' : z'.ok) (o' : Off X z') {e : ℤ} (h : Cl X z z' e)
    {g : ℤ → S.E} (hg : Lin S g) {x : ℤ} (he : x + 7 * per g ≤ e) (hb : On (Pi X z) g x (x + 7 * per g)) :
    EB.cw X z' = EB.cw X z ∧ EB.cw (rvl X) z' = EB.cw (rvl X) z := by
  have hp := hg.pos
  have hx := Pi_some (hb x le_rfl (by omega))
  refine (cw_spec R hX hz o).cong R hX hz' o' (cw_spec R hX hz' o') (e := EB.cw X z + e) h.1
    (fun q hq => h.2 q (by omega)) (hg.shf (- EB.cw X z)) (x := EB.cw X z + x) (by omega) (by rw [per_shf]; omega) (fun q hq hq' => ?_)
  rw [per_shf] at hq'
  have := hb (q - EB.cw X z) (by omega) (by omega)
  rw [Pi_nn (by omega), show EB.cw X z + (q - EB.cw X z) = q by ring] at this
  rw [this, shf_apply]; rfl

theorem Cl.bt (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (hz' : z'.ok) (o' : Off X z') {e : ℤ} (h : Cl X z z' e)
    (hc : EB.cw X z' = EB.cw X z ∧ EB.cw (rvl X) z' = EB.cw (rvl X) z) (he : 0 < e)
    (h1 : Lv X z < EB.cw X z + e ∨ Lv (rvl X) z < EB.cw (rvl X) z + e) : EB.bt X z' = EB.bt X z := by
  have key : ∀ {X : ℤ → S.E}, Lin S X → Off X z → Off X z' → (∀ q < EB.cw X z + e, pth X z' q = pth X z q) →
      (Lv X z < EB.cw X z + e → Lv X z' = Lv X z) ∧ (EB.cw X z + e ≤ Lv X z → EB.cw X z + e ≤ Lv X z') := by
    intro X hX o o' h
    refine ⟨fun h1 => ((Lv_spec R hX hz o).agree h1 h).eq, fun h1 => ?_⟩
    by_contra h2
    have := ((Lv_spec R hX hz' o').agree (z' := z) (e := EB.cw X z + e) (by omega) (fun q hq => (h q hq).symm)).eq
    omega
  have a1 := key hX o o' h.1
  have a2 := key hX.rvl o.rvl o'.rvl h.2
  have hm : md X z' = md X z ∧ md X z < e := by unfold md; rw [hc.1, hc.2]; omega
  have l1 : Lc X z' = Lc X z ∧ (Lc X z' = Lv X z' ↔ Lc X z = Lv X z) ∧ (Lc X z = Lv X z → Lv X z' = Lv X z) := by
    unfold Lc; rw [hm.1, hc.1]; omega
  have l2 : Lc (rvl X) z' = Lc (rvl X) z ∧ (Lc (rvl X) z = Lv (rvl X) z → Lv (rvl X) z' = Lv (rvl X) z) := by
    unfold Lc; rw [md_rvl, md_rvl, hm.1, hc.2]; omega
  have e0 : Lc X z = Lv X z ∨ Lc (rvl X) z = Lv (rvl X) z := by unfold Lc; rw [md_rvl]; unfold md; omega
  unfold EB.bt
  rw [l1.1, l2.1]
  by_cases c1 : - (Lc X z + Lc (rvl X) z) ≤ 4 * per X + 1
  · rw [if_pos c1, if_pos c1]
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : Lc X z = Lv X z
    · rw [if_pos c2, if_pos (by rw [c2]; exact (l1.2.2 c2).symm), l1.2.2 c2]
    · rw [if_neg c2, if_neg (fun h => c2 (l1.2.1.mp (l1.1.trans h))), l2.2 (e0.resolve_left c2)]

theorem Cl.pi (R : Rules S n) (hX : Lin S X) (hz : z.ok) (o : Off X z) (hz' : z'.ok) (o' : Off X z') {e : ℤ} (h : Cl X z z' e)
    {g : ℤ → S.E} (hg : Lin S g) {x : ℤ} (he : x + 7 * per g ≤ e) (hb : On (Pi X z) g x (x + 7 * per g)) :
    ∀ q < e, Pi X z' q = Pi X z q := by
  intro q hq
  by_cases h0 : 0 ≤ q
  · rw [Pi_nn h0, Pi_nn h0, (h.cw R hX hz o hz' o' hg he hb).1]; exact h.1 _ (by omega)
  · rw [Pi_neg (by omega), Pi_neg (by omega)]

end EB
