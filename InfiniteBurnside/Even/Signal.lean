import InfiniteBurnside.Even.Common

/-! Signals on the common end. What the two ends of a line have in common. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- `f` carries a signal on `t` that starts at the place `a`. -/
def Sg (X : ℤ → S.E) (t : ℤ → Option S.E) (f : ℤ → S.E) (a : ℤ) : Prop :=
  Cur S f ∧ ¬ SL X f ∧ On t f a (a + 27 * per f) ∧ t (a - 1) ≠ some (f (a - 1))

variable {X : ℤ → S.E} {t t' : ℤ → Option S.E} {f f' : ℤ → S.E} {a a' e : ℤ} {z z' : Obj S}

theorem on_eq (R : Rules S n) (hf : Cur S f) (hf' : Cur S f') {x y : ℤ} (h : On t f x y) (h' : On t f' x y)
    (hl : x + 15 * per f ≤ y ∨ x + 15 * per f' ≤ y) : f = f' :=
  cur_eq R hf hf' (fun q h1 h2 => Option.some.inj ((h q h1 h2).symm.trans (h' q h1 h2))) hl

theorem sg_two (R : Rules S n) (h : Sg X t f a) (h' : Sg X t f' a') (hl : a < a') (he : On t f a e) :
    e < a' + 15 * per f ∧ e < a' + 15 * per f' := by
  by_contra hc
  have pf := h.1.1.pos
  have pf' := h'.1.1.pos
  have : f = f' := on_eq R h.1 h'.1 (x := a') (y := min e (a' + 27 * per f')) (he.mono (by omega) (by omega))
    (h'.2.2.1.mono le_rfl (by omega)) (by omega)
  subst this
  exact h'.2.2.2 (he _ (by omega) (by omega))

theorem sg_eq (R : Rules S n) (h : Sg X t f a) (h' : Sg X t f' a) : f = f' := by
  have pf := h.1.1.pos
  have pf' := h'.1.1.pos
  exact on_eq R h.1 h'.1 (x := a) (y := min (a + 27 * per f) (a + 27 * per f')) (h.2.2.1.mono le_rfl (by omega))
    (h'.2.2.1.mono le_rfl (by omega)) (by omega)

/-- Signals depend only on the part that has been read. -/
theorem Sg.loc (h : Sg X t f a) (he : a + 27 * per f ≤ e) (ht : ∀ q < e, t' q = t q) : Sg X t' f a := by
  have := h.1.1.pos
  exact ⟨h.1, h.2.1, fun q hq hq' => by rw [ht q (by omega)]; exact h.2.2.1 q hq hq', by rw [ht _ (by omega)]; exact h.2.2.2⟩

theorem Sg.nn (h : Sg X (Pi X z) f a) : 0 ≤ a := by
  have := h.1.1.pos; exact Pi_some (h.2.2.1 a le_rfl (by omega))

theorem off_x {X U : ℤ → S.E} (h : ¬ SL X U) : Off U (.nd (rvl X)) :=
  off_nd (fun h' => h h'.rvl_right.symm)

/-- A piece of the common end, read on the path from `X`. -/
theorem On.pth {x y : ℤ} (h : On (Pi X z) f x y) (hxy : x < y) :
    On (EB.pth X z) (shf f (- cw X z)) (cw X z + x) (cw X z + y) := by
  have h0 := Pi_some (h x le_rfl hxy)
  intro q h1 h2
  have := h (q - cw X z) (by omega) (by omega)
  rw [Pi_nn (by omega), show cw X z + (q - cw X z) = q by ring] at this
  rw [this]; rfl

theorem sl_rvl_left (h : SL (rvl X) f) : SL X f := (SL.rvl X).trans h

/-- The ray of `X` ends before 15 laps of a signal have been read. -/
theorem ray (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hf : Cur S f) (hne : ¬ SL X f)
    (h : On (Pi X z) f a (a + 15 * per f)) : Lv X z < cw X z + a + 15 * per f := by
  by_contra hc
  have p := hf.1.pos
  refine cur_ne R hX hf hne (c := - cw X z) (x := cw X z + a) (y := cw X z + a + 15 * per f) (Or.inr le_rfl) (fun q h1 h2 => ?_)
  have e1 := (Lv_spec R hX.1 hz o).1 q (by omega)
  rw [h.pth (by omega) q h1 (by omega)] at e1
  exact (Option.some.inj e1).symm

/-- The path to the front end of a line that `z` follows. -/
theorem front (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hf : Cur S f) (hne : ¬ SL X f) {y : ℤ}
    (hy : a + 15 * per f ≤ y) (h : On (Pi X z) f a y) :
    Cl X z (.nd f) y ∧ (∀ q < y, Pi X (.nd f) q = Pi X z q) ∧ (∀ q ≥ a, Pi X (.nd f) q = some (f q)) ∧
      bt X (.nd f) = bt X z := by
  have p := hf.1.pos
  have h0 := Pi_some (h a le_rfl (by omega))
  have key : ∀ X : ℤ → S.E, Cur S X → ¬ SL X f → Off X z → On (Pi X z) f a y →
      (∀ q < cw X z + y, pth X (.nd f) q = pth X z q) ∧ ∀ q ≥ cw X z + a, pth X (.nd f) q = some (f (q - cw X z)) := by
    intro X hX hne o h
    have oX : Adm (.nd (rvl X)) (.nd (shf f (- cw X z))) := (off_nd (fun h' => hne (h'.trans (SL.shf f _).symm))).2
    have := to_end R (u := .nd (rvl X)) hX.1.rvl hz o.2 (hf.1.shf (- cw X z)) oX (x := cw X z + a) (e := cw X z + y)
      (by rw [per_shf]; omega) (h.pth (by omega))
    have sR := T_shR R (u := .nd (rvl X)) hf.1 hX.1.rvl (off_nd hne).2 (- cw X z)
    exact ⟨fun q hq => by unfold pth; rw [← this.1 q hq, sR], fun q hq => by
      have := this.2 q hq; rw [sR] at this; unfold pth; rw [this]; rfl⟩
  have k1 := key X hX hne o h
  have k2 := key (rvl X) hX.rvl (fun h' => hne (sl_rvl_left h')) o.rvl (by rw [Pi_rvl R hX.1 hz o]; exact h)
  have cl : Cl X z (.nd f) y := ⟨k1.1, k2.1⟩
  have hk : (Obj.nd f).ok := hf.1
  have hb : On (Pi X z) f a (a + 15 * per f) := h.mono le_rfl hy
  have hb7 : On (Pi X z) f a (a + 7 * per f) := h.mono le_rfl (by omega)
  have cc := cl.cw R hX.1 hz o hk (off_nd hne) hf.1 (by omega) hb7
  refine ⟨cl, cl.pi R hX.1 hz o hk (off_nd hne) hf.1 (by omega) hb7, fun q hq => ?_, ?_⟩
  · rw [Pi_nn (by omega), cc.1, k1.2 _ (by omega)]; congr 2; ring
  · exact cl.bt R hX.1 hz o hk (off_nd hne) cc (by omega) (Or.inl (by have := ray R hX hz o hf hne hb; omega))

/-- The two rays of `X` do not both contain an arc of the common end. -/
theorem no_arc (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hf : Lin S f) (h0 : 0 ≤ a)
    (h : On (Pi X z) f a (a + 7 * per f)) (c1 : cw X z + (a + 7 * per f) ≤ Lv X z) (c2 : cw (rvl X) z + (a + 7 * per f) ≤ Lv (rvl X) z) : False := by
  have l1 := Lv_spec R hX.1 hz o
  have l2 := Lv_spec R hX.1.rvl hz o.rvl
  have e1 : ∀ q, a ≤ q → q < a + 7 * per f → f q = X (q + cw X z) := fun q h1 h2 => by
    have e := h q h1 h2
    rw [Pi_nn (by omega), l1.1 _ (by omega)] at e
    rw [← Option.some.inj e]; congr 1; ring
  have e2 : ∀ q, a ≤ q → q < a + 7 * per f → f q = rvl X (q + cw (rvl X) z) := fun q h1 h2 => by
    have e := h q h1 h2
    rw [← Pi_rvl R hX.1 hz o, Pi_nn (by omega), l2.1 _ (by omega)] at e
    rw [← Option.some.inj e]; congr 1; ring
  exact R.norev' hf hX.1 rfl e1 e2

/-- With an arc only: the two ends of `X` cannot both go on to its end, so the position is the same. -/
theorem front7 (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hf : Cur S f) (hne : ¬ SL X f)
    (h : On (Pi X z) f a (a + 7 * per f)) : bt X (.nd f) = bt X z := by
  have p := hf.1.pos
  have h0 := Pi_some (h a le_rfl (by omega))
  set y := a + 7 * (per f : ℤ) with hy
  have key : ∀ X : ℤ → S.E, Cur S X → ¬ SL X f → Off X z → On (Pi X z) f a y →
      (∀ q < cw X z + y, pth X (.nd f) q = pth X z q) := by
    intro X hX hne o h
    have oX : Adm (.nd (rvl X)) (.nd (shf f (- cw X z))) := (off_nd (fun h' => hne (h'.trans (SL.shf f _).symm))).2
    have := to_end R (u := .nd (rvl X)) hX.1.rvl hz o.2 (hf.1.shf (- cw X z)) oX (x := cw X z + a) (e := cw X z + y)
      (by rw [per_shf]; omega) (h.pth (by omega))
    have sR := T_shR R (u := .nd (rvl X)) hf.1 hX.1.rvl (off_nd hne).2 (- cw X z)
    exact fun q hq => by unfold pth; rw [← this.1 q hq, sR]
  have cl : Cl X z (.nd f) y := ⟨key X hX hne o h, key (rvl X) hX.rvl (fun h' => hne (sl_rvl_left h')) o.rvl (by rw [Pi_rvl R hX.1 hz o]; exact h)⟩
  have hk : (Obj.nd f).ok := hf.1
  have cc := cl.cw R hX.1 hz o hk (off_nd hne) hf.1 hy.ge h
  refine cl.bt R hX.1 hz o hk (off_nd hne) cc (by omega) ?_
  by_contra hc
  push_neg at hc
  exact no_arc R hX hz o hf.1 h0 h (by omega) (by omega)

/-- Two signals of `z` lie on different lines. -/
theorem sg_ne (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) f a) (h' : Sg X (Pi X z) f' a')
    (hl : a < a') : ¬ SL f f' := by
  intro hs
  have p := h.1.1.pos
  have p' := h'.1.1.pos
  have ep : per f' = per f := by obtain ⟨c, h | h⟩ := hs <;> rw [h, per_shf]; rw [per_rvl]
  have h1 := h.2.2.1.pth (by omega)
  have h2 := h'.2.2.1.pth (by omega)
  have e := one_run R (u := .nd (rvl X)) hX.1.rvl hz o.2 (h.1.1.shf (- cw X z))
    (off_x (fun h' => h.2.1 (h'.trans (SL.shf f _).symm)))
    ((SL.shf f _).symm.trans (hs.trans (SL.shf f' (- cw X z)))) (x := cw X z + a) (x' := cw X z + a')
    (h1.mono le_rfl (by rw [per_shf]; omega)) (h2.mono le_rfl (by rw [per_shf]; omega))
  have e' : f = f' := by
    funext q; have := congrFun e (q + cw X z); simpa using this
  subst e'
  have := (T_btw R (u := .nd (rvl X)) hX.1.rvl hz o.2 (h.1.1.shf (- cw X z)) (x := cw X z + a) (x' := cw X z + a') (c := 0)
    (m := 15 * per f) (m' := 15 * per f) (by rw [per_shf]; omega) (by rw [per_shf]; omega) (h1.mono le_rfl (by push_cast; omega))
    (fun q hq hq' => by push_cast at hq'; simp only [add_zero]; exact h2 q hq (by omega))).2 (cw X z + a' - 1) (by omega) (by push_cast; omega)
  apply h'.2.2.2
  have h0 := h.nn
  rw [Pi_nn (by omega), show cw X z + (a' - 1) = cw X z + a' - 1 by ring]
  unfold pth; rw [this]; simp only [shf_apply]; congr 2; ring

/-- The common ends of the two ends of `V` agree for a while, if there is a signal `U` on them: for at least 8 of its 27 laps, and for 15 if `V` has no larger period. -/
theorem lag (R : Rules S n) (hX : Cur S X) {V U : ℤ → S.E} (hV : Cur S V) (nV : ¬ SL X V) (hU : Cur S U) (nU : ¬ SL X U)
    (hne : ¬ SL U V) (h : On (Pi X (.nd V)) U a (a + 27 * per U)) :
    ∃ b, a + 8 * per U ≤ b ∧ (per V ≤ per U → a + 15 * per U ≤ b) ∧ Cl X (.nd V) (.nd (rvl V)) b ∧ (∀ q < b, Pi X (.nd (rvl V)) q = Pi X (.nd V) q) ∧
      Pi X (.nd (rvl V)) b ≠ Pi X (.nd V) b ∧
      (∀ W x y, Cur S W → ¬ SL W V → b ≤ x → On (Pi X (.nd V)) W (x + 1 - 4 * per W) y → y ≤ x + 19 * per W ∧ (per V ≤ per W → y ≤ x + 12 * per W)) ∧
      bt X (.nd (rvl V)) = bt X (.nd V) := by
  have pU := hU.1.pos
  have o : Off X (.nd V) := off_nd nV
  have nV' : ¬ SL X (rvl V) := fun h => nV h.rvl_right
  have o' : Off X (.nd (rvl V)) := off_nd nV'
  have hz : (Obj.nd V).ok := hV.1
  have hz' : (Obj.nd (rvl V)).ok := hV.1.rvl
  have h0 := Pi_some (h a le_rfl (by omega))
  set w := cw X (.nd V) with hw
  set w' := cw (rvl X) (.nd V) with hw'
  have oX : Off V (.nd (rvl X)) := off_x nV
  have oX' : Off V (.nd (rvl (rvl X))) := off_x (fun h' => nV (sl_rvl_left h'))
  obtain ⟨b₁, d1⟩ := bf_exists R (u := .nd (rvl X)) hX.1.rvl hV.1 oX
  obtain ⟨b₂, d2⟩ := bf_exists R (u := .nd (rvl (rvl X))) hX.1.rvl.rvl hV.1 oX'
  have pr : ∀ W x y, x < y → On (Pi X (.nd V)) W x y → On (pth X (.nd V)) (shf W (-w)) (w + x) (w + y) ∧
      On (pth (rvl X) (.nd V)) (shf W (-w')) (w' + x) (w' + y) := fun W x y hxy h =>
    ⟨h.pth hxy, On.pth (X := rvl X) (by rw [Pi_rvl R hX.1 hz o]; exact h) hxy⟩
  have ns : ∀ W c, ¬ SL W V → ¬ SL (shf W c) V := fun W c h h' => h ((SL.shf W c).trans h')
  -- the separation seen from one end of `X`
  have far : ∀ {u : Obj S} {v b' : ℤ}, u.ok → Off V u → Dif (T u (.nd V)) (T u (.nd (rvl V))) b' →
      On (T u (.nd V)) (shf U (-v)) (v + a) (v + (a + 27 * per U)) → v + a + 8 * per U ≤ b' ∧ (per V ≤ per U → v + a + 15 * per U ≤ b') := by
    intro u v b' hu ou d h
    constructor
    · by_contra hc
      have := (after_s R hu hV (hU.shf (-v)) ou (ns _ _ hne) d (y := v + a + 8 * per U - 1) (by omega) (h.mono (by rw [per_shf]; omega) le_rfl)).1
      rw [per_shf] at this; omega
    · intro hp
      by_contra hc
      have := (after_s R hu hV (hU.shf (-v)) ou (ns _ _ hne) d (y := v + a + 15 * per U - 1) (by omega) (h.mono (by rw [per_shf]; omega) le_rfl)).2
        (by rw [per_shf]; exact hp)
      rw [per_shf] at this; omega
  have g1 := far (u := .nd (rvl X)) hX.1.rvl oX d1 (pr U a _ (by omega) h).1
  have g2 := far (u := .nd (rvl (rvl X))) hX.1.rvl.rvl oX' d2 (pr U a _ (by omega) h).2
  have hb7 : On (Pi X (.nd V)) U a (a + 7 * per U) := h.mono le_rfl (by omega)
  set m := min (b₁ - w) (b₂ - w') with hm
  have cl : Cl X (.nd V) (.nd (rvl V)) m := ⟨fun q hq => (d1.1 q (by omega)).symm, fun q hq => (d2.1 q (by omega)).symm⟩
  obtain ⟨c1, c2⟩ := cl.cw R hX.1 hz o hz' o' hU.1 (by omega) hb7
  have pi := cl.pi R hX.1 hz o hz' o' hU.1 (by omega) hb7
  have n1 : Pi X (.nd (rvl V)) (b₁ - w) ≠ Pi X (.nd V) (b₁ - w) := by
    rw [Pi_nn (by omega), Pi_nn (by omega), c1, show cw X (.nd V) + (b₁ - w) = b₁ by omega]; exact d1.2.symm
  have n2 : Pi X (.nd (rvl V)) (b₂ - w') ≠ Pi X (.nd V) (b₂ - w') := by
    rw [← Pi_rvl R hX.1 hz o, ← Pi_rvl R hX.1 hz' o', Pi_nn (by omega), Pi_nn (by omega), c2, show cw (rvl X) (.nd V) + (b₂ - w') = b₂ by omega]
    exact d2.2.symm
  have e12 : b₁ - w = b₂ - w' := by
    rcases lt_trichotomy (b₁ - w) (b₂ - w') with c | c | c
    · -- the difference at `b₁` is seen from the other end, too
      exfalso
      refine n1 ?_
      rw [← Pi_rvl R hX.1 hz o, ← Pi_rvl R hX.1 hz' o', Pi_nn (by omega), Pi_nn (by omega), c2]
      exact (d2.1 _ (by omega)).symm
    · exact c
    · exfalso
      refine n2 ?_
      rw [Pi_nn (by omega), Pi_nn (by omega), c1]
      exact (d1.1 _ (by omega)).symm
  refine ⟨m, by omega, fun hp => by have := g1.2 hp; have := g2.2 hp; omega, cl, pi, by rw [show m = b₁ - w by omega]; exact n1, fun W x y hW hWV hx hon => ?_, ?_⟩
  · have pW := hW.1.pos
    by_cases hxy : x < y
    · have h1 := (pr W (x + 1 - 4 * per W) y (by omega) hon).1
      have e1 := after_s R (u := .nd (rvl X)) hX.1.rvl hV (hW.shf (-w)) oX (ns _ _ hWV) d1 (y := w + x) (by omega)
        (h1.mono (by rw [per_shf]; omega) le_rfl)
      rw [per_shf] at e1
      exact ⟨by have := e1.1; omega, fun hp => by have := e1.2 hp; omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
  · have back : On (Pi X (.nd (rvl V))) U a (a + 7 * per U) := fun q l u => by
      rw [pi q (by omega)]; exact hb7 q l u
    exact (front7 R hX hz' o' hU nU back).symm.trans (front7 R hX hz o hU nU hb7)

/-- Points and ends of current lines. -/
def Obj.ck : Obj S → Prop
  | .pt _ => True
  | .nd f => Cur S f

theorem Obj.ck.ok (h : z.ck) : z.ok := by
  cases z with
  | pt _ => trivial
  | nd f => exact And.left (show Cur S f from h)

/-- There is a last signal. -/
theorem sg_bd (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) : ∃ Q, ∀ f a, Sg X (Pi X z) f a → a ≤ Q := by
  cases z with
  | pt b =>
    obtain ⟨q₀, hq⟩ := T_none R (u := .nd (rvl X)) hX.1.rvl b
    refine ⟨q₀ - cw X (.pt b), fun f a h => ?_⟩
    by_contra hc
    have p := h.1.1.pos
    have := h.2.2.1 a le_rfl (by omega)
    rw [Pi_nn h.nn] at this
    unfold pth at this; rw [hq _ (by omega)] at this; cases this
  | nd g =>
    have hg : Cur S g := hz
    obtain ⟨q₀, c, hq⟩ := T_tail R (u := .nd (rvl X)) hX.1.rvl hg.1 o.2
    refine ⟨max 0 (q₀ - cw X (.nd g)), fun f a h => ?_⟩
    by_contra hc
    have p := h.1.1.pos
    have h0 := h.nn
    have e : f = shf g (cw X (.nd g) + c) := on_eq R h.1 (hg.shf _) h.2.2.1 (fun q h1 _ => by
      rw [Pi_nn (by omega)]; unfold pth; rw [hq _ (by omega)]; simp only [shf_apply]; congr 2; ring) (Or.inl (by omega))
    · apply h.2.2.2
      rw [Pi_nn (by omega)]; unfold pth; rw [hq _ (by omega), e]; simp only [shf_apply]; congr 2; ring

end EB
