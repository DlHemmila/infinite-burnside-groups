import InfiniteBurnside.Even.Sigs

/-!
# Values and readings exist, and a later signal inherits the value of a line that it keeps

* `vl_exists`, `rd_exists`: every line has a value and every object a reading.
* `rd_end`: the reading of an end of `V` is the value of `V`, so both ends have the same reading.
* `inh`, `inh_rd`: if all later signals in question see `S` from both ends and pass it, they have the value of `S`.
-/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X : ℤ → S.E} {t t' : ℤ → Option S.E} {f f' l l' U V W : ℤ → S.E} {a a' b c e r s v v' : ℤ} {z z' : Obj S}

theorem pth_shf (R : Rules S n) (hX : Lin S X) (hf : Lin S f) (o : Off X (.nd f)) (c : ℤ) :
    pth X (.nd (shf f c)) = pth X (.nd f) := funext (T_shR R (u := .nd (rvl X)) hf hX.rvl o.2 c)

/-- The common end of an end of a line runs on this line, after its last signal. -/
theorem tail (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) :
    ∃ a c, Sg X (Pi X (.nd l)) (shf l c) a ∧ ∀ q ≥ a, Pi X (.nd l) q = some (shf l c q) := by
  obtain ⟨q₀, c₀, h⟩ := T_tail R (u := .nd (rvl X)) hX.1.rvl hl.1 (off_nd nl).2
  obtain ⟨a, ⟨h0, h1⟩, hm⟩ := Int.exists_least_of_bdd
    (P := fun x => 0 ≤ x ∧ ∀ q ≥ x, Pi X (.nd l) q = some (shf l (cw X (.nd l) + c₀) q)) ⟨0, fun x hx => hx.1⟩
    ⟨max 0 (q₀ - cw X (.nd l)), by omega, fun q hq => by
      rw [Pi_nn (by omega)]; unfold pth; rw [h _ (by omega)]; simp only [shf_apply]; congr 2; ring⟩
  refine ⟨a, _, ⟨hl.shf _, fun h => nl (h.trans (SL.shf l _).symm), fun q hq _ => h1 q hq, fun hc => ?_⟩, h1⟩
  have := hm (a - 1) ⟨Pi_some hc, fun q hq => by
    by_cases e : q = a - 1
    · rw [e]; exact hc
    · exact h1 q (by omega)⟩
  omega

theorem pi_shf (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) (c : ℤ) :
    Pi X (.nd (shf l c)) = Pi X (.nd l) := by
  obtain ⟨a, c', h1, h2⟩ := tail R hX hl nl
  have o := off_nd nl
  have o' : Off X (.nd (shf l c)) := off_nd (fun h => nl (h.trans (SL.shf l c).symm))
  have hz : (Obj.nd l).ok := hl.1
  have hz' : (Obj.nd (shf l c)).ok := hl.1.shf c
  funext q
  have cl : Cl X (.nd l) (.nd (shf l c)) (max (a + 15 * per (shf l c')) (q + 1)) :=
    ⟨fun _ _ => by rw [pth_shf R hX.1 hl.1 o], fun _ _ => by rw [pth_shf R hX.1.rvl hl.1 o.rvl]⟩
  exact cl.pi R hX.1 hz o hz' o' h1.1.1 (x := a) (by omega) (fun q hq _ => h2 q hq) q (by omega)

theorem bt_shf (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) (c : ℤ) : bt X (.nd (shf l c)) = bt X (.nd l) := by
  obtain ⟨a, c', h1, h2⟩ := tail R hX hl nl
  have o := off_nd nl
  have o' : Off X (.nd (shf l c)) := off_nd (fun h => nl (h.trans (SL.shf l c).symm))
  have hz : (Obj.nd l).ok := hl.1
  have hz' : (Obj.nd (shf l c)).ok := hl.1.shf c
  have h0 := h1.nn
  have p := h1.1.1.pos
  have cl : Cl X (.nd l) (.nd (shf l c)) (max (a + 7 * per (shf l c')) (Lv X (.nd l) - cw X (.nd l) + 1)) :=
    ⟨fun _ _ => by rw [pth_shf R hX.1 hl.1 o], fun _ _ => by rw [pth_shf R hX.1.rvl hl.1 o.rvl]⟩
  have cc := cl.cw R hX.1 hz o hz' o' h1.1.1 (x := a) (by omega) (fun q hq _ => h2 q hq)
  exact cl.bt R hX.1 hz o hz' o' cc (by omega) (Or.inl (by omega))

theorem rvl_shf (f : ℤ → S.E) (c : ℤ) : rvl (shf f c) = shf (rvl f) (-c) := by
  funext q; simp only [rvl_apply, shf_apply]; congr 2; ring

theorem no_rvl (R : Rules S n) (hl : Lin S l) {c c' : ℤ} (h : shf l c = shf (rvl l) c') : False :=
  R.noflip hl (c - c') 0 (fun q _ _ => by
    have := congrFun h (q - c'); simp only [shf_apply] at this
    rw [show q - c' + c = q + (c - c') by ring, show q - c' + c' = q by ring] at this; exact this)

theorem last_uniq (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) f a) (h' : Sg X (Pi X z) f' a')
    (hs : SL f f') : f = f' := by
  rcases lt_trichotomy a a' with c | c | c
  · exact (sg_ne R hX hz o h h' c hs).elim
  · subst c; exact sg_eq R h h'
  · exact (sg_ne R hX hz o h' h c hs.symm).elim


theorem nl_rvl (h : ¬ SL X V) : ¬ SL X (rvl V) := fun h' => h h'.rvl_right

/-- An end of a line does not see this line from behind. -/
theorem no_back (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) (hl : SL V U) (h : Sg X (Pi X (.nd V)) U a)
    (h' : Sg X (Pi X (.nd (rvl V))) U a') : False := by
  obtain ⟨a₁, c₁, h1, _⟩ := tail R hX hV nV
  obtain ⟨a₂, c₂, h2, _⟩ := tail R hX hV.rvl (nl_rvl nV)
  have e1 := last_uniq R hX (z := .nd V) hV.1 (off_nd nV) h h1 (hl.symm.trans (SL.shf V c₁))
  have e2 := last_uniq R hX (z := .nd (rvl V)) hV.1.rvl (off_nd (nl_rvl nV)) h' h2 (hl.symm.trans ((SL.rvl V).trans (SL.shf _ c₂)))
  exact no_rvl R hV.1 (e1.symm.trans e2)

/-- What the front end of a signal `V` of `z` sees: the signals of `z` up to `V`, with the same gates. -/
structure Fr (X : ℤ → S.E) (t : ℤ → Option S.E) (V : ℤ → S.E) (b : ℤ) : Prop where
  ag : ∀ q < b + 27 * per V, Pi X (.nd V) q = t q
  tl : ∀ q ≥ b, Pi X (.nd V) q = some (V q)
  sg : ∀ U a, a ≤ b → (Sg X (Pi X (.nd V)) U a ↔ Sg X t U a)
  le : ∀ U a, Sg X (Pi X (.nd V)) U a → a ≤ b ∧ (a = b → U = V)
  ps : ∀ U a, a < b → (Ps X (Pi X (.nd V)) U a ↔ Ps X t U a)
  self : Ps X (Pi X (.nd V)) V b

theorem fr_of (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) V b) : Fr X (Pi X z) V b := by
  have p := h.1.1.pos
  obtain ⟨_, k1, k2, _⟩ := front R hX hz o h.1 h.2.1 (y := b + 27 * per V) (by omega) h.2.2.1
  have hs : Sg X (Pi X (.nd V)) V b := h.loc le_rfl k1
  refine ⟨k1, k2, fun U a ha => sg_loc R k1 h le_rfl ha, fun U a hU => ?_, fun U a ha => ?_, hs, fun q hq _ => k2 q hq⟩
  · refine ⟨?_, fun e => by subst e; exact sg_eq R hU hs⟩
    by_contra hc
    have pU := hU.1.1.pos
    have := (sg_two R hs hU (by omega) (e := a + 15 * per U) (fun q hq _ => k2 q hq)).2; omega
  · have key : ∀ {t t' : ℤ → Option S.E}, (∀ q < b + 27 * per V, t' q = t q) → Sg X t V b → Ps X t U a → Ps X t' U a := by
      intro t t' ht hV h'
      have h1 := (sg_two R h'.1 hV ha h'.2).2
      have h2 := (sg_two R h'.1 hV ha h'.1.2.2.1).2
      have h3 := gt_loc R ht h'.1 (by omega)
      exact ⟨(sg_loc R ht hV le_rfl ha.le).mpr h'.1, by rw [h3]; exact fun q h4 h5 => by rw [ht q (by omega)]; exact h'.2 q h4 h5⟩
    exact ⟨key (fun q hq => (k1 q hq).symm) hs, key k1 h⟩

theorem Fr.pb (R : Rules S n) (hX : Cur S X) (F : Fr X t V b) (hV : Cur S V) (nV : ¬ SL X V) (h : Cs X V U a) : a < b := by
  obtain ⟨h1, h2⟩ := F.le U a h.1
  rcases lt_or_eq_of_le h1 with c | c
  · exact c
  · exact (no_back R hX hV nV (by rw [h2 c]; exact SL.refl _) h.1 h.2).elim

/-! Existence -/
/-- A line as a signal of its own end. -/
theorem own_end (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) : ∃ c b, Sg X (Pi X (.nd V)) (shf V c) b ∧ Fr X (Pi X (.nd V)) (shf V c) b := by
  obtain ⟨a, c, h, _⟩ := tail R hX hV nV
  exact ⟨c, a, h, fr_of R hX (z := .nd V) hV.1 (off_nd nV) h⟩

theorem Vl.congr (h1 : Pi X (.nd V) = Pi X (.nd U)) (h2 : Pi X (.nd (rvl V)) = Pi X (.nd (rvl U))) (h3 : bt X (.nd V) = bt X (.nd U))
    (h4 : bt X (.nd (rvl V)) = bt X (.nd (rvl U))) (h : Vl X V v) : Vl X U v := by
  have e : ∀ W a, Pb X V W a ↔ Pb X U W a := fun W a => by unfold Pb Cs; rw [h1, h2]
  cases h with
  | ini _ k => rw [h3, h4]; exact Vl.ini U (fun W a h => k W a ((e W a).mpr h))
  | nx _ W a _ k m h => exact Vl.nx U W a v ((e W a).mp k) (fun W' a' h' => m W' a' ((e W' a').mpr h')) h

theorem Vl.shf (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) (c : ℤ) : Vl X (EB.shf V c) v ↔ Vl X V v := by
  have nV' := nl_rvl nV
  have e1 := pi_shf R hX hV nV c
  have e2 : Pi X (.nd (rvl (EB.shf V c))) = Pi X (.nd (rvl V)) := by rw [rvl_shf]; exact pi_shf R hX hV.rvl nV' _
  have e3 := bt_shf R hX hV nV c
  have e4 : bt X (.nd (rvl (EB.shf V c))) = bt X (.nd (rvl V)) := by rw [rvl_shf]; exact bt_shf R hX hV.rvl nV' _
  exact ⟨Vl.congr e1 e2 e3 e4, Vl.congr e1.symm e2.symm e3.symm e4.symm⟩

theorem Pb.rvl (h : Pb X V U a) : Pb X (EB.rvl V) U a := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨⟨h2, by rw [rvl_rvl]; exact h1⟩, by rw [rvl_rvl]; exact h3.symm⟩

theorem Vl.rvl (h : Vl X V v) : Vl X (EB.rvl V) v := by
  cases h with
  | ini _ k =>
    have := Vl.ini (X := X) (EB.rvl V) (fun W a h => k W a (by have := h.rvl; rwa [rvl_rvl] at this))
    rwa [rvl_rvl, add_comm] at this
  | nx _ W a _ k m h => exact Vl.nx _ W a v k.rvl (fun W' a' h' => m W' a' (by have := h'.rvl; rwa [rvl_rvl] at this)) h

theorem vl_exists (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) : ∃ v, Vl X V v := by
  have key : ∀ m : ℕ, ∀ V b, Cur S V → ¬ SL X V → Fr X (Pi X (.nd V)) V b → b.toNat = m → ∃ v, Vl X V v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro V b hV nV F hm
    rcases last_of (P := Pb X V) (Q := b) (fun U a h => (F.pb R hX hV nV h.1).le) with h | ⟨U, a, h1, h2⟩
    · exact ⟨_, Vl.ini V h⟩
    · have lt := F.pb R hX hV nV h1.1
      have sU := h1.1.1
      have F1 := fr_of R hX (z := .nd V) hV.1 (off_nd nV) sU
      have F2 := fr_of R hX (z := .nd U) sU.1.1 (off_nd sU.2.1) F1.self.1
      obtain ⟨v, hv⟩ := ih a.toNat (by have := sU.nn; omega) U a sU.1 sU.2.1 F2 rfl
      exact ⟨v, Vl.nx V U a v h1 h2 hv⟩
  obtain ⟨c, b, h, F⟩ := own_end R hX hV nV
  have n1 : ¬ SL X (EB.shf V c) := fun h => nV (h.trans (SL.shf V c).symm)
  have F' := fr_of R hX (z := .nd (EB.shf V c)) (hV.1.shf c) (off_nd n1) F.self.1
  obtain ⟨v, hv⟩ := key _ _ b (hV.shf c) n1 F' rfl
  exact ⟨v, (Vl.shf R hX hV nV c).mp hv⟩

theorem rd_exists (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) : ∃ v, Rd X z v := by
  obtain ⟨Q, hQ⟩ := sg_bd R hX hz o
  rcases last_of (P := Ps X (Pi X z)) (Q := Q) (fun U a h => hQ U a h.1) with h | ⟨U, a, h1, h2⟩
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨v, hv⟩ := vl_exists R hX h1.1.1 h1.1.2.1
    exact ⟨v, Or.inl ⟨U, a, h1, fun W b hw lt => (not_lt_of_ge (h2 W b hw) lt).elim, hv⟩⟩

/-- The reading of an end of `V` is the value of `V`. -/
theorem rd_end (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) : Rd X (.nd V) v ↔ Vl X V v := by
  obtain ⟨c, b, h, F⟩ := own_end R hX hV nV
  have ps : Ps X (Pi X (.nd V)) (EB.shf V c) b := by have := F.self; rwa [pi_shf R hX hV nV] at this
  have mk : ∀ {v}, Vl X V v → Rd X (.nd V) v := fun hv => Or.inl ⟨_, b, ps, fun U a hU lt =>
    (not_lt_of_ge (F.le U a (by rw [pi_shf R hX hV nV]; exact hU.1)).1 lt).elim, (Vl.shf R hX hV nV c).mpr hv⟩
  refine ⟨fun hv => ?_, mk⟩
  obtain ⟨v', hv'⟩ := vl_exists R hX hV nV
  rw [hv.uniq R (mk hv')]; exact hv'

theorem both (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) : ∃ v, Rd X (.nd l) v ∧ Rd X (.nd (rvl l)) v := by
  obtain ⟨v, hv⟩ := vl_exists R hX hl nl
  exact ⟨v, (rd_end R hX hl nl).mpr hv, (rd_end R hX hl.rvl (nl_rvl nl)).mpr hv.rvl⟩

/-! The value comes from the two ends of one signal. -/
theorem Vl.src (R : Rules S n) (hX : Cur S X) (h : Vl X V v) (hV : Cur S V) (nV : ¬ SL X V) :
    ∃ W, v = bt X (.nd W) + bt X (.nd (EB.rvl W)) ∧ (W = V ∨ ∃ a, Cs X V W a) := by
  induction h with
  | ini V _ => exact ⟨V, rfl, Or.inl rfl⟩
  | nx V U a v k _ _ ih =>
    have sU := k.1.1
    obtain ⟨W, e, h⟩ := ih sU.1 sU.2.1
    refine ⟨W, e, Or.inr ?_⟩
    rcases h with rfl | ⟨b, h⟩
    · exact ⟨a, k.1⟩
    · have F := fr_of R hX (z := .nd V) hV.1 (off_nd nV) sU
      have F' := fr_of R hX (z := .nd (EB.rvl V)) hV.1.rvl (off_nd (nl_rvl nV)) k.1.2
      have lt := F.pb R hX sU.1 sU.2.1 h
      exact ⟨b, (F.sg W b lt.le).mp h.1, (F'.sg W b lt.le).mp h.1⟩

theorem rd_ini (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Rd X z v) :
    v = 2 * bt X z ∨ ∃ W a, Sg X (Pi X z) W a ∧ bt X (.nd W) = bt X z ∧ v = bt X z + bt X (.nd (rvl W)) := by
  rcases h with ⟨U, a, h1, _, h2⟩ | ⟨_, rfl⟩
  · obtain ⟨W, e, h3⟩ := h2.src R hX h1.1.1 h1.1.2.1
    have hW : ∃ b, Sg X (Pi X z) W b := by
      rcases h3 with rfl | ⟨b, h3⟩
      · exact ⟨a, h1.1⟩
      · have F := fr_of R hX hz o h1.1
        exact ⟨b, (F.sg W b (F.pb R hX h1.1.1 h1.1.2.1 h3).le).mp h3.1⟩
    obtain ⟨b, hW⟩ := hW
    have p := hW.1.1.pos
    have e1 := (front R hX hz o hW.1 hW.2.1 (by omega) hW.2.2.1).2.2.2
    exact Or.inr ⟨W, b, hW, e1, by rw [e, e1]⟩
  · exact Or.inl rfl

/-! Later signals inherit the value. -/
theorem inh (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) {T : ℤ → S.E} (hv : Vl X T v) (Good : (ℤ → S.E) → ℤ → Prop)
    (H : ∀ V b, Sg X (Pi X z) V b → s < b → Good V b → Pb X V T s ∧ ∀ U c, Pb X V U c → s < c → Good U c) :
    ∀ V b, Sg X (Pi X z) V b → s < b → Good V b → Vl X V v := by
  have key : ∀ m : ℕ, ∀ V b, b.toNat = m → Sg X (Pi X z) V b → s < b → Good V b → Vl X V v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro V b hm hV hb hG
    obtain ⟨h1, h2⟩ := H V b hV hb hG
    have F := fr_of R hX hz o hV
    rcases last_of (P := Pb X V) (Q := b) (fun U a h => (F.pb R hX hV.1 hV.2.1 h.1).le) with h | ⟨U, c, h3, h4⟩
    · exact (h T s h1).elim
    · have lt := F.pb R hX hV.1 hV.2.1 h3.1
      refine Vl.nx V U c v h3 h4 ?_
      rcases lt_or_eq_of_le (h4 T s h1) with e | e
      · exact ih c.toNat (by have := h3.1.1.nn; omega) U c rfl ((F.sg U c lt.le).mp h3.1.1) e (h2 U c h3 e)
      · subst e; rw [sg_eq R h3.1.1 h1.1.1]; exact hv
  exact fun V b => key _ V b rfl

theorem inh_rd (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) {T : ℤ → S.E} (hv : Vl X T v) (hp : Ps X (Pi X z) T s)
    (Good : (ℤ → S.E) → ℤ → Prop) (H0 : ∀ V b, Ps X (Pi X z) V b → s < b → Good V b)
    (H : ∀ V b, Sg X (Pi X z) V b → s < b → Good V b → Pb X V T s ∧ ∀ U c, Pb X V U c → s < c → Good U c) : Rd X z v := by
  exact Or.inl ⟨T, s, hp, fun V b hV hb =>
    inh R hX hz o hv Good H V b hV.1 hb (H0 V b hV hb), hv⟩

theorem Rd.last (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) (h : Rd X z v) :
    (∃ U a, Ps X (Pi X z) U a ∧ (∀ W b, Ps X (Pi X z) W b → b ≤ a) ∧ Vl X U v) ∨
      ((∀ U a, ¬ Ps X (Pi X z) U a) ∧ v = 2 * bt X z) := by
  obtain ⟨Q, hQ⟩ := sg_bd R hX hz o
  rcases h with ⟨U, a, p, m, k⟩ | h
  · rcases last_of (P := Ps X (Pi X z)) (Q := Q) (fun W b h => hQ W b h.1) with no | ⟨W, b, w, l⟩
    · exact (no _ _ p).elim
    refine Or.inl ⟨W, b, w, l, ?_⟩
    rcases lt_or_eq_of_le (l _ _ p) with e | e
    · exact m W b w e
    · subst e; rw [sg_eq R w.1 p.1]; exact k
  · exact Or.inr h

end EB
