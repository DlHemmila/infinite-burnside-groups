import InfiniteBurnside.Even.Witness

/-!
# The strong projection for distances above 59.5 laps

`X` lies behind and `z` far ahead on the line `f`, and the two readings differ by more than 238 quarter laps. Then the run of `f` on the common end of `z` has at least 36 laps,
and `z` has the same reading on `X` as `f`. With 46 laps this is the unconditional reading (`long'`). With fewer laps the readings at both ends of the run have a large error:

* **Entrance.** `f` is not overhanging, otherwise `exit_R` makes the error at the end of `X` small. With 39 laps its gate is passed. With fewer laps the error at the entrance is so large
  that `enter` gives a line with a longer period between each earlier signal with the period of `f` and `f` itself. So the count is zero and the gate is 27.
* **Exit.** The large error at the end of `z` gives a line `W` (`wit`) that runs over the exit. Seen from `X` its two ends separate exactly at the end of `f` (`split`). By the
  lemma on three signals everything between `f` and `W` is overhanging, shorter than 46 laps and hidden from the other end of `W`. So nothing between them counts, and all later
  signals inherit the value of `f`.
-/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X V f : ℤ → S.E} {u z : Obj S}

/-- The coordinate of `f` on the path from `u` to its positive end. -/
theorem rv_co (R : Rules S n) (hf : Lin S f) (hu : u.ok) (o : Off f u) :
    ∃ c, (∀ q, Rv f u ≤ q + c → T u (.nd f) q = some (f (q + c))) ∧ T u (.nd f) (Rv f u - 1 - c) ≠ some (f (Rv f u - 1)) ∧
      (∀ (W : ℤ → S.E) (x y : ℤ), On (T u (.nd f)) W x y → On (pth (rvl f) u) (rvl (shf W (-c))) (-(y + c)) (-(x + c))) ∧
      ∀ q, pth (rvl f) u (-1 - c - q) = (T u (.nd f) q).map S.inv := by
  obtain ⟨s, hs⟩ := T_rev R (u := .nd f) (v := u) hf hu o.1
  have h1 := Lv_spec R hf.rvl hu o.rvl
  have back : ∀ q, pth (rvl f) u q = (T u (.nd f) (s - q)).map S.inv := fun q => by
    unfold pth
    rw [rvl_rvl, hs, show s - (s - q) = q by ring, Option.map_map, show S.inv ∘ S.inv = id from funext S.inv_inv, Option.map_id, id]
  refine ⟨-1 - s, fun q hq => ?_, fun hc => h1.2 ?_, fun W x y h p h3 h4 => ?_, fun q => by rw [back]; congr 2; ring⟩
  · unfold Rv at hq
    have := h1.1 (s - q) (by omega)
    unfold pth at this; rw [rvl_rvl] at this
    rw [hs, this, Option.map_some, rvl_apply, S.inv_inv]; congr 2; ring
  · unfold Rv at hc
    rw [back, show s - Lv (rvl f) u = -Lv (rvl f) u - 1 - (-1 - s) by ring, hc, Option.map_some, rvl_apply]; congr 3; ring
  · rw [back, h (s - p) (by omega) (by omega), Option.map_some, rvl_apply, shf_apply]; congr 3; ring

/-- The run of `f` between `u` and `z`. -/
theorem rv_run (R : Rules S n) (hf : Lin S f) (hu : u.ok) (hz : z.ok) (a : Adm u z) (ou : Off f u) (oz : Off f z)
    (h : 7 * per f ≤ Lv f z - Rv f u) {c : ℤ} (h1 : ∀ q, Rv f u ≤ q + c → T u (.nd f) q = some (f (q + c))) :
    (∀ q, q + c < Lv f z → T u z q = T u (.nd f) q) ∧ ∀ q, Rv f u ≤ q + c → T u z q = pth f z (q + c) := by
  have h2 := (Lv_spec R hf hz oz).1
  have h3 := T_ex R (u := u) (v := .nd f) (u' := .nd (rvl f)) (v' := z) hu hf hf.rvl hz ou.1.symm oz.2 a (hf.shf c)
    (x := Rv f u - c) (c := c) (m := (Lv f z - Rv f u).toNat) (by rw [per_shf]; omega)
    (fun q hq hq' => h1 q (by omega)) (fun q hq hq' => h2 (q + c) (by omega))
  exact ⟨fun q hq => h3.1 q (by omega), fun q hq => h3.2 q (by omega)⟩

/-- If the run on the path from the negative end of `X` is not the longer one. -/
theorem far_half (R : Rules S n) (hf : Cur S f) (hX : Cur S X) (hne : ¬ SL X f) (hz : z.ck) (oz : Off f z) (o : Off X z)
    (h : 238 * per f < vv f z - vv f (.nd X)) (hm : Rv f (.nd X) ≤ Rv f (.nd (rvl X))) : vv X z = vv X (.nd f) := by
  have p := hf.1.pos
  have n1 : ¬ SL f X := fun h => hne h.symm
  have n1' : ¬ SL f (rvl X) := fun h => n1 h.rvl_right
  have k1 : (Obj.nd X).ck := hX
  have k2 : (Obj.nd (rvl X)).ck := hX.rvl
  have o1 : Off f (.nd X) := off_nd n1
  have o2 : Off f (.nd (rvl X)) := off_nd n1'
  have e0 : vv f (.nd (rvl X)) = vv f (.nd X) := vv_SL R hf hX hX.rvl n1 (SL.rvl _)
  have b1 := vv_near R hf hz oz
  have b2 := vv_near R hf k2 o2
  have hv := vv_rd R hX (show (Obj.nd f).ck from hf) (off_nd hne)
  rw [e0] at b2
  set L := Lv f z with hL
  set m := Rv f (.nd (rvl X)) with hm'
  set r : ℤ := ((per f : ℕ) : ℤ) with hr
  have len : 36 * r ≤ L - m := by omega
  -- coordinates on the paths from the two ends of `X`
  obtain ⟨c, A1, A2, A3, A4⟩ := rv_co R hf.1 k2.ok o2
  obtain ⟨B1, B2⟩ := rv_run R hf.1 k2.ok hz.ok o.2 o2 oz (by omega) A1
  have B3 : ∀ q, m ≤ q + c → q + c < L → T (.nd (rvl X)) z q = some (f (q + c)) := fun q h1 h2 => by rw [B1 q h2]; exact A1 q h1
  obtain ⟨c', k3, _⟩ := run_of R hf.1 (u := .nd X) (v := z) hX.1 hz.ok o.1 o1 oz (by omega)
  have C := cw_spec R hX.1 hz.ok o
  obtain ⟨_, w1⟩ := C.key R hX.1 hz.ok o (hf.1.shf c) (x := m - c) (c := c - c') (fun q h3 h4 => by
    rw [per_shf] at h4; exact B3 q (by omega) (by omega)) (fun q h3 h4 => by
    rw [per_shf] at h4
    simp only; unfold pth; rw [rvl_rvl, k3 _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring)
  set w := cw X z with hw
  have pi : ∀ q ≥ 0, Pi X z q = T (.nd (rvl X)) z (w + q) := fun q hq => by rw [Pi_nn hq]; rfl
  set F := shf f (c + w) with hF
  have cF : Cur S F := hf.shf _
  have nF : ¬ SL X F := fun h => hne (h.trans (SL.shf f _).symm)
  have pF : (per F : ℤ) = r := by rw [hF, per_shf]
  have on : On (Pi X z) F (m - c - w) (L - c - w) := fun q h3 h4 => by
    rw [pi q (by omega), B3 _ (by omega) (by omega), hF]; simp only [shf_apply]; congr 2; ring
  have hvF : Rd X (.nd F) (vv X (.nd f)) := rd_shf R hX hf hne _ hv
  by_cases c46 : 46 * r ≤ L - m
  · exact vv_eq R (long' R hX hz.ok o cF nF (x := m - c - w) (by rw [pF]; exact on.mono le_rfl (by omega)) hvF)
  obtain ⟨a, a1, sF, onF⟩ := sg_of (t := Pi X z) (fun q hq => Pi_neg hq) cF nF on (by rw [pF]; omega)
  have nn := sF.nn
  -- the run begins exactly where `f` is reached
  have a2 : a = m - c - w := by
    by_contra hc
    refine A2 ?_
    have := onF (m - 1 - c - w) (by omega) (by omega)
    rw [pi _ (by omega), show w + (m - 1 - c - w) = m - 1 - c by ring, B1 _ (by omega)] at this
    rw [this, hF]; simp only [shf_apply]; congr 2; ring
  have nov : ¬ Overhang X (Pi X z) F a := by
    rintro ⟨W, b, h1, h2, h3, h4⟩
    rw [pF] at h4
    have l1 := (sg_two R h1 sF h2 h1.2.2.1).2
    rw [pF] at l1
    have b0 := h1.nn
    have pW := h1.1.1.pos
    have onW : On (Pi X z) W b (max (b + 27 * per W) (a + 8 * r)) := fun q h5 h6 => by
      by_cases h7 : q < a + 8 * r
      · exact h4 q h5 h7
      · exact h1.2.2.1 q h5 (by omega)
    have t := A3 (shf W (-w)) (b + w) (max (b + 27 * per W) (a + 8 * r) + w) (fun q h5 h6 => by
      rw [← B1 q (by omega)]
      have := onW (q - w) (by omega) (by omega)
      rw [pi _ (by omega), show w + (q - w) = q by ring] at this
      rw [this]; rfl)
    have cW : Cur S (shf (shf W (-w)) (-c)) := (h1.1.shf _).shf _
    have nW : ¬ SL f (shf (shf W (-w)) (-c)) := fun h =>
      sg_ne R hX hz.ok o h1 sF h2 (((SL.shf W _).trans (SL.shf _ _)).trans (h.symm.trans (SL.shf f _)))
    have := exit_R R hf k2 o2 cW nW (x := b + w + c) (y := max (b + 27 * per W) (a + 8 * r) + w + c) t (by omega) (by omega)
      (by rw [per_shf, per_shf]; omega)
    rw [e0] at this
    omega
  have E1 : ∀ p ≥ 0, p < L - c - w → Pi X z p = T (.nd (rvl X)) (.nd f) (w + p) := fun p h1 h2 => by rw [pi p h1, B1 _ (by omega)]
  -- the gate is passed
  have ps : Ps X (Pi X z) F a := by
    have nx : ∀ {U b}, Sg X (Pi X z) U b → b < a → per U = per F → ∃ V v, Sg X (Pi X z) V v ∧ b < v ∧ v < a ∧ per F < per V ∨ 39 * r ≤ L - m := by
      intro U b hU hl pU
      by_cases c39 : 39 * r ≤ L - m
      · exact ⟨U, b, Or.inr c39⟩
      have og : Off (rvl f) (.nd (rvl X)) := o2.rvl
      have vg : vv (rvl f) (.nd (rvl X)) = - vv f (.nd X) := by rw [vv_rvl R hf k2 o2, e0]
      have lg : Lv (rvl f) (.nd (rvl X)) = - m := by rw [hm']; unfold Rv; ring
      have pg : per (rvl f) = per f := per_rvl _
      obtain ⟨V, x, hV, nV, big, onV, l1, key⟩ := enter R hf.rvl k2 og (by rw [vg, lg, pg]; omega)
      rw [lg] at l1
      rw [pg] at big
      have pV := hV.1.pos
      have l3 := (sg_two R hU sF hl hU.2.2.1).2
      rw [pF] at l3
      have b0 := hU.nn
      -- the line `V` ends before `f` does
      have l2 : - x ≤ L := by
        by_contra hc
        have : rvl f = V := cur_eq R hf.rvl hV (a := -L) (b := -m) (fun q h1 h2 => by
          have e1 := (Lv_spec R hf.1.rvl k2.ok og).1 q (by rw [lg]; exact h2)
          rw [onV q (by omega) (by omega)] at e1; exact (Option.some.inj e1).symm) (Or.inl (by rw [pg]; omega))
        exact nV (by rw [← this]; exact SL.refl _)
      have pU' : per U = per f := by have := pF; have h' : (per U : ℤ) = per F := by rw [pU]
                                     omega
      have nU : ¬ SL (rvl f) (rvl (shf U (-(c + w)))) := fun h => sg_ne R hX hz.ok o hU sF hl
        (((SL.shf U _).trans (SL.rvl _)).trans (h.symm.trans ((SL.rvl f).symm.trans (SL.shf f _))))
      have k := key (rvl (shf U (-(c + w)))) (-(b + 27 * r) - c - w) (hU.1.shf _).rvl nU (by rw [per_rvl, per_shf, pg]; exact pU') (fun q h1 h2 => by
        rw [per_rvl, per_shf, pU'] at h2
        have e1 := A4 (-1 - c - q)
        rw [show -1 - c - (-1 - c - q) = q by ring] at e1
        have e2 := hU.2.2.1 (-1 - c - q - w) (by omega) (by rw [pU']; omega)
        rw [E1 _ (by omega) (by omega), show w + (-1 - c - q - w) = -1 - c - q by ring] at e2
        rw [e1, e2, Option.map_some, rvl_apply, shf_apply]; congr 3; ring)
      rw [per_rvl, per_shf, pU'] at k
      -- seen forwards
      have cV : Cur S (shf (rvl V) (c + w)) := hV.rvl.shf _
      have pV' : per (shf (rvl V) (c + w)) = per V := by rw [per_shf, per_rvl]
      have onP : On (Pi X z) (shf (rvl V) (c + w)) (-(x + 27 * per V) - c - w) (-x - c - w) := fun q h1 h2 => by
        have e1 := A4 (w + q)
        have e2 := onV (-1 - c - (w + q)) (by omega) (by omega)
        rw [E1 q (by omega) (by omega)]
        have e3 := congrArg (Option.map S.inv) (e1.symm.trans e2)
        rw [Option.map_map, show S.inv ∘ S.inv = id from funext S.inv_inv, Option.map_id, id] at e3
        rw [e3, Option.map_some]; simp only [shf_apply, rvl_apply]; congr 3; ring
      have nV' := not_self R hX hz.ok o (onP.mono le_rfl (show -(x + 27 * per V) - c - w + 7 * per (shf (rvl V) (c + w)) ≤ _ by rw [pV']; omega)) (by rw [pV']; exact pV)
      obtain ⟨v, v1, sV, onV'⟩ := sg_of (t := Pi X z) (fun q hq => Pi_neg hq) cV nV' onP (by rw [pV']; omega)
      refine ⟨_, v, Or.inl ⟨sV, ?_, by omega, by rw [pV']; have := pF; omega⟩⟩
      rcases lt_trichotomy b v with h1 | h1 | h1
      · exact h1
      · subst h1
        have := congrArg per (sg_eq R hU sV)
        rw [pV'] at this; omega
      · have := (sg_two R sV hU h1 onV').2
        rw [pU'] at this; omega
    refine ⟨sF, onF.mono le_rfl ?_⟩
    by_cases c39 : 39 * r ≤ L - m
    · have : gt X (Pi X z) F a * per F = 27 * per F ∨ gt X (Pi X z) F a * per F = 39 * per F := by
        unfold gt; rw [if_neg nov]; split <;> simp
      omega
    · have none : Ct X (Pi X z) (per F) a = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro b ⟨b1, ⟨U, hU, pU, _⟩, b3⟩
        obtain ⟨V, v, ⟨sV, v1, v2, v3⟩ | h'⟩ := nx hU b1 pU
        · have := b3 V v sV v1 v2; omega
        · exact c39 h'
      have : gt X (Pi X z) F a = 27 := by
        unfold gt; rw [if_neg nov, none, Set.ncard_empty, if_neg (by simp [EWords.tm, EWords.ones])]
      rw [this]; omega
  -- the line over the exit
  have sp := Lv_spec R hf.1 hz.ok oz
  obtain ⟨W, x, hW, nW, onW, w1', _, w3, _, _⟩ := wit R hf hz oz (by omega)
  have pW := hW.1.pos
  have E2 : ∀ p, a ≤ p → Pi X z p = pth f z (p + w + c) := fun p h1 => by
    rw [pi p (by omega), B2 _ (by omega)]; congr 1; ring
  have xm : m < x := by
    by_contra hc
    have : f = W := cur_eq R hf hW (a := m) (b := L) (fun q h1 h2 =>
      Option.some.inj ((sp.1 q h2).symm.trans (onW q (by omega) (by omega)))) (Or.inl (by omega))
    exact nW (by rw [this]; exact SL.refl _)
  have pW' : per (shf W (c + w)) = per W := per_shf _ _
  have onP : On (Pi X z) (shf W (c + w)) (x - c - w) (x - c - w + 27 * per W) := fun q h1 h2 => by
    rw [E2 q (by omega), onW _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring
  have nX := not_self R hX hz.ok o (onP.mono le_rfl (show x - c - w + 7 * per (shf W (c + w)) ≤ _ by rw [pW']; omega)) (by rw [pW']; exact pW)
  obtain ⟨s, s1, sW, onW'⟩ := sg_of (t := Pi X z) (fun q hq => Pi_neg hq) (hW.shf _) nX onP (by rw [pW'])
  have nFW : ¬ SL F (shf W (c + w)) := fun h => nW ((SL.shf f _).trans (h.trans (SL.shf W _).symm))
  have as : a < s := by
    by_contra hc
    have : F = shf W (c + w) := cur_eq R cF (hW.shf _) (a := a) (b := L - c - w) (fun q h1 h2 =>
      Option.some.inj ((onF q h1 h2).symm.trans (onW' q (by omega) (by omega)))) (Or.inl (by rw [pF]; omega))
    exact nFW (by rw [this]; exact SL.refl _)
  obtain ⟨d, DW⟩ := branch R hX hz.ok o sF sW as
  -- its two ends separate at the end of `f`
  have hd : d = L - c - w := by
    have nW' := nl_rvl nW
    have low := (DW.low F a sF as).1
    rw [pF] at low
    have nXW := nl_rvl nX
    have kW : (Obj.nd (rvl W)).ok := hW.1.rvl
    have oXW : Off X (.nd (rvl W)) := off_nd (fun h => nXW (by rw [rvl_shf]; exact h.trans (SL.shf _ _)))
    have eq : pth X (.nd (rvl (shf W (c + w)))) = pth X (.nd (rvl W)) := by rw [rvl_shf]; exact pth_shf R hX.1 hW.1.rvl oXW _
    have pb : ∀ p ≥ 0, Pi X (.nd (rvl (shf W (c + w)))) p = T (.nd (rvl X)) (.nd (rvl W)) (w + p) := fun p hp => by
      rw [Pi_nn hp, DW.pos, eq]; rfl
    have spb := Lv_spec R hf.1 (z := .nd (rvl W)) kW (off_nd nW')
    have ex := (T_ex R (u := .nd (rvl X)) (v := .nd (rvl W)) (u' := .nd (rvl f)) (v' := .nd (rvl W)) hX.1.rvl kW hf.1.rvl kW oXW.2 (off_nd nW').2 oXW.2
      (hf.1.shf c) (x := m - c) (c := c) (m := 7 * per f) (by rw [per_shf]) (fun q h1 h2 => by
        push_cast at h2
        have e1 := pb (q - w) (by omega)
        rw [DW.dif.1 _ (by omega), onF _ (by omega) (by omega), show w + (q - w) = q by ring] at e1
        rw [← e1, hF]; simp only [shf_apply]; congr 2; ring) (fun q h1 h2 => by
        push_cast at h2
        exact spb.1 (q + c) (by omega))).2
    have run : ∀ p, a ≤ p → p + w + c < Lv f (.nd (rvl W)) → Pi X (.nd (rvl (shf W (c + w)))) p = some (f (p + w + c)) := fun p h1 h2 => by
      rw [pb p (by omega), ex _ (by omega), ← spb.1 _ h2]; unfold pth; congr 1; ring
    refine (DW.dif).uniq ⟨fun p h1 => ?_, ?_⟩
    · by_cases h2 : p < d
      · exact DW.dif.1 p h2
      · rw [run p (by omega) (by omega), onF p (by omega) h1, hF]; simp only [shf_apply]; congr 2; ring
    · rw [run _ (by omega) (by omega), E2 _ (by omega), show L - c - w + w + c = L by ring]
      exact fun h => sp.2 h.symm
  have EW := fr_of R hX hz.ok o sW
  have onFd : On (Pi X z) F a d := by rw [hd]; exact onF
  -- what lies between them does not count
  have mid : ∀ V b, Sg X (Pi X z) V b → a < b → b < s → per V < per (shf W (c + w)) ∧ gt X (Pi X z) V b = 46 ∧
      ¬ On (Pi X z) V b (b + 46 * per V) ∧ ¬ On (Pi X (.nd (rvl (shf W (c + w))))) V b (b + 15 * per V) := by
    intro V b hV h1 h2
    obtain ⟨q1, q2, q3, q4⟩ := several R DW sF hV h1 h2 onFd
    have pV := hV.1.1.pos
    refine ⟨q2, if_pos ⟨F, a, sF, h1, q1, q3⟩, fun h3 => q4 ?_, q4⟩
    have l := (sg_two R hV sW h2 h3).2
    have cs := back_sees R hX sW.1 sW.2.1 ((EW.sg V b h2.le).mpr hV) (sg_ne R hX hz.ok o hV sW h2) (m := 46 * per V)
      (fun q h4 h5 => by rw [EW.ag q (by omega)]; exact h3 q h4 h5) (Or.inl le_rfl)
    exact cs.2.2.2.1.mono le_rfl (by omega)
  have hvl := (rd_end R hX cF nF).mp hvF
  refine vv_eq R (inh_rd R hX hz.ok o hvl ps (fun _ b => s ≤ b) (fun V b hV h1 => ?_) (fun V b hV h1 h2 => ?_))
  · by_contra h2
    obtain ⟨_, g, h3, _⟩ := mid V b hV.1 h1 (by omega)
    have := hV.2; rw [g] at this; exact h3 this
  have EV := fr_of R hX hz.ok o hV
  obtain ⟨e, D⟩ := branch R hX hz.ok o sF hV h1
  have de : d ≤ e ∧ (b = s → rvl V = rvl (shf W (c + w))) := by
    rcases lt_or_eq_of_le h2 with h3 | h3
    · exact ⟨(D.ordered DW h3).le, fun h => by omega⟩
    · subst h3
      have := sg_eq R hV sW
      subst this
      exact ⟨le_of_eq (DW.dif.uniq D.dif), fun _ => rfl⟩
  refine ⟨⟨⟨(EV.sg F a h1.le).mpr sF, sF.loc (by rw [pF]; omega) D.dif.1⟩, Or.inl ((EV.ps F a h1).mpr ps)⟩, fun U b' hU h3 => ?_⟩
  by_contra h4
  have l := EV.pb R hX hV.1 hV.2.1 hU.1
  have sU := (EV.sg U b' l.le).mp hU.1.1
  obtain ⟨m1, m2, m3, m4⟩ := mid U b' sU h3 (by omega)
  have bk := pb_gate R hX hz.ok o hV hU (fun h => m3 (by have := h.2; rwa [m2] at this))
  rw [m2] at bk
  have pU := sU.1.1.pos
  rcases lt_or_eq_of_le h2 with h5 | h5
  · by_cases h6 : b' + 46 * per U ≤ e
    · exact m3 (fun q h7 h8 => by rw [← D.dif.1 q (by omega)]; exact bk q h7 h8)
    · have := (several R D sU sW (by omega) h5 (fun q h7 h8 => by rw [← D.dif.1 q h8]; exact bk q h7 (by omega))).1
      omega
  · refine m4 ?_
    rw [← de.2 h5.symm]; exact bk.mono le_rfl (by omega)

/-- **The strong projection.** -/
theorem far_S (R : Rules S n) {f X : ℤ → S.E} {z : Obj S} (hf : Cur S f) (hX : Cur S X) (hne : ¬ SL X f) (hz : z.ck) (oz : Off f z)
    (o : Off X z) (h : 238 * per f < vv f z - vv f (.nd X)) : vv X z = vv X (.nd f) := by
  rcases le_total (Rv f (.nd X)) (Rv f (.nd (rvl X))) with c | c
  · exact far_half R hf hX hne hz oz o h c
  · have n1 : ¬ SL f X := fun h => hne h.symm
    have := far_half R hf hX.rvl (fun h => hne h.rvl_left) hz oz o.rvl (by rw [vv_SL R hf hX hX.rvl n1 (SL.rvl _)]; exact h)
      (by rw [rvl_rvl]; exact c)
    rw [vv_rvl R hX hz o, vv_rvl R hX (show (Obj.nd f).ck from hf) (off_nd hne)] at this
    omega

end EB

