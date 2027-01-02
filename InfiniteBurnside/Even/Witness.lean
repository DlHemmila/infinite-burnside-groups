import InfiniteBurnside.Even.Leaving

/-!
# What a large error of a reading shows

If the reading of `z` on `X` is larger than the position allows (`4 L + 8 r + 2`), there is a line `W` behind it (`wit`): it runs over the place `L` where `z` leaves `X`, its
positive end leaves `X` there too, and its other end follows `X` further. So the paths to the two ends of `W` separate exactly at `L`.

`enter`: if the error is larger by another seven laps, the period of `W` is larger than that of `X`, and `W` ends before every line `U` with the period of `X` that runs over `L`.
-/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X V W U f : ℤ → S.E} {u z : Obj S}

private theorem per_sl {f g : ℤ → S.E} (h : SL f g) : per g = per f := by
  obtain ⟨c, rfl | rfl⟩ := h
  · rw [per_shf]
  · rw [per_shf, per_rvl]

theorem wit (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) (h : 4 * Lv X z + 8 * per X + 2 < vv X z) :
    ∃ W x, Cur S W ∧ ¬ SL X W ∧ On (pth X z) W x (x + 27 * per W) ∧ Lv X z < x + 15 * per W ∧
      (∀ q < x + 27 * per W, pth X (.nd W) q = pth X z q) ∧ Lv X z < Lv X (.nd (rvl W)) ∧
      bt X (.nd W) = bt X z ∧ vv X z = bt X z + bt X (.nd (rvl W)) := by
  have hz' := hz.ok
  have pX := hX.1.pos
  have B := bt_bd R hX hz' o
  rcases rd_ini R hX hz' o (vv_rd R hX hz o) with e | ⟨W, a, hW, e1, e⟩
  · omega
  have nW := hW.2.1
  have nW' := nl_rvl nW
  have pW := hW.1.1.pos
  have B' := bt_bd R hX (z := .nd (rvl W)) hW.1.1.rvl (off_nd nW')
  have a0 := hW.nn
  obtain ⟨f1, _, _, _⟩ := front R hX hz' o hW.1 nW (y := a + 27 * per W) (by omega) hW.2.2.1
  have f0 := ray R hX hz' o hW.1 nW (hW.2.2.1.mono le_rfl (by omega))
  have on0 := hW.2.2.1.pth (by omega)
  have s1 := pth_shf R hX.1 hW.1.1 (off_nd nW) (-cw X z)
  have s2 := pth_shf R hX.1 hW.1.1.rvl (off_nd nW') (cw X z)
  have e2 : rvl (shf W (-cw X z)) = shf (rvl W) (cw X z) := by rw [rvl_shf, neg_neg]
  have l2 : Lv X (.nd (rvl (shf W (-cw X z)))) = Lv X (.nd (rvl W)) := by
    rw [e2]; exact (show Lvs X _ _ from by unfold Lvs; rw [s2]; exact Lv_spec R hX.1 (z := .nd (rvl W)) hW.1.1.rvl (off_nd nW')).eq
  refine ⟨shf W (-cw X z), cw X z + a, hW.1.shf _, fun h => nW (h.trans (SL.shf _ _).symm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [per_shf]; exact on0.mono le_rfl (by omega)
  · rw [per_shf]; exact f0
  · intro q hq; rw [per_shf] at hq; rw [s1]; exact f1.1 q (by omega)
  · rw [l2]; omega
  · rw [bt_shf R hX hW.1 nW]; exact e1
  · rw [e2, bt_shf R hX hW.1.rvl nW']; exact e

/-- The paths to the two ends separate where `X` is left. -/
theorem wit_dif (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (hW : Cur S W) (nW : ¬ SL X W) {y : ℤ} (h1 : Lv X z < y)
    (h2 : ∀ q < y, pth X (.nd W) q = pth X z q) (h3 : Lv X z < Lv X (.nd (rvl W))) :
    Dif (T (.nd (rvl X)) (.nd W)) (T (.nd (rvl X)) (.nd (rvl W))) (Lv X z) := by
  have sp := Lv_spec R hX.1 hz o
  have spW := Lv_spec R hX.1 (z := .nd (rvl W)) hW.1.rvl (off_nd (nl_rvl nW))
  refine ⟨fun q hq => ?_, fun e' => ?_⟩
  · exact ((h2 q (by omega)).trans (sp.1 q hq)).trans (spW.1 q (by omega)).symm
  · exact sp.2 ((h2 _ h1).symm.trans (e'.trans (spW.1 _ h3)))

theorem enter (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) (h : 4 * Lv X z + 36 * per X + 2 < vv X z) :
    ∃ V x, Cur S V ∧ ¬ SL X V ∧ per X < per V ∧ On (pth X z) V x (x + 27 * per V) ∧ Lv X z < x + 15 * per V ∧
      ∀ U b, Cur S U → ¬ SL X U → per U = per X → On (pth X z) U b (b + 27 * per U) → x + 27 * per V < b + 27 * per U := by
  have pX := hX.1.pos
  have hz' := hz.ok
  obtain ⟨V, x, hV, nV, on1, l1, ag, l2, e1, e2⟩ := wit R hX hz o (by omega)
  have pV := hV.1.pos
  have nV' := nl_rvl nV
  have oV := off_nd nV
  have oV' := off_nd nV'
  have B := bt_bd R hX hz' o
  have B1 := bt_bd R hX (z := .nd V) hV.1 oV
  have B2 := bt_bd R hX (z := .nd (rvl V)) hV.1.rvl oV'
  have big : per X < per V := by
    by_contra hc
    have adm : Adm (S := S) (.nd V) (.nd (rvl V)) := by have := adm_rev R hV.1.rvl; rwa [rvl_rvl] at this
    obtain ⟨c, h1, _⟩ := run_of R hX.1 (u := .nd V) (v := .nd (rvl V)) hV.1 hV.1.rvl adm oV oV' (by omega)
    have : rvl V = shf X c := R.contact hV.1.rvl (hX.1.shf c) (a := Rv X (.nd V) - c) (b := Lv X (.nd (rvl V)) - c) (fun q h3 h4 => by
      have e := h1 q (by omega) (by omega)
      have e' := T_line R hV.1.rvl q
      rw [rvl_rvl] at e'
      rw [e'] at e; exact Option.some.inj e) (by rw [per_rvl, per_shf]; omega)
    exact nV' ⟨c, Or.inl this⟩
  refine ⟨V, x, hV, nV, big, on1, l1, fun U b hU nU pU onU => ?_⟩
  by_contra hc
  have b1 : Lv X z < b + 8 * per X := by
    by_contra hc'
    have : U = X := R.contact hU.1 hX.1 (a := b) (b := b + 8 * per X) (fun q h3 h4 =>
      Option.some.inj ((onU q h3 (by omega)).symm.trans ((Lv_spec R hX.1 hz' o).1 q (by omega)))) (by omega)
    exact nU (by rw [this]; exact SL.refl _)
  have ne : ¬ SL U V := fun h' => by have := per_sl h'; omega
  have := (after_s R (u := .nd (rvl X)) hX.1.rvl hV hU (off_x nV) ne (wit_dif R hX hz' o hV nV (y := x + 27 * per V) (by omega) ag l2)
    (y := max (Lv X z) (b + 4 * per U - 1)) (e := b + 27 * per U) (le_max_left _ _)
    (fun q h3 h4 => (ag q (by omega)).trans (onU q (by omega) h4))).1
  omega

/-- The common end of `z` does not run on `X` itself. -/
theorem not_self (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) {p : ℤ} (h : On (Pi X z) V p (p + 7 * per V)) (pV : 0 < per V) : ¬ SL X V := by
  have key : ∀ {f : ℤ → S.E}, Lin S f → Off f z → ∀ {x c : ℤ}, (∀ q, x ≤ q → q < x + 7 * per f → pth f z q = some (rvl f (q + c))) → False := by
    intro f hf o x c h
    obtain ⟨L, hL⟩ := T_head R hf.rvl hz o.2
    rw [rvl_rvl] at hL
    obtain ⟨b, d, k, hb⟩ := fin_apx R (u := .nd (rvl f)) hf.rvl hz o.2 (min L x - 7 * per f) (x + 7 * per f)
    have hp := hf.pos
    refine no_both R (u := .pt b) (z := .pt d) trivial trivial trivial hf ⟨trivial, trivial⟩ (x := min L x - 7 * per f + k)
      (x' := x + k) (c := -k) (c' := c - k) (fun q hq hq' => ?_) (fun q hq hq' => ?_)
    · have e1 := hb (q - k) (by omega) (by omega)
      rw [show q - k + k = q by ring, hL _ (by omega)] at e1; rw [e1]; congr 1
    · have e1 := hb (q - k) (by omega) (by omega)
      have e2 := h (q - k) (by omega) (by omega)
      unfold pth at e2
      rw [show q - k + k = q by ring, e2] at e1; rw [e1]; congr 2; ring
  have p0 := Pi_some (h p le_rfl (by omega))
  have h' : On (Pi (rvl X) z) V p (p + 7 * per V) := by rw [Pi_rvl R hX.1 hz o]; exact h
  have on1 := h.pth (by omega)
  have on2 := h'.pth (by omega)
  intro hs
  have ep := per_sl hs
  obtain ⟨c, rfl | rfl⟩ := hs
  · refine key hX.1.rvl o.rvl (x := cw (rvl X) z + p) (c := c - cw (rvl X) z) (fun q h3 h4 => ?_)
    rw [per_rvl] at h4
    rw [on2 q h3 (by rw [ep]; omega), rvl_rvl]; simp only [shf_apply]; congr 2; ring
  · refine key hX.1 o (x := cw X z + p) (c := c - cw X z) (fun q h3 h4 => ?_)
    rw [on1 q h3 (by rw [ep]; omega)]; simp only [shf_apply]; congr 2; ring

end EB
