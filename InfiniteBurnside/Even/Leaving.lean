import InfiniteBurnside.Even.Origin

/-!
# The exit lemma

An object `z` leaves the line `X` at the place `L = Lv X z`. If a long run of another line `V` passes over this place, the reading of `z` is at most
`L / r + 2 + 1 / (2 r)` laps, as good as the position itself. Without such a run a reading can lie up to `9.5` laps above the position.

`exit_L` and `exit_R` are the lemma at the two places where `z` leaves `X`. The reading is the position or the mean of the positions of the two ends of a signal (`rd_ini`).
-/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X V : ℤ → S.E} {z : Obj S}

/-- **Exit lemma.** -/
theorem exit_L (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) (hV : Cur S V) (nV : ¬ SL X V) {x y : ℤ}
    (h : On (pth X z) V x y) (h1 : x + 8 * per X ≤ Lv X z) (h2 : Lv X z ≤ y) (h3 : x + 27 * per V ≤ y) :
    vv X z ≤ 4 * Lv X z + 8 * per X + 2 := by
  have pX := hX.1.pos
  have pV := hV.1.pos
  have hz' := hz.ok
  have B := bt_bd R hX hz' o
  have sp := Lv_spec R hX.1 hz' o
  set L := Lv X z with hL
  rcases rd_ini R hX hz' o (vv_rd R hX hz o) with e | ⟨W, a, hW, e1, e⟩
  · omega
  by_contra hc
  have pW := hW.1.1.pos
  have nW := hW.2.1
  have nW' : ¬ SL X (rvl W) := fun h => nW h.rvl_right
  have cW' : Cur S (rvl W) := hW.1.rvl
  have oW : Off X (.nd W) := off_nd nW
  have oW' : Off X (.nd (rvl W)) := off_nd nW'
  have B' := bt_bd R hX (z := .nd (rvl W)) cW'.1 oW'
  -- the back end follows `X` beyond `L`
  have far : L + 1 ≤ Lv X (.nd (rvl W)) := by omega
  have vx : ∀ q, x ≤ q → q < L → V q = X q := fun q h4 h5 => Option.some.inj ((h q h4 (by omega)).symm.trans (sp.1 q h5))
  obtain ⟨f1, _, f3, _⟩ := front R hX hz' o hW.1 nW (y := a + 27 * per W) (by omega) hW.2.2.1
  have f0 := ray R hX hz' o hW.1 nW (hW.2.2.1.mono le_rfl (by omega))
  rw [← hL] at f0
  set w := cw X z with hw
  have on0 := hW.2.2.1.pth (by omega)
  rw [← hw] at on0
  set W₁ := shf W (-w) with hW1
  have cW₁ : Cur S W₁ := hW.1.shf _
  have p₁ : per W₁ = per W := per_shf _ _
  have a0 := hW.nn
  by_cases hs : SL V W
  · -- the line of the signal is `V`
    have hu : (Obj.nd (rvl X)).ok := hX.1.rvl
    have ep : per W = per V := by obtain ⟨c, h' | h'⟩ := hs <;> rw [h', per_shf]; rw [per_rvl]
    have same : V = W₁ := one_run R (u := .nd (rvl X)) hu hz' o.2 hV.1 (off_x nV) (hs.trans (SL.shf _ _)) (x := x) (x' := w + a)
      (h.mono le_rfl (by omega)) (on0.mono le_rfl (by omega))
    have adm : Adm (.nd (rvl W)) (.nd W) := by
      rintro ⟨c, hc'⟩
      refine no_rvl R hW.1.1 (c := c) (c' := 0) ?_
      funext q; simp only [shf_apply, add_zero]; exact (hc' q).symm
    have := run_sub R hX.1 (u := .nd (rvl W)) (v := .nd W) cW'.1 hW.1.1 adm oW' oW (x := L - 8 * per X - w) (y := L - w) (c := w) (by omega)
      (fun q h4 h5 => by
        rw [T_line R hW.1.1]
        have := vx (q + w) (by omega) (by omega)
        rw [same] at this
        simp only [hW1, shf_apply] at this
        rw [← this]; congr 2; ring)
    omega
  have ns : ¬ SL V W₁ := fun h => hs (h.trans (SL.shf _ _).symm)
  have neq : V ≠ X := fun h => nV (by rw [h]; exact SL.refl _)
  -- `V` has the larger period, and less than eight of its laps lie before `L`
  have before : L - x < 7 * per X + per V := by
    by_contra hc'
    exact neq (R.contact hX.1 hV.1 (a := x) (b := L) (fun q h4 h5 => (vx q h4 h5).symm) (by omega)).symm
  have big : per X < per V := by
    by_contra hc'
    exact neq (R.contact hV.1 hX.1 (a := x) (b := L) vx (by omega))
  -- the paths from `X⁻` to the two ends of `W` separate at `L`
  have pt : ∀ q < w + a + 27 * per W, pth X (.nd W) q = pth X z q := fun q hq => f1.1 q (by omega)
  have spW := Lv_spec R hX.1 (z := .nd (rvl W)) cW'.1 oW'
  have hb : Dif (T (.nd (rvl X)) (.nd W)) (T (.nd (rvl X)) (.nd (rvl W))) L := by
    refine ⟨fun q hq => ?_, fun e' => ?_⟩
    · exact ((pt q (by omega)).trans (sp.1 q hq)).trans (spW.1 q (by omega)).symm
    · exact sp.2 ((pt L (by omega)).symm.trans (e'.trans (spW.1 L (by omega))))
  have oX : Off W (.nd (rvl X)) := off_x nW
  -- the piece of `W` on the path to `z` and the piece of `V` overlap
  have meet : ∀ u v : ℤ, x ≤ u → w + a ≤ u → v ≤ y → v ≤ w + a + 27 * per W → (u + 15 * per V ≤ v ∨ u + 15 * per W ≤ v) → False := fun u v h4 h5 h6 h7 h8 =>
    ns (by rw [cur_eq R hV cW₁ (a := u) (b := v) (fun q h9 h10 => Option.some.inj ((h q (by omega) (by omega)).symm.trans (on0 q (by omega) (by omega))))
      (by rw [p₁]; exact h8)]; exact SL.refl _)
  by_cases late : w + a ≤ L
  · have := after_a R (u := .nd (rvl X)) hX.1.rvl hW.1.1 oX hb (x := w + a) (c := -w) (m := 7 * per W) le_rfl (fun q h4 h5 => by
      have := (pt q (by omega)).trans (on0 q h4 (by omega))
      simpa [hW1, shf_apply] using this)
    exact meet L (min y (w + a + 27 * per W)) (by omega) late (min_le_left _ _) (min_le_right _ _) (by omega)
  · by_cases ends : y ≤ w + a + 27 * per W
    · -- the path to the end of `W` contains the whole run of `V`
      have nVW : ¬ SL V W := hs
      have on1 : On (T (.nd (rvl X)) (.nd W)) V x y := fun q h4 h5 => (pt q (by omega)).trans (h q h4 h5)
      have := (after_s R (u := .nd (rvl X)) hX.1.rvl hW.1 hV oX nVW hb (y := max L (x + 4 * per V - 1)) (e := y) (le_max_left _ _)
        (on1.mono (by omega) le_rfl)).1
      omega
    · exact meet (w + a) (w + a + 27 * per W) (by omega) le_rfl (by omega) le_rfl (by omega)

/-- The same at the other place, on the path from `z` to the positive end of `X`. -/
theorem exit_R (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) (hV : Cur S V) (nV : ¬ SL X V) {x y : ℤ}
    (h : On (pth (rvl X) z) (rvl V) (-y) (-x)) (h1 : Rv X z + 8 * per X ≤ y) (h2 : x ≤ Rv X z) (h3 : x + 27 * per V ≤ y) :
    4 * Rv X z - 8 * per X - 2 ≤ vv X z := by
  have e : Rv X z = - Lv (rvl X) z := rfl
  have := exit_L R hX.rvl hz o.rvl hV.rvl (fun h' => nV h'.rvl_left.rvl_right) (x := -y) (y := -x) h (by rw [per_rvl]; omega) (by omega)
    (by rw [per_rvl]; omega)
  rw [vv_rvl R hX hz o, per_rvl] at this
  omega

end EB
