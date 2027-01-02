import InfiniteBurnside.Even.Windows
/-! Exact transfer of both terminal readings to adjacent orbit centres. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)
variable {g a b : G} {f : ℤ → S.E} {s c : ℤ}

theorem pivot (hf : Cur S f) (pos : 0 < s)
    (moved : g • mkL f hf ≠ mkL f hf)
    (mid : On (T (S := S) (.pt a) (.pt b)) f c (c+129*per f))
    (post : On (T (S := S) (.pt a) (.pt b)) (mv g (-s) f) (c+s) (c+s+129*per f))
    (pre : On (T (S := S) (.pt a) (.pt b)) (mv g⁻¹ s f) (c-s) (c-s+129*per f)) :
    154 < (rot R hn).turn g (.inr (mkL f hf)) := by
  let X := mkL f hf
  have hX : (rot R hn).L (.inr X) := ⟨X,rfl⟩
  have back : g⁻¹ • X ≠ X := fun e => moved (by
    change g • X = X
    exact (inv_smul_eq_iff.mp e).symm)
  have wc : 154 < (rot R hn).d (.inr X) (.inl a) (.inl b) :=
    wide R hn (u := .pt a) (v := .pt b) hf (rp_mkL hf) trivial trivial trivial ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ rfl rfl mid
  have rear : On (T (S := S) (.nd (rvl f)) (.pt b)) (mv g (-s) f) (c+s)
      (c+s+129*per (mv g (-s) f)) := by
    rw [per_mv]
    have ex := T_ex R (u := .nd (rvl f)) (v := .nd f) (u' := .pt a) (v' := .pt b)
      hf.1.rvl hf.1 trivial trivial (adm_rev R hf.1) trivial trivial
      hf.1 (x := c) (c := 0) (m := 15*per f) (by omega)
      (fun q _ _ => T_line R hf.1 _) (fun q lo hi => by
        simp only [add_zero]; exact mid q lo (by omega))
    intro q lo hi
    rw [ex.2 q (by omega),add_zero]
    exact post q lo hi
  have front : On (T (S := S) (.pt a) (.nd f)) (mv g⁻¹ s f) (c-s)
      (c-s+129*per (mv g⁻¹ s f)) := by
    rw [per_mv]
    have ex := T_ex R (u := .pt a) (v := .pt b) (u' := .nd (rvl f)) (v' := .nd f)
      trivial trivial hf.1.rvl hf.1 trivial (adm_rev R hf.1) trivial
      hf.1 (x := c) (c := 0) (m := 129*per f) (by omega)
      (fun q lo hi => mid q lo (by omega))
      (fun q _ _ => by simp only [add_zero]; exact T_line R hf.1 _)
    intro q lo hi
    rw [ex.1 q (by omega)]
    exact pre q lo hi
  have eq1 := (rp_mkL hf).trans (SL.rvl f)
  have r : 154 < (rot R hn).d (.inr (g • X)) (.inr X) (.inl b) :=
    wide R hn (u := .nd (rvl f)) (v := .pt b) (hf.mv g (-s)) (linker hf _ _) hf.rvl trivial trivial
      (off_nd (fun eq => rp_ne moved (eq.trans eq1.symm))) ⟨trivial,trivial⟩
      (vv_SL R (rp_cur _) (rp_cur _) hf.rvl (rp_ne moved) eq1) rfl rear
  have l : 154 < (rot R hn).d (.inr (g⁻¹ • X)) (.inl a) (.inr X) :=
    wide R hn (u := .pt a) (v := .nd f) (hf.mv g⁻¹ s) (linker hf _ _) trivial hf trivial
      ⟨trivial,trivial⟩ (off_nd (fun eq => rp_ne back (eq.trans (rp_mkL hf).symm)))
      rfl (vv_SL R (rp_cur _) (rp_cur _) hf (rp_ne back) (rp_mkL hf)) front
  rw [Rot.d_comm] at l
  have v := (rot R hn).ps (.inr (g • X)) (.inr X) (.inl b) ⟨_,rfl⟩ hX
    (fun e => moved (Sum.inr.inj e)) (by simp) (by simp) r
  have u := (rot R hn).ps (.inr (g⁻¹ • X)) (.inr X) (.inl a) ⟨_,rfl⟩ hX
    (fun e => back (Sum.inr.inj e)) (by simp) (by simp) l
  unfold Rot.d at wc
  rw [u,v] at wc
  exact wc

theorem large_turn {Y : ℤ → S.E} (live : (g : QQ R hn)^n ≠ 1)
    (hY : Lin S Y) (pos : 0 < s) (move : ∀ i, g • Y i = Y (i+s)) (has : Has Y 129) :
    ∃ X : Ln S, 154 < (rot R hn).turn g (.inr X) := by
  obtain ⟨a,b,f,c,hf,mid,post,pre⟩ := windows hY pos move has
  exact ⟨_,pivot R hn hf pos (no_fixed_current R hn live hY pos move _) mid post pre⟩
end EB
