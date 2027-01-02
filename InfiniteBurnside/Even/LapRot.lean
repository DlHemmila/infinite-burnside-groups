import InfiniteBurnside.Even.Line
import InfiniteBurnside.Even.Small

/-! Laps of the rotation system of a stage, and powers of elements that move a line along itself. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- The elements that fix a line pointwise. -/
def Fx (f : ℤ → S.E) : Subgroup G where
  carrier := {g | ∀ q, g • f q = f q}
  mul_mem' := fun {g h} a b q => by rw [mul_smul, b q, a q]
  one_mem' := fun q => one_smul _ _
  inv_mem' := fun {g} a q => by rw [inv_smul_eq_iff, a q]

theorem Fx_fin (f : ℤ → S.E) : Finite (Fx f) := by
  have : Finite (MulAction.stabilizer G (S.src (f 0))) := S.stab _
  refine Set.Finite.to_subtype ((Set.toFinite (MulAction.stabilizer G (S.src (f 0)) : Set G)).subset (fun h hh => ?_))
  show h • S.src (f 0) = S.src (f 0)
  rw [← S.smul_src, hh 0]

variable (R : Rules S n) (hn : 311 < n)

/-- Shifting the line by `j` laps changes the readings by `2 * j`. -/
theorem p_shift {X : Ln S} {g : G} {j : ℤ} (h : ∀ q, g • rp X q = rp X (q + j * per (rp X))) :
    ∀ z, z ≠ .inr X → (rot R hn).p (.inr X) (g • z) = (rot R hn).p (.inr X) z + 2 * j := by
  intro z hz
  have hX := rp_cur X
  have hp := hX.1.pos
  have e0 : mv g (-(j * per (rp X))) (rp X) = rp X := by
    funext q
    rw [mv_apply, h]; congr 1; ring
  have gX : g • rp X = shf (rp X) (j * per (rp X)) := by funext q; exact h q
  have e1 := vv_toO R hX g z (fun U hU h1 => hz (by
    have h2 : SL (g • rp X) (g • rp U) := by
      have h3 : SL (rp X) (g • rp X) := by rw [gX]; exact SL.shf _ _
      exact h3.symm.trans h1
    have h4 : g • X = g • U := by
      rw [← mkL_rp X, ← mkL_rp U, smul_mkL, smul_mkL]; exact (mkL_eq _ _).mpr h2
    rw [hU, smul_left_cancel g h4]))
  have e2 := vv_mv R hX (toO_ck z) (off_ne hz) g (-(j * per (rp X)))
  rw [e0] at e2
  show rd _ _ = rd _ _ + _
  rw [e1, e2, show vv (rp X) (toO z) - 4 * -(j * per (rp X) : ℤ) - (origins S).choose X = vv (rp X) (toO z) - (origins S).choose X + 4 * (per (rp X) * j) by ring,
    rd_add _ _ hp]

/-- An element that preserves a line shifts it by laps or reverses it. -/
theorem keep_line {X : Ln S} {g : G} (h : g • X = X) : (∃ j : ℤ, ∀ q, g • rp X q = rp X (q + j * per (rp X))) ∨ (∃ c : ℤ, ∀ q, g • rp X q = rvl (rp X) (q + c)) := by
  have h1 := (rp_smul g X).symm
  rw [h] at h1
  obtain ⟨c, h2 | h2⟩ := h1
  · obtain ⟨j, hj⟩ := shift_dvd (rp_cur X).1 (fun q => congrFun h2 q)
    exact Or.inl ⟨j, fun q => by have := congrFun h2 q; rw [hj] at this; rw [mul_comm j]; exact this⟩
  · exact Or.inr ⟨c, fun q => congrFun h2 q⟩

theorem rot_lap : (rot R hn).Lap where
  t := by
    rintro _ ⟨X, rfl⟩
    refine ⟨sh (rp X), ?_, fun z hz => ?_, rfl⟩
    · have := mkL_shift (rp_cur X) 1
      rw [mkL_rp, pow_one] at this; exact congrArg Sum.inr this
    · have := p_shift R hn (X := X) (g := sh (rp X)) (j := 1) (fun q => by rw [(rp_cur X).1.sh_spec, one_mul]) z hz
      rw [this]; ring
  fin := by
    rintro _ ⟨X, rfl⟩
    have hF : (Fx (rp X) : Set G).Finite := by have := Fx_fin (rp X); exact Set.toFinite _
    have tr : ∀ g ∈ (rot R hn).Kx (.inr X), ∀ j : ℤ, (∀ q, g • rp X q = rp X (q + j * per (rp X))) → g ∈ Fx (rp X) := fun g hg j hj q => by
      have h1 := p_shift R hn hj (.inl 1) (by simp)
      rw [hg.2 (.inl 1) (by simp)] at h1
      have : j = 0 := by omega
      rw [hj, this, zero_mul, add_zero]
    by_cases hr : ∃ g₀ ∈ (rot R hn).Kx (.inr X), ∃ c : ℤ, ∀ q, g₀ • rp X q = rvl (rp X) (q + c)
    · obtain ⟨g₀, g1, c, hc⟩ := hr
      refine Set.Finite.to_subtype ((hF.union (hF.image (fun x => x * g₀))).subset (fun g hg => ?_))
      rcases keep_line (Sum.inr.inj hg.1) with ⟨j, hj⟩ | ⟨d, hd⟩
      · exact Or.inl (tr g hg j hj)
      · refine Or.inr ⟨g * g₀⁻¹, ?_, by group⟩
        have h1 := Subgroup.mul_mem _ hg (Subgroup.inv_mem _ g1)
        rcases keep_line (Sum.inr.inj h1.1) with ⟨j, hj⟩ | ⟨e, he⟩
        · exact tr _ h1 j hj
        · exfalso
          have hX := (rp_cur X).1
          -- the product of two reversals is a shift
          have e1 : ∀ q, (g * g₀⁻¹) • rp X q = rp X (q + (c - d)) := fun q => by
            have h2 := hc (-1 - q - c)
            have h3 := hd (-1 - q - c)
            simp only [rvl_apply] at h2 h3
            have e2 : g₀⁻¹ • rp X q = S.inv (rp X (-1 - q - c)) := by
              rw [inv_smul_eq_iff, S.smul_inv, h2, S.inv_inv]; congr 1; ring
            rw [mul_smul, e2, S.smul_inv, h3, S.inv_inv]; congr 1; ring
          exact R.noflip hX (c - d - e) 0 (fun q _ _ => by
            have h4 := he (q - e)
            rw [e1, sub_add_cancel] at h4
            rw [← h4]; congr 1; ring)
    · push_neg at hr
      refine Set.Finite.to_subtype (hF.subset (fun g hg => ?_))
      rcases keep_line (Sum.inr.inj hg.1) with ⟨j, hj⟩ | ⟨c, hc⟩
      · exact tr g hg j hj
      · obtain ⟨q, hq⟩ := hr g hg c; exact absurd (hc q) hq
  ne := by rintro _ ⟨X, rfl⟩; exact ⟨.inl 1, by simp⟩

end EB
