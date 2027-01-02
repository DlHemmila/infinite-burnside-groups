import InfiniteBurnside.Even.Line
import InfiniteBurnside.Even.Realize
/-! Concrete path readings give the whole lap hypothesis. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

theorem acts_trivially {X : Ln S} {u : G} (h : u ∈ (rot R hn).Kx (.inr X)) :
    ∀ i, u • rp X i = rp X i := by
  let z := (Sum.inl (1 : G) : OO S)
  have hz : z ≠ .inr X := by simp [z]
  have hu : u • X = X := Sum.inr.inj h.1
  have sl := rp_smul u X
  rw [hu] at sl
  have hf := (rp_cur X).1
  obtain ⟨c,e|e⟩ := sl
  · have move (i : ℤ) : u • rp X i = rp X (i + -c) := by
      have a := congrFun e (i + -c)
      simp only [shf_apply,Pi.smul_apply,neg_add_cancel_right] at a
      exact a.symm
    obtain ⟨j,d⟩ := shift_dvd hf move
    have pw := R.pow hf u j (by rw [mul_comm,← d];exact move)
    have mem := ((rot R hn).Kx (.inr X)).pow_mem h n
    rw [pw] at mem
    have read := mem.2 z hz
    rw [shift_reading R hn X _ _ hz] at read
    have z0 : j * (n:ℤ) = 0 := by omega
    have j0 : j = 0 := (mul_eq_zero.mp z0).resolve_right (by omega)
    rw [j0,mul_zero] at d
    intro i; rw [move,d,add_zero]
  · let A := rot R hn
    let V : OO S := .inr X
    have hv : A.L V := ⟨X,rfl⟩
    have e0 : ∀ q, (u * sh (rp X) * u⁻¹) • (u • rp X) q = (u • rp X) (q + per (rp X)) :=
      fun q => by simp only [Pi.smul_apply, mul_smul, inv_smul_smul, hf.sh_spec]
    have flip : u * A.ρ V * u⁻¹ = (A.ρ V)⁻¹ := by
      have e1 : ∀ q, rp X q = S.inv ((u • rp X) (-1 - (q + c))) := fun q => congrFun e q
      have pw := R.pow hf (u * sh (rp X) * u⁻¹) (-1) (fun q => by
        rw [e1,e1,S.smul_inv,e0]; congr 2; ring)
      rw [conj_pow,neg_one_mul,zpow_neg,zpow_natCast] at pw
      exact pw
    have rev : u * A.ρ V = (A.ρ V)⁻¹ * u := by rw [← flip];group
    have p1 := h.2 (A.ρ V • z) (Rot.nX (A.ρ_fix V hv) hz)
    have p2 := h.2 z hz
    have p3 := A.ρ_sh V z hv hz
    have p4 := A.p_pow hv (Rot.nX h.1 hz) (-1)
    change A.p V (u • A.ρ V • z) = A.p V (A.ρ V • z) at p1
    change A.p V (u • z) = A.p V z at p2
    rw [← mul_smul,rev,mul_smul] at p1
    rw [zpow_neg_one] at p4
    omega

theorem concrete_laps : (rot R hn).Lap where
  t := by
    rintro _ ⟨X,rfl⟩
    refine ⟨sh (rp X),congrArg Sum.inr (show sh (rp X) • X = X by simpa using shift_stays X 1),?_,rfl⟩
    intro z hz
    simpa only [zpow_one,mul_one] using shift_reading R hn X 1 z hz
  fin := by
    rintro _ ⟨X,rfl⟩
    have incl : (rot R hn).Kx (.inr X) ≤ fixOn S (rp X) (fun _ => True) :=
      fun _ h i _ => acts_trivially R hn h i
    letI := finite_fixOn S (rp X) (I := fun _ => True) (a := 0) trivial
    exact Finite.of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective incl)
  ne := by
    rintro _ ⟨X,rfl⟩
    exact ⟨.inl 1,by simp⟩

theorem concrete_half (B : Brn G n) (div : 4 ∣ n) : (rot R hn).Half :=
  Rot.half_of (concrete_laps R hn) B div
end EB
