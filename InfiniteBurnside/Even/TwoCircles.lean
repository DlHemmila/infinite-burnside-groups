import InfiniteBurnside.Even.Torsion
/-! A subgroup preserving two distinct circles admits a section.
Use the projection of the second circle as the basepoint on the first.
No half-turn assumption is needed. -/
namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {n : ℕ}
    (R : Rot G O n) {X Y : O}

def pinned (hX : R.L X) (ne : Y ≠ X) : Subgroup G where
  carrier := {g : G | g • X = X ∧ R.p X (g • Y) = R.p X Y}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    obtain ⟨fa,ea⟩ := ha
    obtain ⟨fb,eb⟩ := hb
    obtain ⟨ε,k,_,p⟩ := R.act_line hX fa
    have nb : b • Y ≠ X := fun e => ne (smul_left_cancel b (e.trans fb.symm))
    exact ⟨by rw [mul_smul,fb,fa],by rw [mul_smul,p _ nb,eb,← p _ ne,ea]⟩
  inv_mem' := by
    intro a ha
    obtain ⟨fa,ea⟩ := ha
    have f : a⁻¹ • X = X := inv_smul_eq_iff.mpr fa.symm
    obtain ⟨ε,k,_,p⟩ := R.act_line hX f
    have na : a • Y ≠ X := fun e => ne (smul_left_cancel a (e.trans fa.symm))
    exact ⟨f,by rw [p _ ne,← ea,← p _ na,inv_smul_smul,ea]⟩

theorem pinned_free (hX : R.L X) (ne : Y ≠ X) {δ : G} (d : δ ∈ R.D)
    (h : δ ∈ R.pinned hX ne) : δ = 1 := by
  obtain ⟨fx,p⟩ := h
  rcases R.stab (b := X) d (by rw [fx]; exact R.tight_self _) with e|⟨_,m⟩
  · exact e
  obtain ⟨k,e,mv⟩ := R.p_H hX m
  have hp : 0 < (n:ℤ) := by have := R.hN; omega
  have zz : (n:ℤ)*k = 0 := by have := mv Y ne; omega
  rw [e,(mul_eq_zero.mp zz).resolve_left hp.ne',zpow_zero]

theorem pin (hX : R.L X) (ne : Y ≠ X) (tight : R.Tight X Y)
    {u : G} (fix : u • X = X) {v : G} (fix' : v • Y = Y)
    {δ : G} (d : δ ∈ R.D) (e : δ*u = v) :
    ∃ r ∈ R.D, r*u ∈ R.pinned hX ne := by
  have p : u • Y = δ⁻¹ • Y := by rw [eq_inv_smul_iff,← mul_smul,e,fix']
  have h := tight.smul R u
  rw [fix] at h
  have nY : u • Y ≠ X := fun a => ne (smul_left_cancel u (a.trans fix.symm))
  have a := R.cr_eq (z := Y) hX (R.D.inv_mem d) (by rw [← p];exact h) (by rw [← p];exact nY)
  rw [← p] at a
  obtain ⟨j,eq⟩ := dvd_sub a (R.cr_tight hX tight ne)
  have m : R.ρ X ^ j ∈ R.H X := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  refine ⟨_,R.H_le_D hX m,?_,?_⟩
  · rw [mul_smul,fix,R.H_fix hX m]
  · rw [mul_smul,R.p_pow hX nY]; omega
end EB.Rot

namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

/-- Two circles suffice even when they have a common finite stabilizer. -/
theorem two_circle_lift {K : Subgroup (QQ R hn)} (fin : Finite K) {X Y : Ln S}
    (ne : Y ≠ X) (ht : (rot R hn).Tight (.inr X) (.inr Y))
    (hX : ∀ z ∈ K, AtCircle R hn X z) (hY : ∀ z ∈ K, AtCircle R hn Y z) :
    ∃ F, LiftOf R hn K F := by
  have a : (rot R hn).L (.inr X) := ⟨X,rfl⟩
  have b : (.inr Y : OO S) ≠ .inr X := fun h => ne (Sum.inr.inj h)
  let π := QuotientGroup.mk' (KD R hn)
  let F := K.comap π ⊓ (rot R hn).pinned a b
  have one : ∀ x ∈ F, π x = 1 → x = 1 :=
    fun _ m e => (rot R hn).pinned_free a b ((kernel_one R hn).mp e) m.2
  let incl : F → K := fun x => ⟨π x.val,x.property.1⟩
  have inj : Function.Injective incl := by
    intro x y e
    have u : π x.val = π y.val := congrArg Subtype.val e
    apply Subtype.ext
    apply mul_inv_eq_one.mp
    apply one _ (F.mul_mem x.property (F.inv_mem y.property))
    rw [map_mul,map_inv,u,mul_inv_cancel]
  refine ⟨F,Finite.of_injective incl inj,fun _ m => m.1,?_,one⟩
  intro z m
  obtain ⟨u,rfl,fu⟩ := hX z m
  obtain ⟨v,e,fv⟩ := hY _ m
  obtain ⟨δ,d,eq⟩ := (Orb.qeq (KD R hn)).mp e.symm
  obtain ⟨r,hr,pin⟩ := (rot R hn).pin a b ht (u := u) (v := v)
    (congrArg Sum.inr fu) (congrArg Sum.inr fv) d eq
  have ee : π (r*u) = π u := ((Orb.qeq (KD R hn)).mpr ⟨r,hr,rfl⟩).symm
  exact ⟨r*u,⟨show π (r*u) ∈ K by rw [ee];exact m,pin⟩,ee⟩

end EB
