import InfiniteBurnside.Even.Induction
/-! What already holds at every finite stage, including the first quotient
with no induction assumptions. -/
namespace EB
open EvenBurnside.Limit EOdd
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable (R : Rules S n) (hn : 239 < n)

theorem current_mem {f : ℤ → S.E} (hf : Cur S f) :
    sh f ^ n ∈ KD R hn := by
  let X := mkL f hf
  have key : sh (rp X) ^ n ∈ KD R hn := by
    change sh (rp X) ^ n ∈ Subgroup.closure {r | ∃ Y, (rot R hn).L Y ∧ r = (rot R hn).ρ Y}
    apply Subgroup.subset_closure
    exact ⟨.inr X,⟨X,rfl⟩,rfl⟩
  have eq := sh_conj R 1 (rp_cur X).1 hf.1 (by rw [one_smul]; exact rp_mkL hf)
  simp only [one_mul,inv_one,mul_one] at eq
  rcases eq with e|e
  · rwa [← e]
  · rw [e] at key; exact (KD R hn).inv_mem_iff.mp key

/-- The full power is killed even if the translator is not the
chosen primitive shift and has a nontrivial pointwise twist. -/
theorem current_killed {f : ℤ → S.E} (hf : Cur S f) {g : G} {s : ℤ}
    (h : ∀ q, g • f q = f (q+s)) : (g : QQ R hn) ^ n = 1 := by
  obtain ⟨j,rfl⟩ := shift_dvd hf.1 h
  change (QuotientGroup.mk' (KD R hn) g)^n = 1
  rw [← map_pow, R.pow hf.1 g j (by rw [mul_comm]; exact h)]
  rw [Int.mul_comm, zpow_mul,zpow_natCast,map_zpow]
  have h1 : QuotientGroup.mk' (KD R hn) (sh f ^ n) = 1 :=
    (Orb.qeq (KD R hn) (g := 1) (g' := sh f ^ n)).mpr ⟨_,current_mem R hn hf,mul_one _⟩ |>.symm
  rw [h1,one_zpow]

theorem later_lift (ax : Axes S n) {g : G} (h : (g : QQ R hn)^n ≠ 1) :
    ∃ Y : ℤ → S.E, Ltr Y ∧ ∃ s : ℤ, 0 < s ∧ ∀ i, g • Y i = Y (i+s) := by
  have ne : g ^ n ≠ 1 := by
    intro e
    apply h
    change (QuotientGroup.mk' (KD R hn) g)^n = 1
    rw [← map_pow,e,map_one]
  obtain ⟨f,hf,s,p,t⟩ := ax _ ne
  exact ⟨f,⟨hf,fun cur => h (current_killed R hn cur t)⟩,s,p,t⟩

end EB
