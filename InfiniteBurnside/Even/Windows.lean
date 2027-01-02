import InfiniteBurnside.Even.Wide
/-! Compare a long interval and its two consecutive translates inside
one finite path. Exchanging tails at the middle interval keeps the
two outer intervals, with no requirement that they be disjoint. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)
variable {g a b : G} {f : ℤ → S.E} {s c : ℤ}

theorem windows {Y : ℤ → S.E} (hY : Lin S Y) (pos : 0 < s)
    (shift : ∀ i, g • Y i = Y (i+s)) (has : Has Y 129) :
    ∃ (a b : G) (f : ℤ → S.E) (c : ℤ), Cur S f ∧
      On (T (S := S) (.pt a) (.pt b)) f c (c+129*per f) ∧
      On (T (S := S) (.pt a) (.pt b)) (mv g (-s) f) (c+s) (c+s+129*per f) ∧
      On (T (S := S) (.pt a) (.pt b)) (mv g⁻¹ s f) (c-s) (c-s+129*per f) := by
  obtain ⟨Z,e,hZ,m⟩ := has
  obtain ⟨a,b,h⟩ := hY.occ (e-s) (2*s.toNat+129*per Z)
  obtain ⟨i,hit⟩ := infix_at h
  let k : ℤ := e-s-i
  let c := e-k
  have w : On (T (S := S) (.pt a) (.pt b)) (shf Y k) (c-s) (c+s+129*per Z) := by
    intro q lo hi
    unfold c k at *
    rw [T_pt,gz_nn _ (by omega),show q.toNat = i+(q-i).toNat by omega,
        hit _ (by omega),shf_apply]
    congr 2
    omega
  refine ⟨a,b,shf Z k,c,hZ.shf k,?_⟩
  rw [per_shf]
  refine ⟨?_,?_,?_⟩
  · intro q lo hi
    rw [w q (by omega) (by omega),shf_apply,shf_apply,m _ (by unfold c at lo; omega) (by unfold c at hi; omega)]
  · intro q lo hi
    rw [w q (by omega) hi,mv_apply,shf_apply,shf_apply,
        ← m _ (by unfold c at lo; omega) (by unfold c at hi; omega),shift]
    congr 2
    omega
  · intro q lo hi
    rw [w q lo (by omega),mv_apply,shf_apply,shf_apply,
        ← m _ (by unfold c at lo; omega) (by unfold c at hi; omega),shift_inv shift]
    congr 2
    omega

theorem linker (hf : Cur S f) (g : G) (t : ℤ) :
    SL (rp (g • mkL f hf)) (mv g t f) :=
  (rp_smul g _).symm.trans (((rp_mkL hf).trans (SL.shf f t)).smul g)
end EB
