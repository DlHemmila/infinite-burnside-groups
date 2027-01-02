import InfiniteBurnside.Even.First
/-! The torsion law at the new stage follows before any classification
of its finite subgroups. Only exchange is needed to rule out a finite
order translation. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem torsion_after (ax : Axes S n) {q : QQ R hn} (fin : IsOfFinOrder q) :
    q ^ n = 1 := by
  by_contra ne
  obtain ⟨f,hf,s,pos,move⟩ := axesAfter R hn ax q ne
  obtain ⟨m,mp,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  let d := ((m:ℤ)*s).toNat
  have dp : 0 < (m:ℤ)*s := by positivity
  let k := 15 * per f
  have repeatSeg : seg f (0+d) k = seg f 0 k := by
    unfold seg
    have e : (d:ℤ) = m*s := Int.toNat_of_nonneg dp.le
    apply List.map_congr_left
    intro i _
    change f (0+d+(i:ℤ)) = f (0+i)
    rw [e,show (0:ℤ)+m*s+i = (0+i) + m*s by ring,← shift_pow move,eq,one_smul]
  obtain ⟨a,b,U,V,h⟩ := hf.occ 0 (k+d)
  have a1 := h
  rw [seg_add,← List.append_assoc,List.append_assoc _ (seg f (0+_) d)] at a1
  have a2 := h
  rw [Nat.add_comm k d,seg_add,← List.append_assoc,repeatSeg] at a2
  have same := exch_new R hn (hf.block 0 (show 7 * per f ≤ k by omega)) a1.symm a2.symm
  have l := congrArg List.length (h.trans same)
  simp only [List.length_append,length_seg] at l
  unfold d at l
  omega

/-- Group-theoretic input with no prescribed exponent for the
realizing element. -/
structure LocalControl (G : Type) [Group G] : Prop where
  six : ∀ K : Subgroup G, Finite K → ∀ t w : G,
    (∀ i : ℕ, i < 6 → (t ^ i)⁻¹ * w * t ^ i ∈ K) →
    ∀ j : ℤ, (t ^ j)⁻¹ * w * t ^ j ∈ K
  realize : ∀ K : Subgroup G, Finite K → ∀ t : G, (∀ k, k ∈ K ↔ t*k*t⁻¹ ∈ K) →
    ∃ c : G, IsOfFinOrder c ∧ ∀ k ∈ K, t*k*t⁻¹ = c*k*c⁻¹

theorem LocalControl.to_input (h : LocalControl G) (law : ∀ u : G, IsOfFinOrder u → u^n = 1) :
    FiniteInput G n where
  orbit := h.six
  model := by
    intro K fin t norm
    obtain ⟨c,hc,rep⟩ := h.realize K fin t norm
    have e := law c hc
    refine ⟨c,e,?_⟩
    intro k mem
    have step (r : ℕ) : (k*c)^r * (c^r)⁻¹ ∈ K := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [powerFactor]
        apply K.mul_mem mem
        rw [← rep _ ih]
        exact (norm _).mp ih
    have f := step n
    rw [e,inv_one,mul_one] at f
    have finpow : IsOfFinOrder ((k*c)^n) := by
      obtain ⟨m,p,em⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨_,f⟩ : K))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,p,congrArg Subtype.val em⟩
    refine ⟨?_,rep _ mem⟩
    by_cases zero : n = 0
    · rw [zero,pow_zero]
    apply law
    obtain ⟨m,p,em⟩ := isOfFinOrder_iff_pow_eq_one.mp finpow
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n*m,Nat.mul_pos (by omega) p,by rwa [pow_mul]⟩

end EB
