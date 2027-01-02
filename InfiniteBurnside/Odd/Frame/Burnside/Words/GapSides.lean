import InfiniteBurnside.Odd.Frame.Burnside.Words.SquareGap

set_option autoImplicit false

/-!
# The gap after a power: the common block is one period

`Gap` collects the situation left after the easy cases: the power `[a, a + L)`,
`L = k * p`, in a sequence `W` of period `n`; the `q`-periodic model `Z` of the
gap; its first critical cut `l` and last critical cut `s` in the gap; and the
two inequalities saying that neither end stretch of the model covers the power.
-/

namespace Words

structure Gap (W Z : Int → Nat) (n a p L k q l s : Int) : Prop where
  perW : Per W n
  hn : 0 < n
  minW : ∀ m, 0 < m → m < n → ¬ Per W m
  hp : 0 < p
  hL : L = k * p
  hL0 : 0 < L
  hLn : L < n
  ub : Unbordered W a p
  ag : AgreeOn W (rep W a p) a (a + L)
  hq : 0 < q
  hqb : q ≤ n - L
  leastZ : Least Z q
  el : a + L ≤ l
  ls : l ≤ s
  sf : s ≤ a + n
  cl : Crit Z q l
  cs : Crit Z q s
  minl : ∀ t, a + L ≤ t → t < l → ¬ Crit Z q t
  maxs : ∀ t, s < t → t ≤ a + n → ¬ Crit Z q t
  agZ : AgreeOn W Z (l - q) (s + q)
  short1 : a < l - q
  short2 : s + q < a + n + L

variable {W Z : Int → Nat} {n a p L k q l s : Int}

/-- The shortest common prefix and suffix of the block between the two copies
is exactly one period of the power. -/
theorem Gap.common (g : Gap W Z n a p L k q l s) :
    p ≤ q - (n - L) % q ∧
    (∀ i, 0 ≤ i → i < p → Z (a + L + (n - L) % q + i) = Z (a + L + q - p + i)) ∧
    Unbordered Z (a + L + (n - L) % q) p ∧
    (∀ i, 0 ≤ i → i < p → W (a + i) = Z (a + L + (n - L) % q + i)) ∧
    l ≤ a + L + q - p ∧ a + n + p - q ≤ s := by
  have perZ := g.leastZ.1
  have r0 : 0 ≤ (n - L) % q := Int.emod_nonneg _ (by have := g.hq; omega)
  have r1 : (n - L) % q < q := Int.emod_lt_of_pos _ g.hq
  have hdiv := Int.emod_add_mul_ediv (n - L) q
  have hcomm : q * ((n - L) / q) = (n - L) / q * q := Int.mul_comm _ _
  obtain ⟨m, hm1, hm2, cps, minm⟩ := exists_least
    (fun m => ∀ i, 0 ≤ i → i < m →
      Z (a + L + (n - L) % q + i) = Z (a + L + q - m + i))
    (lo := 1) (hi := q - (n - L) % q) (by omega)
    (fun i _ _ => zcongr (by omega))
  have hM : Unbordered Z (a + L + (n - L) % q) m := by
    intro d hd hdm hb
    apply minm d (by omega) hdm
    intro i hi0 hi
    exact (hb i hi0 hi).trans ((zcongr (by omega)).trans
      ((cps (m - d + i) (by omega) (by omega)).trans (zcongr (by omega))))
  have ph1 : ∀ i, Z (a + n + i) = Z (a + L + (n - L) % q + i) := by
    intro i
    have := perZ.add_mul (a + L + (n - L) % q + i) ((n - L) / q)
    exact (zcongr (by omega)).trans this
  have ph2 : ∀ i, Z (a + L - m + i) = Z (a + L + q - m + i) := by
    intro i
    exact ((zcongr (by omega)).trans (perZ (a + L - m + i))).symm
  have ub1 : Unbordered Z (a + L + q - m) m :=
    Unbordered.congr (fun i hi0 hi => (cps i hi0 hi).symm) hM
  have ub2 : Unbordered Z (a + n) m :=
    Unbordered.congr (fun i _ _ => ph1 i) hM
  obtain ⟨c1, hc1, hc1', uc1⟩ := extension g.leastZ (by omega) (by omega) ub1
  obtain ⟨c2, hc2, hc2', uc2⟩ := extension g.leastZ (by omega) (by omega) ub2
  have hl : l ≤ a + L + q - m := by
    apply Classical.byContradiction
    intro h
    exact g.minl c1 (by omega) (by omega) ((unbordered_iff_crit perZ c1).mp uc1)
  have hs : a + n + m - q ≤ s := by
    apply Classical.byContradiction
    intro h
    exact g.maxs c2 (by omega) hc2 ((unbordered_iff_crit perZ c2).mp uc2)
  have hel := g.el
  have hls := g.ls
  have hsf := g.sf
  have hs1 := g.short1
  have firstM : ∀ i, 0 ≤ i → i < m → W (a + i) = Z (a + L + (n - L) % q + i) := by
    intro i hi0 hi
    have s1 : W (a + i) = W (a + n + i) := ((zcongr (by omega)).trans (g.perW (a + i))).symm
    have s2 := g.agZ (a + n + i) (by omega) (by omega)
    exact s1.trans (s2.trans (ph1 i))
  have hbord : Border W a L m := by
    intro i hi0 hi
    have s3 := g.agZ (a + L - m + i) (by omega) (by omega)
    exact (firstM i hi0 hi).trans ((cps i hi0 hi).trans ((ph2 i).symm.trans s3.symm))
  have hmod := border_power g.hp g.hL g.ub g.ag (by omega) (by omega) hbord
  have ubWm : Unbordered W a m := Unbordered.congr firstM hM
  have hp0 := g.hp
  have hge : p ≤ m := by
    apply Classical.byContradiction
    intro h
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  have hle : m ≤ p := by
    apply Classical.byContradiction
    intro h
    apply ubWm (m - p) (by omega) (by omega)
    intro i hi0 hi
    have := perOn_of_agree g.hp g.ag (a + i) (by omega) (by omega)
    exact this.trans (zcongr (by omega))
  have hmp : m = p := by omega
  subst hmp
  exact ⟨hm2, cps, hM, firstM, hl, hs⟩

end Words

/-!
# The two end stretches of the model, and `p < q`

-/

namespace Words

variable {W Z : Int → Nat} {n a p L k q l s : Int}

/-- Just before the near end of the gap the model spells the power itself. -/
theorem Gap.zl (g : Gap W Z n a p L k q l s) :
    ∀ x, l - q ≤ x → x < a + L → Z x = rep W a p x := by
  intro x hx1 hx2
  have hel := g.el
  have hls := g.ls
  have hq := g.hq
  have hs1 := g.short1
  have e2 := g.agZ x hx1 (by omega)
  have e3 := g.ag x (by omega) hx2
  exact e2.symm.trans e3

/-- Just after the far end of the gap the model spells the next copy of the power. -/
theorem Gap.zr (g : Gap W Z n a p L k q l s) :
    ∀ x, a + n ≤ x → x < s + q → Z x = rep W a p (x - n) := by
  intro x hx1 hx2
  have hel := g.el
  have hls := g.ls
  have hsf := g.sf
  have hq := g.hq
  have hs2 := g.short2
  have e2 := g.agZ x (by omega) hx2
  have e3 := g.perW (x - n)
  have e4 := g.ag (x - n) (by omega) (by omega)
  rw [Int.sub_add_cancel] at e3
  exact e2.symm.trans (e3.trans e4)

/-- After the far end of the gap, the model spells the power from its start. -/
theorem Gap.left (g : Gap W Z n a p L k q l s) :
    ∀ i, 0 ≤ i → i < s + q - (a + n) →
      Z (a + L + (n - L) % q + i) = rep W a p (a + i) := by
  intro i hi0 hi
  have perZ := g.leastZ.1
  have hdiv := Int.emod_add_mul_ediv (n - L) q
  have hcomm : q * ((n - L) / q) = (n - L) / q * q := Int.mul_comm _ _
  have hls := g.ls
  have hsf := g.sf
  have hq := g.hq
  have hs2 := g.short2
  have e1 := perZ.add_mul (a + L + (n - L) % q + i) ((n - L) / q)
  have e2 := g.agZ (a + n + i) (by omega) (by omega)
  have e3 := g.perW (a + i)
  have e4 := g.ag (a + i) (by omega) (by omega)
  exact e1.symm.trans ((zcongr (by omega)).trans (e2.symm.trans
    ((zcongr (by omega)).trans (e3.trans e4))))

/-- Before the near end of the gap, the model spells the power up to its end. -/
theorem Gap.right (g : Gap W Z n a p L k q l s) :
    ∀ j, 0 < j → j ≤ a + L + q - l → Z (a + L + q - j) = rep W a p (a + L - j) := by
  intro j hj0 hj
  have perZ := g.leastZ.1
  have hel := g.el
  have hls := g.ls
  have hq := g.hq
  have hs1 := g.short1
  have e1 := perZ (a + L - j)
  have e2 := g.agZ (a + L - j) (by omega) (by omega)
  have e3 := g.ag (a + L - j) (by omega) (by omega)
  exact (zcongr (by omega)).trans (e1.trans (e2.symm.trans e3))

/-- The model's period is longer than the period of the power. -/
theorem Gap.p_lt_q (g : Gap W Z n a p L k q l s) : p < q := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨hH, _, hM, _, hl, hs⟩ := g.common
  have perZ := g.leastZ.1
  have r0 : 0 ≤ (n - L) % q := Int.emod_nonneg _ (by have := g.hq; omega)
  have hdiv := Int.emod_add_mul_ediv (n - L) q
  have hcomm : q * ((n - L) / q) = (n - L) / q * q := Int.mul_comm _ _
  have hqp : q = p := by omega
  have hr : (n - L) % q = 0 := by omega
  have hel := g.el
  have hls := g.ls
  have hsf := g.sf
  have hp := g.hp
  have hLn := g.hLn
  have hqb := g.hqb
  have hL0 := g.hL0
  -- both ends of the gap are critical for the model
  have ce : Crit Z q (a + L) := by
    have h := hM
    rw [hr, ← hqp] at h
    have e : a + L + 0 = a + L := by omega
    rw [e] at h
    exact (unbordered_iff_crit perZ (a + L)).mp h
  have hl' : l = a + L := by
    apply Classical.byContradiction
    intro h
    exact g.minl (a + L) (Int.le_refl _) (by omega) ce
  have cf : Crit Z q (a + n) := by
    have := ce.add_mul perZ ((n - L) / q)
    have e : a + L + (n - L) / q * q = a + n := by omega
    rw [e] at this
    exact this
  have hs' : s = a + n := by
    apply Classical.byContradiction
    intro h
    exact g.maxs (a + n) (by omega) (Int.le_refl _) cf
  -- so `W` has period `p` on more than a lap
  have perOn : PerOn W p a (a + n + p) := by
    intro x hx1 hx2
    by_cases hx : x + p < a + L
    · exact perOn_of_agree g.hp g.ag x hx1 hx
    · have t1 := g.agZ x (by omega) (by omega)
      have t2 := g.agZ (x + p) (by omega) (by omega)
      have t3 := perZ x
      rw [hqp] at t3
      exact t1.trans (t3.symm.trans t2.symm)
  exact g.minW p hp (by omega) (g.perW.of_perOn g.hn perOn (by omega))

end Words

/-!
# The two ends of the gap

Write `r = (n - L) % q` for the phase of the far end of the gap.  The model has
a critical cut less than one period of the power before the gap, and one less
than one period of the power after it.  Moved by whole periods of the model,
they bound the first and the last critical cut of the model in the gap.
-/

namespace Words

variable {W Z : Int → Nat} {n a p L k q l s : Int}

theorem Gap.ends (g : Gap W Z n a p L k q l s) :
    l < a + L + (n - L) % q + p ∧ a + n - p - (n - L) % q < s := by
  have perZ := g.leastZ.1
  have hpq := g.p_lt_q
  have hp := g.hp
  have hq := g.hq
  have hel := g.el
  have hls := g.ls
  have hsf := g.sf
  have r0 : 0 ≤ (n - L) % q := Int.emod_nonneg _ (by omega)
  have r1 : (n - L) % q < q := Int.emod_lt_of_pos _ g.hq
  have hdiv := Int.emod_add_mul_ediv (n - L) q
  have hcomm : q * ((n - L) / q) = (n - L) / q * q := Int.mul_comm _ _
  -- a critical cut before the gap, less than one period of the power away
  obtain ⟨u, hu1, hu2, cu, uqu⟩ := exists_prev_crit Z (by omega) perZ g.cl
  have hu3 : u < a + L := by
    apply Classical.byContradiction
    intro h
    exact g.minl u (by omega) hu2 cu
  have hu4 : a + L - p < u := by
    apply Classical.byContradiction
    intro h
    refine uqu u (Int.le_refl _) hu2 (l - q + p) (by omega) (by omega) ?_
    intro e he0 he
    have z1 := g.zl (l - q + p + e) (by omega) (by omega)
    have z2 := g.zl (l - q + e) (by omega) (by omega)
    have z3 := rep_per W a p (l - q + e)
    exact z1.trans ((zcongr (by omega)).trans (z3.trans z2.symm))
  -- a critical cut after the gap, less than one period of the power away
  obtain ⟨j, hj1, hj2, cj, uqj⟩ := exists_next_crit Z (by omega) perZ g.cs
  have hj3 : a + n < j := by
    apply Classical.byContradiction
    intro h
    exact g.maxs j hj1 (by omega) cj
  have hj4 : j < a + n + p := by
    apply Classical.byContradiction
    intro h
    refine uqj j hj1 (Int.le_refl _) (j - p) (by omega) (by omega) ?_
    intro e he0 he
    have z1 := g.zr (j - p + e) (by omega) (by omega)
    have z2 := g.zr (j + e) (by omega) (by omega)
    have z3 := rep_per W a p (j - p + e - n)
    exact z1.trans (z3.symm.trans ((zcongr (by omega)).trans z2.symm))
  -- move both by a whole number of periods of the model
  have cj' := cj.add_mul perZ (-((n - L) / q))
  have cu' := cu.add_mul perZ ((n - L) / q)
  have nm : -((n - L) / q) * q = -((n - L) / q * q) := Int.neg_mul _ _
  constructor
  · apply Classical.byContradiction
    intro h
    exact g.minl (j + -((n - L) / q) * q) (by omega) (by omega) cj'
  · apply Classical.byContradiction
    intro h
    exact g.maxs (u + (n - L) / q * q) (by omega) (by omega) cu'

end Words
