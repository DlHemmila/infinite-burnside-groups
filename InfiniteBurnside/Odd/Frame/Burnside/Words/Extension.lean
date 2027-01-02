import InfiniteBurnside.Odd.Frame.Burnside.Words.LocalPeriod

set_option autoImplicit false

/-!
# Small tools for the circular extension lemma
-/

namespace Words

/-- A property that holds at `hi` has a least witness in `[lo, hi]`. -/
theorem exists_least (P : Int → Prop) {lo hi : Int} (hle : lo ≤ hi) (h : P hi) :
    ∃ m, lo ≤ m ∧ m ≤ hi ∧ P m ∧ ∀ k, lo ≤ k → k < m → ¬ P k := by
  have aux : ∀ n : Nat, ∀ t, lo ≤ t → t ≤ hi → t - lo ≤ n → P t →
      ∃ m, lo ≤ m ∧ m ≤ hi ∧ P m ∧ ∀ k, lo ≤ k → k < m → ¬ P k := by
    intro n
    induction n with
    | zero =>
      intro t h1 h2 h3 ht
      exact ⟨t, h1, h2, ht, fun k hk1 hk2 => by omega⟩
    | succ n ih =>
      intro t h1 h2 h3 ht
      by_cases hex : ∃ k, lo ≤ k ∧ k < t ∧ P k
      · obtain ⟨k, hk1, hk2, hk⟩ := hex
        exact ih k hk1 (by omega) (by omega) hk
      · exact ⟨t, h1, h2, ht, fun k hk1 hk2 hk => hex ⟨k, hk1, hk2, hk⟩⟩
  exact aux (hi - lo).toNat hi hle (Int.le_refl _) (by omega) h

/-- A cut that is not critical carries a short square. -/
theorem exists_sq_of_not_crit {w : Int → Nat} {n k : Int} (h : ¬ Crit w n k) :
    ∃ d, 0 < d ∧ d < n ∧ Sq w k d := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro d hd hdn hs
  exact hne ⟨d, hd, hdn, hs⟩

/-- Blocks that agree letter by letter have the same borders. -/
theorem Unbordered.congr {w z : Int → Nat} {a a' m : Int}
    (e : ∀ i, 0 ≤ i → i < m → w (a + i) = z (a' + i)) (h : Unbordered z a' m) :
    Unbordered w a m := by
  intro d hd hdm hb
  apply h d hd hdm
  intro i hi0 hi
  have e1 := e i hi0 (by omega)
  have e2 := e (m - d + i) (by omega) (by omega)
  have := hb i hi0 hi
  exact e1.symm.trans (this.trans ((zcongr (by omega)).trans (e2.trans (zcongr (by omega)))))

theorem sq_add_mul {w : Int → Nat} {n j d : Int} (h : Per w n) (k : Int)
    (hs : Sq w j d) : Sq w (j + k * n) d := by
  intro x hx1 hx2
  have := hs (x - k * n) (by omega) (by omega)
  have e1 : w (x - k * n) = w x := by
    have := h.add_mul (x - k * n) k
    rw [Int.sub_add_cancel] at this
    exact this.symm
  have e2 : w (x - k * n + d) = w (x + d) := by
    have := h.add_mul (x - k * n + d) k
    have e : x - k * n + d + k * n = x + d := by omega
    rw [e] at this
    exact this.symm
  rw [e1, e2] at this
  exact this

/-- Critical cuts repeat with every multiple of the period. -/
theorem Crit.add_mul {w : Int → Nat} {n j : Int} (c : Crit w n j) (h : Per w n) (k : Int) :
    Crit w n (j + k * n) := by
  intro d hd hdn hs
  apply c d hd hdn
  have := sq_add_mul h (-k) hs
  have e : j + k * n + -k * n = j := by
    rw [Int.neg_mul]; omega
  rw [e] at this
  exact this

end Words

/-!
# The periodic model in the gap

`W` has period `n`.  The block `[a, a + u)` has no border, `u < n`, and no
longer block without a border contains it.  Then no cut of the gap
`[a + u, a + n]` is critical, every such cut has a square of size at most
`n - u`, and around the critical cuts of a suitable `p`-periodic `Z` in the gap
the sequence `W` agrees with `Z`.
-/

namespace Words

theorem local_model {W : Int → Nat} {n a u : Int} (per : Per W n)
    (hun : u < n) (ub : Unbordered W a u)
    (mx : ∀ a' u', a' ≤ a → a + u ≤ a' + u' → u < u' → u' ≤ n → ¬ Unbordered W a' u') :
    ∃ (Z : Int → Nat) (p : Int), 0 < p ∧ p ≤ n - u ∧ Least Z p ∧
      ∀ j, a + u ≤ j → j ≤ a + n → Crit Z p j → AgreeOn W Z (j - p) (j + p) := by
  -- a critical cut in the gap would give a longer block without a border
  have nocrit : ∀ k, a + u ≤ k → k ≤ a + n → ¬ Crit W n k := by
    intro k hk1 hk2 ck
    have c' := ck.unshift per
    exact mx (k - n) n (by omega) (by omega) hun (Int.le_refl _)
      ((unbordered_iff_crit per (k - n)).mpr c')
  -- a square longer than the gap would give the block a border
  have nobig : ∀ k, a + u ≤ k → k ≤ a + n → ∀ d, n - u < d → d < n → ¬ Sq W k d := by
    intro k hk1 hk2 d hd1 hd2 hs
    apply ub (d - (n - u)) (by omega) (by omega)
    intro i hi0 hi
    have := hs (a + u - (d - (n - u)) + i) (by omega) (by omega)
    have e : a + u - (d - (n - u)) + i + d = (a + i) + n := by omega
    rw [e, per] at this
    exact this.symm
  have small : ∀ k, a + u ≤ k → k ≤ a + n → ∃ d, 0 < d ∧ d ≤ n - u ∧ Sq W k d := by
    intro k hk1 hk2
    obtain ⟨d, hd0, hdn, hs⟩ := exists_sq_of_not_crit (nocrit k hk1 hk2)
    refine ⟨d, hd0, ?_, hs⟩
    apply Classical.byContradiction
    intro h
    exact nobig k hk1 hk2 d (by omega) hdn hs
  -- the largest local period in the gap
  obtain ⟨p, hp1, hpb, Qp, Qmin⟩ := exists_least
    (fun q => ∀ k, a + u ≤ k → k ≤ a + n → ∃ d, 0 < d ∧ d ≤ q ∧ Sq W k d)
    (lo := 1) (hi := n - u) (by omega) small
  have hc : ∃ c, a + u ≤ c ∧ c ≤ a + n ∧ Sq W c p ∧ ∀ d, 0 < d → d < p → ¬ Sq W c d := by
    by_cases hp : p = 1
    · obtain ⟨d, hd0, hd1, hs⟩ := Qp (a + u) (Int.le_refl _) (by omega)
      have hd : d = p := by omega
      rw [hd] at hs
      exact ⟨a + u, Int.le_refl _, by omega, hs, fun d hd0 hdp _ => by omega⟩
    · apply Classical.byContradiction
      intro hne
      apply Qmin (p - 1) (by omega) (by omega)
      intro k hk1 hk2
      obtain ⟨d, hd0, hdp, hs⟩ := Qp k hk1 hk2
      by_cases hd : d = p
      · rw [hd] at hs
        apply Classical.byContradiction
        intro hno
        apply hne
        refine ⟨k, hk1, hk2, hs, ?_⟩
        intro d' hd0' hdp' hs'
        exact hno ⟨d', hd0', by omega, hs'⟩
      · exact ⟨d, hd0, by omega, hs⟩
  obtain ⟨c, hc1, hc2, sqc, leastc⟩ := hc
  have hp0 : 0 < p := by omega
  refine ⟨rep W c p, p, hp0, hpb, (rep_crit sqc leastc).least (rep_per W c p) hp0, ?_⟩
  exact row hp0 hc1 hc2 sqc leastc (fun s hs1 hs2 => Qp s hs1 hs2)

end Words

/-!
# The circular extension lemma

In a two-sided sequence of least period `n`, every block without a border, of
length at most `n`, lies inside a lap of `n` letters without a border.
-/

namespace Words

/-- The statement for all smaller circumferences. -/
def ExtBelow (n : Int) : Prop :=
  ∀ (Z : Int → Nat) (p : Int), p < n → Least Z p →
    ∀ a m, 0 < m → m ≤ p → Unbordered Z a m → ∃ c, c ≤ a ∧ a + m ≤ c + p ∧ Crit Z p c

/-- A block without a border that is shorter than `n` cannot be maximal. -/
theorem maximal_case {W : Int → Nat} {n a u : Int} (hW : Least W n) (ih : ExtBelow n)
    (hu0 : 0 < u) (hun : u < n) (ub : Unbordered W a u)
    (mx : ∀ a' u', a' ≤ a → a + u ≤ a' + u' → u < u' → u' ≤ n → ¬ Unbordered W a' u') :
    False := by
  have per := hW.1
  have hn := hW.2.1
  obtain ⟨Z, p, hp0, hpb, leastZ, rowZ⟩ := local_model per hun ub mx
  have perZ := leastZ.1
  -- the phase of the far end of the gap
  have hr0 : 0 ≤ (n - u) % p := Int.emod_nonneg _ (by omega)
  have hr1 : (n - u) % p < p := Int.emod_lt_of_pos _ hp0
  have hdiv := Int.emod_add_mul_ediv (n - u) p
  have hcomm : p * ((n - u) / p) = (n - u) / p * p := Int.mul_comm _ _
  -- the shortest common prefix and suffix of the block `[e + r, e + p)`
  obtain ⟨m, hm1, hm2, cps, minm⟩ := exists_least
    (fun m => ∀ i, 0 ≤ i → i < m →
      Z (a + u + (n - u) % p + i) = Z (a + u + p - m + i))
    (lo := 1) (hi := p - (n - u) % p) (by omega)
    (fun i _ _ => zcongr (by omega))
  have hM : Unbordered Z (a + u + (n - u) % p) m := by
    intro d hd hdm hb
    apply minm d (by omega) hdm
    intro i hi0 hi
    exact (hb i hi0 hi).trans ((zcongr (by omega)).trans
      ((cps (m - d + i) (by omega) (by omega)).trans (zcongr (by omega))))
  have ph1 : ∀ i, Z (a + n + i) = Z (a + u + (n - u) % p + i) := by
    intro i
    have := perZ.add_mul (a + u + (n - u) % p + i) ((n - u) / p)
    exact (zcongr (by omega)).trans this
  have ph2 : ∀ i, Z (a + u - m + i) = Z (a + u + p - m + i) := by
    intro i
    exact ((zcongr (by omega)).trans (perZ (a + u - m + i))).symm
  have ub1 : Unbordered Z (a + u + p - m) m :=
    Unbordered.congr (fun i hi0 hi => (cps i hi0 hi).symm) hM
  have ub2 : Unbordered Z (a + n) m :=
    Unbordered.congr (fun i _ _ => ph1 i) hM
  obtain ⟨l, hl1, hl2, cl⟩ := ih Z p (by omega) leastZ (a + u + p - m) m (by omega) (by omega) ub1
  obtain ⟨j, hj1, hj2, cj⟩ := ih Z p (by omega) leastZ (a + n) m (by omega) (by omega) ub2
  have agl := rowZ l (by omega) (by omega) cl
  have agj := rowZ j (by omega) (by omega) cj
  by_cases hmu : m < u
  · -- the common block is a border of the given block
    apply ub m (by omega) hmu
    intro i hi0 hi
    have s1 : W (a + i) = W (a + n + i) := ((zcongr (by omega)).trans (per (a + i))).symm
    have s2 := agj (a + n + i) (by omega) (by omega)
    have s3 := agl (a + u - m + i) (by omega) (by omega)
    exact s1.trans (s2.trans ((ph1 i).trans ((cps i hi0 hi).trans
      ((ph2 i).symm.trans (s3.symm.trans (zcongr (by omega)))))))
  · -- a lap of `Z` without a border contains the given block
    have ubZ : Unbordered Z (l - p) p := (unbordered_iff_crit perZ (l - p)).mpr (cl.unshift perZ)
    have ubW : Unbordered W (l - p) p :=
      Unbordered.congr (fun i hi0 hi => agl (l - p + i) (by omega) (by omega)) ubZ
    have hpu : p ≤ u := by
      apply Classical.byContradiction
      intro h
      exact mx (l - p) p (by omega) (by omega) (by omega) (by omega) ubW
    have hmp : m = p := by omega
    have hr : (n - u) % p = 0 := by omega
    have hup : u = p := by omega
    -- every multiple of `p` in the gap is critical for `Z`
    have c0 : Crit Z p (a + u) := by
      have h := hM
      rw [hr, hmp] at h
      have e : a + u + 0 = a + u := by omega
      rw [e] at h
      exact (unbordered_iff_crit perZ (a + u)).mp h
    have hb : n - u = (n - u) / p * p := by omega
    have perOn : PerOn W p (a + u - p) (a + n + p) := by
      intro x hx1 hx2
      have y0 : 0 ≤ (x - (a + u) + p) % p := Int.emod_nonneg _ (by omega)
      have y1 : (x - (a + u) + p) % p < p := Int.emod_lt_of_pos _ hp0
      have yd := Int.emod_add_mul_ediv (x - (a + u) + p) p
      have yc : p * ((x - (a + u) + p) / p) = (x - (a + u) + p) / p * p := Int.mul_comm _ _
      have k0 : 0 ≤ (x - (a + u) + p) / p := Int.ediv_nonneg (by omega) (by omega)
      have kq : (x - (a + u) + p) / p ≤ (n - u) / p := by
        apply Classical.byContradiction
        intro h
        have h' : (n - u) / p + 1 ≤ (x - (a + u) + p) / p := by omega
        have := Int.mul_le_mul_of_nonneg_right h' (Int.le_of_lt hp0)
        rw [Int.add_mul, Int.one_mul] at this
        omega
      have kp0 : 0 ≤ (x - (a + u) + p) / p * p := Int.mul_nonneg k0 (Int.le_of_lt hp0)
      have kpb := Int.mul_le_mul_of_nonneg_right kq (Int.le_of_lt hp0)
      have ck := c0.add_mul perZ ((x - (a + u) + p) / p)
      have agk := rowZ _ (by omega) (by omega) ck
      have t1 := agk x (by omega) (by omega)
      have t2 := agk (x + p) (by omega) (by omega)
      exact t1.trans ((perZ x).symm.trans t2.symm)
    have perWp : Per W p := per.of_perOn hn perOn (by omega)
    exact hW.2.2 p hp0 (by omega) perWp

theorem extension_aux : ∀ N : Nat, ∀ (W : Int → Nat) (n : Int), n ≤ N → Least W n →
    ∀ k : Nat, ∀ a u, 0 < u → u ≤ n → n - u ≤ k → Unbordered W a u →
      ∃ c, c ≤ a ∧ a + u ≤ c + n ∧ Crit W n c := by
  intro N
  induction N with
  | zero =>
    intro W n hn hW
    have := hW.2.1
    omega
  | succ N ihN =>
    intro W n hn hW
    have per := hW.1
    have below : ExtBelow n := by
      intro Z p hp hZ a m hm0 hmp um
      exact ihN Z p (by omega) hZ (p - m).toNat a m hm0 hmp (by omega) um
    intro k
    induction k with
    | zero =>
      intro a u hu0 hun hk ub
      have hu : u = n := by omega
      rw [hu] at ub
      exact ⟨a, Int.le_refl _, by omega, (unbordered_iff_crit per a).mp ub⟩
    | succ k ihk =>
      intro a u hu0 hun hk ub
      by_cases hu : u = n
      · rw [hu] at ub
        exact ⟨a, Int.le_refl _, by omega, (unbordered_iff_crit per a).mp ub⟩
      · by_cases hex : ∃ a' u', a' ≤ a ∧ a + u ≤ a' + u' ∧ u < u' ∧ u' ≤ n ∧ Unbordered W a' u'
        · obtain ⟨a', u', h1, h2, h3, h4, ub'⟩ := hex
          obtain ⟨c, hc1, hc2, cc⟩ := ihk a' u' (by omega) h4 (by omega) ub'
          exact ⟨c, by omega, by omega, cc⟩
        · exact (maximal_case hW below hu0 (by omega) ub
            (fun a' u' h1 h2 h3 h4 ub' => hex ⟨a', u', h1, h2, h3, h4, ub'⟩)).elim

/-- **Circular extension lemma.**  In a sequence of least period `n`, a block
`[a, a + u)` without a border, with `0 < u ≤ n`, lies inside a lap `[c, c + n)`
without a border. -/
theorem extension {W : Int → Nat} {n : Int} (hW : Least W n) {a u : Int}
    (hu0 : 0 < u) (hun : u ≤ n) (ub : Unbordered W a u) :
    ∃ c, c ≤ a ∧ a + u ≤ c + n ∧ Unbordered W c n := by
  obtain ⟨c, h1, h2, cc⟩ :=
    extension_aux n.toNat W n (by omega) hW (n - u).toNat a u hu0 hun (by omega) ub
  exact ⟨c, h1, h2, (unbordered_iff_crit hW.1 c).mpr cc⟩

end Words
