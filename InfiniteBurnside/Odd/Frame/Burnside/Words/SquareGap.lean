import InfiniteBurnside.Odd.Frame.Burnside.Words.Extension

set_option autoImplicit false

/-!
# Tools for powers of a word without a border

A power `U^k` at `[a, a + L)`, `L = k * p`, is described by saying that the
block agrees with `rep w a p`, the repetition of its first `p` letters.
-/

namespace Words

/-- `y % p = c` when `y = c + t * p` with `0 ≤ c < p`. -/
theorem emod_of_eq {y c t p : Int} (h : y = c + t * p) (h0 : 0 ≤ c) (h1 : c < p) :
    y % p = c := by
  rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

/-- The value of the repetition at `a + c + t * p`. -/
theorem rep_at {α : Type} (w : Int → α) (a p : Int) {y c t : Int} (h : y = a + c + t * p)
    (h0 : 0 ≤ c) (h1 : c < p) : rep w a p y = w (a + c) := by
  show w (a + (y - a) % p) = w (a + c)
  have : (y - a) % p = c := emod_of_eq (t := t) (by omega) h0 h1
  rw [this]

/-- A block with period `p` agrees with the repetition of its first period. -/
theorem agree_rep_of_perOn {w : Int → Nat} {a p L : Int} (hp : 0 < p)
    (h : PerOn w p a (a + L)) : AgreeOn w (rep w a p) a (a + L) := by
  have aux : ∀ n : Nat, ∀ x, a ≤ x → x < a + L → x - a ≤ n → w x = rep w a p x := by
    intro n
    induction n with
    | zero =>
      intro x h1 h2 h3
      exact rep_agree w a p x h1 (by omega)
    | succ n ih =>
      intro x h1 h2 h3
      by_cases hx : x < a + p
      · exact rep_agree w a p x h1 hx
      · have e1 := h (x - p) (by omega) (by omega)
        have e2 := ih (x - p) (by omega) (by omega) (by omega)
        have e3 := rep_per w a p (x - p)
        rw [Int.sub_add_cancel] at e1 e3
        exact e1.symm.trans (e2.trans e3.symm)
  intro x h1 h2
  exact aux (x - a).toNat x h1 h2 (by omega)

/-- A border of a power of a word without a border is a whole number of periods long. -/
theorem border_power {w : Int → Nat} {a p L e k : Int} (hp : 0 < p) (hL : L = k * p)
    (ub : Unbordered w a p) (ag : AgreeOn w (rep w a p) a (a + L))
    (he0 : 0 < e) (heL : e < L) (hb : Border w a L e) : e % p = 0 := by
  apply Classical.byContradiction
  intro hne
  have d0 : 0 ≤ e % p := Int.emod_nonneg _ (by omega)
  have d1 : e % p < p := Int.emod_lt_of_pos _ hp
  have hd := Int.emod_add_mul_ediv e p
  have hc : p * (e / p) = e / p * p := Int.mul_comm _ _
  have q0 : 0 ≤ e / p := Int.ediv_nonneg (by omega) (by omega)
  have hq : 0 ≤ e / p * p := Int.mul_nonneg q0 (by omega)
  apply ub (e % p) (by omega) d1
  intro i hi0 hi
  have b1 := hb i hi0 (by omega)
  have a2 := ag (a + L - e + i) (by omega) (by omega)
  have r2 : rep w a p (a + L - e + i) = w (a + (p - e % p + i)) :=
    rep_at w a p (t := k - e / p - 1)
      (by rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; omega) (by omega) (by omega)
  exact b1.trans (a2.trans (r2.trans (zcongr (by omega))))

end Words

/-!
# No long square in the gap after a power

`W` has period `n`, and the block `[a, a + L)` is a power of a word without a
border, `L = k * p < n`.  A cut of the gap `[a + L, a + n]` cannot have a least
square whose size is larger than the gap `n - L`.
-/

namespace Words

/-- A local period may be applied any number of times inside its block. -/
theorem perOn_nat {w : Int → Nat} {q lo hi : Int} (hq : 0 < q) (h : PerOn w q lo hi) :
    ∀ t : Nat, ∀ x, lo ≤ x → x + (t : Int) * q < hi → w x = w (x + (t : Int) * q) := by
  intro t
  induction t with
  | zero => intro x _ _; simp
  | succ t ih =>
    intro x h1 h2
    have c : ((t + 1 : Nat) : Int) = (t : Int) + 1 := by omega
    have e : x + ((t + 1 : Nat) : Int) * q = (x + (t : Int) * q) + q := by
      rw [c, Int.add_mul, Int.one_mul, Int.add_assoc]
    have tq : 0 ≤ (t : Int) * q := Int.mul_nonneg (by omega) (by omega)
    rw [e] at h2 ⊢
    exact (ih x h1 (by omega)).trans (h (x + (t : Int) * q) (by omega) h2)

/-- If a block with period `q` contains a block with period `p` that is at
least `q + p` long, the whole block has period `p`. -/
theorem perOn_of_block {w : Int → Nat} {q p lo hi s L : Int} (hq : 0 < q) (hp : 0 < p)
    (h : PerOn w q lo hi) (hb : PerOn w p s (s + L)) (hlo : lo ≤ s) (hhi : s + L ≤ hi)
    (hlen : q + p ≤ L) : PerOn w p lo hi := by
  intro z hz1 hz2
  have r0 : 0 ≤ (z - s) % q := Int.emod_nonneg _ (by omega)
  have r1 : (z - s) % q < q := Int.emod_lt_of_pos _ hq
  have hd := Int.emod_add_mul_ediv (z - s) q
  have hc : q * ((z - s) / q) = (z - s) / q * q := Int.mul_comm _ _
  have mid := hb (s + (z - s) % q) (by omega) (by omega)
  by_cases ht : 0 ≤ (z - s) / q
  · -- `z` lies to the right of its representative
    have tn : (((z - s) / q).toNat : Int) = (z - s) / q := Int.toNat_of_nonneg ht
    have a1 := perOn_nat hq h ((z - s) / q).toNat (s + (z - s) % q) (by omega)
      (by rw [tn]; omega)
    have a2 := perOn_nat hq h ((z - s) / q).toNat (s + (z - s) % q + p) (by omega)
      (by rw [tn]; omega)
    rw [tn] at a1 a2
    exact (zcongr (by omega)).trans (a1.symm.trans (mid.trans (a2.trans (zcongr (by omega)))))
  · -- `z` lies to the left of its representative
    have ht' : 0 ≤ -((z - s) / q) := by omega
    have tn : ((-((z - s) / q)).toNat : Int) = -((z - s) / q) := Int.toNat_of_nonneg ht'
    have nm : -((z - s) / q) * q = -((z - s) / q * q) := Int.neg_mul _ _
    have a1 := perOn_nat hq h (-((z - s) / q)).toNat z hz1 (by rw [tn]; omega)
    have a2 := perOn_nat hq h (-((z - s) / q)).toNat (z + p) (by omega) (by rw [tn]; omega)
    rw [tn] at a1 a2
    exact a1.trans ((zcongr (by omega)).trans (mid.trans ((zcongr (by omega)).trans a2.symm)))

/-- A power has period `p` inside its block. -/
theorem perOn_of_agree {w : Int → Nat} {a p L : Int} (hp : 0 < p)
    (ag : AgreeOn w (rep w a p) a (a + L)) : PerOn w p a (a + L) := by
  intro x h1 h2
  have e1 := ag x h1 (by omega)
  have e2 := ag (x + p) (by omega) h2
  exact e1.trans ((rep_per w a p x).symm.trans e2.symm)

theorem no_long_square {W : Int → Nat} {n a p L k c d : Int} (per : Per W n)
    (hp : 0 < p) (hL : L = k * p) (ub : Unbordered W a p)
    (ag : AgreeOn W (rep W a p) a (a + L)) (hLn : L < n)
    (hc1 : a + L ≤ c) (hc2 : c ≤ a + n) (hd1 : n - L < d) (hd2 : d < n)
    (sq : Sq W c d) (least : ∀ d', 0 < d' → d' < d → ¬ Sq W c d') : False := by
  -- the lap at `c` has period `n - d`
  have perπ : PerOn W (n - d) c (c + n) := by
    intro y hy1 hy2
    have s1 := sq (y - d) (by omega) (by omega)
    have e : y - d + d = y := by omega
    rw [e] at s1
    have s2 := per (y - d)
    have e2 : y - d + n = y + (n - d) := by omega
    rw [e2] at s2
    exact s1.symm.trans s2.symm
  -- so the power has a border of length `L - (n - d)`
  have hb : Border W a L (L - (n - d)) := by
    intro i hi0 hi
    have s1 := perπ (a + n + i) (by omega) (by omega)
    have p1 := per (a + i)
    have p2 := per (a + (n - d) + i)
    exact p1.symm.trans ((zcongr (by omega)).trans (s1.trans
      ((zcongr (by omega)).trans (p2.trans (zcongr (by omega))))))
  have hmod := border_power hp hL ub ag (by omega) (by omega) hb
  have hge : p ≤ L - (n - d) := by
    apply Classical.byContradiction
    intro h
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  -- the copy of the power one period later makes the whole lap `p`-periodic
  have blk : PerOn W p (a + n) (a + n + L) := by
    intro x h1 h2
    have := perOn_of_agree hp ag (x - n) (by omega) (by omega)
    have e1 := per (x - n)
    have e2 := per (x - n + p)
    rw [Int.sub_add_cancel] at e1
    have e3 : x - n + p + n = x + p := by omega
    rw [e3] at e2
    exact e1.trans (this.trans e2.symm)
  have perp : PerOn W p c (c + n) :=
    perOn_of_block (by omega) hp perπ blk hc2 (by omega) (by omega)
  -- which gives a shorter square at `c`
  apply least (d - p) (by omega) (by omega)
  intro x hx1 hx2
  have s1 := sq x (by omega) hx2
  have s2 := perp (x + (d - p)) (by omega) (by omega)
  exact s1.trans ((zcongr (by omega)).trans s2.symm)

end Words

/-!
# The periodic model after a power

If no cut of the gap after the power is critical for `W`, the largest local
period `q` in the gap is at most the gap, and `W` agrees with a `q`-periodic
`Z` from one period before the first critical cut of `Z` in the gap to one
period after the last.
-/

namespace Words

theorem power_model {W : Int → Nat} {n a p L k : Int} (per : Per W n) (hp : 0 < p)
    (hL : L = k * p) (hL0 : 0 < L) (ub : Unbordered W a p)
    (ag : AgreeOn W (rep W a p) a (a + L)) (hLn : L < n)
    (nocrit : ∀ c, a + L ≤ c → c ≤ a + n → ¬ Crit W n c) :
    ∃ (Z : Int → Nat) (q c0 : Int), 0 < q ∧ q ≤ n - L ∧ Least Z q ∧
      a + L ≤ c0 ∧ c0 ≤ a + n ∧ Crit Z q c0 ∧
      ∀ j, a + L ≤ j → j ≤ a + n → Crit Z q j → AgreeOn W Z (j - q) (j + q) := by
  have small : ∀ k', a + L ≤ k' → k' ≤ a + n → ∃ d, 0 < d ∧ d ≤ n - 1 ∧ Sq W k' d := by
    intro k' h1 h2
    obtain ⟨d, hd0, hdn, hs⟩ := exists_sq_of_not_crit (nocrit k' h1 h2)
    exact ⟨d, hd0, by omega, hs⟩
  obtain ⟨q, hq1, hqn, Qq, Qmin⟩ := exists_least
    (fun q' => ∀ k', a + L ≤ k' → k' ≤ a + n → ∃ d, 0 < d ∧ d ≤ q' ∧ Sq W k' d)
    (lo := 1) (hi := n - 1) (by omega) small
  have hc : ∃ c, a + L ≤ c ∧ c ≤ a + n ∧ Sq W c q ∧ ∀ d, 0 < d → d < q → ¬ Sq W c d := by
    by_cases hq : q = 1
    · obtain ⟨d, hd0, hd1, hs⟩ := Qq (a + L) (Int.le_refl _) (by omega)
      have hd : d = q := by omega
      rw [hd] at hs
      exact ⟨a + L, Int.le_refl _, by omega, hs, fun d hd0 hdq _ => by omega⟩
    · apply Classical.byContradiction
      intro hne
      apply Qmin (q - 1) (by omega) (by omega)
      intro k' hk1 hk2
      obtain ⟨d, hd0, hdq, hs⟩ := Qq k' hk1 hk2
      by_cases hd : d = q
      · rw [hd] at hs
        apply Classical.byContradiction
        intro hno
        apply hne
        refine ⟨k', hk1, hk2, hs, ?_⟩
        intro d' hd0' hdq' hs'
        exact hno ⟨d', hd0', by omega, hs'⟩
      · exact ⟨d, hd0, by omega, hs⟩
  obtain ⟨c, hc1, hc2, sqc, leastc⟩ := hc
  have hq0 : 0 < q := by omega
  have hqb : q ≤ n - L := by
    apply Classical.byContradiction
    intro h
    exact no_long_square per hp hL ub ag hLn hc1 hc2 (by omega) (by omega) sqc leastc
  have critc := rep_crit sqc leastc
  exact ⟨rep W c q, q, c, hq0, hqb, critc.least (rep_per W c q) hq0, hc1, hc2, critc,
    row hq0 hc1 hc2 sqc leastc (fun s hs1 hs2 => Qq s hs1 hs2)⟩

/-- The first and the last critical cut of `Z` in the gap `[e, f]`, and the
agreement of `W` with `Z` between them. -/
theorem ends_model {W Z : Int → Nat} {q e f c0 : Int} (hq : 0 < q) (perZ : Per Z q)
    (h1 : e ≤ c0) (h2 : c0 ≤ f) (cc : Crit Z q c0)
    (rowZ : ∀ j, e ≤ j → j ≤ f → Crit Z q j → AgreeOn W Z (j - q) (j + q)) :
    ∃ l s, e ≤ l ∧ l ≤ s ∧ s ≤ f ∧ Crit Z q l ∧ Crit Z q s ∧
      (∀ t, e ≤ t → t < l → ¬ Crit Z q t) ∧ (∀ t, s < t → t ≤ f → ¬ Crit Z q t) ∧
      AgreeOn W Z (l - q) (s + q) := by
  obtain ⟨l, hl1, hl2, cl, minl⟩ := exists_least (fun t => Crit Z q t) h1 cc
  obtain ⟨m, hm1, hm2, cm, minm⟩ := exists_least (fun t => Crit Z q (-t))
    (lo := -f) (hi := -c0) (by omega) (by simpa using cc)
  refine ⟨l, -m, hl1, by omega, by omega, cl, cm, minl, ?_, ?_⟩
  · intro t ht1 ht2 ct
    exact minm (-t) (by omega) (by omega) (by simpa using ct)
  · intro x hx1 hx2
    by_cases hx : x < l + q
    · exact rowZ l hl1 (by omega) cl x hx1 hx
    · have r0 : 0 ≤ (x - l) % q := Int.emod_nonneg _ (by omega)
      have r1 : (x - l) % q < q := Int.emod_lt_of_pos _ hq
      have hd := Int.emod_add_mul_ediv (x - l) q
      have hc : q * ((x - l) / q) = (x - l) / q * q := Int.mul_comm _ _
      have ci := cl.add_mul perZ ((x - l) / q)
      by_cases hi : l + (x - l) / q * q ≤ f
      · have hle : l + (x - l) / q * q ≤ -m := by
          apply Classical.byContradiction
          intro h
          exact minm (-(l + (x - l) / q * q)) (by omega) (by omega) (by simpa using ci)
        exact rowZ _ (by omega) hi ci x (by omega) (by omega)
      · exact rowZ (-m) (by omega) (by omega) cm x (by omega) (by omega)

end Words

/-!
# The previous critical cut

Mirror image of `exists_next_crit`.  Before a critical cut `l` there is a
critical cut `j` in the same lap such that, for every cut `s` from `j` on, the
prefix `[l - q, s)` of the lap `[l - q, l)` occurs only once in the lap.
-/

namespace Words

theorem exists_prev_crit (Z : Int → Nat) {q l : Int} (hq : 1 < q) (per : Per Z q)
    (cl : Crit Z q l) :
    ∃ j, l - q < j ∧ j < l ∧ Crit Z q j ∧
      ∀ s, j ≤ s → s < l → ∀ κ, l - q < κ → κ + (s - (l - q)) ≤ l →
        ¬ ∀ e, 0 ≤ e → e < s - (l - q) → Z (κ + e) = Z (l - q + e) := by
  have cl' : Crit (revS Z) q (-l) := crit_revS.mpr (by simpa using cl)
  obtain ⟨j', h1, h2, cj', uq⟩ := exists_next_crit (revS Z) hq per.revS cl'
  refine ⟨-j', by omega, by omega, crit_revS.mp cj', ?_⟩
  intro s hs1 hs2 κ hκ1 hκ2 occ
  refine uq (-s) (by omega) (by omega) (-κ - (s - (l - q))) (by omega) (by omega) ?_
  intro e he0 he
  show Z (-1 - (-κ - (s - (l - q)) + e)) = Z (-1 - (-s + e))
  exact (zcongr (by omega)).trans
    ((occ (s - (l - q) - 1 - e) (by omega) (by omega)).trans (zcongr (by omega)))

end Words
