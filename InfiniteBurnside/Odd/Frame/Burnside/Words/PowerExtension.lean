import InfiniteBurnside.Odd.Frame.Burnside.Words.GapSides

set_option autoImplicit false

/-!
# The block between the copies is a power

Write `r = (n - L) % q` and `H = q - r`.  The block `[a + L + r, a + L + q)` of
the model has length `H`.  It is read from the left as the power starting
again, and from the right as the power ending.  The two readings overlap, so
`H` is a whole number of periods of the power, and the block is a power of the
same word.
-/

namespace Words

variable {W Z : Int → Nat} {n a p L k q l s : Int}

/-- The length of the block is a whole number of periods of the power. -/
theorem Gap.block_mod (g : Gap W Z n a p L k q l s) : (q - (n - L) % q) % p = 0 := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨hH, cps, _, firstM, hl, hs⟩ := g.common
  obtain ⟨he1, he2⟩ := g.ends
  have hp := g.hp
  have hL := g.hL
  have r0 : 0 ≤ (n - L) % q := Int.emod_nonneg _ (by have := g.hq; omega)
  have d0 : 0 ≤ (q - (n - L) % q) % p := Int.emod_nonneg _ (by omega)
  have d1 : (q - (n - L) % q) % p < p := Int.emod_lt_of_pos _ hp
  have hd := Int.emod_add_mul_ediv (q - (n - L) % q) p
  have hc : p * ((q - (n - L) % q) / p) = (q - (n - L) % q) / p * p := Int.mul_comm _ _
  by_cases hA : (q - (n - L) % q) / p = 1
  · -- the first and the last period of the block overlap
    rw [hA] at hd
    apply g.ub (p - (q - (n - L) % q) % p) (by omega) (by omega)
    intro i hi0 hi
    have f1 := firstM i hi0 (by omega)
    have f2 := cps i hi0 (by omega)
    have f3 := firstM ((q - (n - L) % q) % p + i) (by omega) (by omega)
    exact f1.trans (f2.trans ((zcongr (by omega)).trans (f3.symm.trans (zcongr (by omega)))))
  · -- at least two periods: both readings cover the second period
    have hA2 : 2 ≤ (q - (n - L) % q) / p := by
      apply Classical.byContradiction
      intro h
      have h0 : (q - (n - L) % q) / p ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_right h0 (Int.le_of_lt hp)
      rw [Int.zero_mul] at this
      omega
    have h2p := Int.mul_le_mul_of_nonneg_right hA2 (Int.le_of_lt hp)
    apply g.ub ((q - (n - L) % q) % p) (by omega) d1
    intro i hi0 hi
    have lf := g.left (p + i) (by omega) (by omega)
    have rt := g.right (q - (n - L) % q - p - i) (by omega) (by omega)
    have v1 : rep W a p (a + (p + i)) = W (a + i) :=
      rep_at W a p (t := 1) (by omega) hi0 (by omega)
    have v2 : rep W a p (a + L - (q - (n - L) % q - p - i))
        = W (a + (p - (q - (n - L) % q) % p + i)) :=
      rep_at W a p (t := k - (q - (n - L) % q) / p)
        (by rw [Int.sub_mul]; omega) (by omega) (by omega)
    exact v1.symm.trans (lf.symm.trans ((zcongr (by omega)).trans
      (rt.trans (v2.trans (zcongr (by omega))))))

/-- The block between the two copies spells the power from its start. -/
theorem Gap.block (g : Gap W Z n a p L k q l s) :
    ∀ o, 0 ≤ o → o < q - (n - L) % q →
      Z (a + L + (n - L) % q + o) = rep W a p (a + o) := by
  intro o ho0 ho
  obtain ⟨hH, _, _, _, hl, hs⟩ := g.common
  obtain ⟨he1, he2⟩ := g.ends
  have hmod := g.block_mod
  have hL := g.hL
  have hd := Int.emod_add_mul_ediv (q - (n - L) % q) p
  have hc : p * ((q - (n - L) % q) / p) = (q - (n - L) % q) / p * p := Int.mul_comm _ _
  rw [hmod] at hd
  by_cases hlo : o < s + q - (a + n)
  · exact g.left o ho0 hlo
  · have e := g.right (q - (n - L) % q - o) (by omega) (by omega)
    have e2 := (rep_per W a p).add_mul (a + o) (k - (q - (n - L) % q) / p)
    exact (zcongr (by omega)).trans (e.trans ((zcongr (by rw [Int.sub_mul]; omega)).trans e2))

end Words

/-!
# The last contradiction

The block between the two copies is a power of the same word, inside the
model, whose period `q` is smaller than `n`.  The word lemma for `q` gives a
critical cut of the model at or before the start of that block.  Then the lap
of the model that ends at its first critical cut in the gap is a stretch of the
repeated word, and `p < q`, so that lap has a border.  It has none.
-/

namespace Words

/-- The word lemma for all smaller circumferences. -/
def PowBelow (n : Int) : Prop :=
  ∀ (Z : Int → Nat) (q : Int), q < n → Least Z q →
    ∀ a p L k : Int, 0 < p → L = k * p → 0 < L → L ≤ q → Unbordered Z a p →
      AgreeOn Z (rep Z a p) a (a + L) → ∃ c, c ≤ a ∧ a + L ≤ c + q ∧ Crit Z q c

variable {W Z : Int → Nat} {n a p L k q l s : Int}

theorem Gap.false (g : Gap W Z n a p L k q l s) (ih : PowBelow n) : False := by
  obtain ⟨hH, _, hM, _, hl, hs⟩ := g.common
  have blk := g.block
  have hmod := g.block_mod
  have hpq := g.p_lt_q
  have perZ := g.leastZ.1
  have hp := g.hp
  have hL := g.hL
  have hq := g.hq
  have hqb := g.hqb
  have hL0 := g.hL0
  have hel := g.el
  have hls := g.ls
  have hsf := g.sf
  have r0 : 0 ≤ (n - L) % q := Int.emod_nonneg _ (by omega)
  have r1 : (n - L) % q < q := Int.emod_lt_of_pos _ hq
  have hdiv := Int.emod_add_mul_ediv (n - L) q
  have hcomm : q * ((n - L) / q) = (n - L) / q * q := Int.mul_comm _ _
  have hd := Int.emod_add_mul_ediv (q - (n - L) % q) p
  have hc : p * ((q - (n - L) % q) / p) = (q - (n - L) % q) / p * p := Int.mul_comm _ _
  rw [hmod] at hd
  -- the block is a power inside the model
  have perB : PerOn Z p (a + L + (n - L) % q) (a + L + (n - L) % q + (q - (n - L) % q)) := by
    intro x hx1 hx2
    have b1 := blk (x - (a + L + (n - L) % q)) (by omega) (by omega)
    have b2 := blk (x + p - (a + L + (n - L) % q)) (by omega) (by omega)
    have b3 := rep_per W a p (a + (x - (a + L + (n - L) % q)))
    exact (zcongr (by omega)).trans (b1.trans (b3.symm.trans ((zcongr (by omega)).trans
      (b2.symm.trans (zcongr (by omega))))))
  have agB := agree_rep_of_perOn hp perB
  -- the word lemma for the smaller circumference `q`
  obtain ⟨c, hc1, hc2, cc⟩ := ih Z q (by omega) g.leastZ (a + L + (n - L) % q) p
    (q - (n - L) % q) ((q - (n - L) % q) / p) hp (by omega) (by omega) (by omega) hM agB
  have hlc : l ≤ c := by
    apply Classical.byContradiction
    intro h
    exact g.minl c (by omega) (by omega) cc
  have cs' := cc.add_mul perZ ((n - L) / q)
  have hsc : c + (n - L) / q * q ≤ s := by
    apply Classical.byContradiction
    intro h
    exact g.maxs (c + (n - L) / q * q) (by omega) (by omega) cs'
  -- the lap of the model ending at `l` is a stretch of the repeated word
  have lap : ∀ x, l - q ≤ x → x < l → Z x = rep W a p x := by
    intro x hx1 hx2
    by_cases hx : x < a + L
    · exact g.zl x hx1 hx
    · have e1 := perZ x
      have e2 := g.left (q - (n - L) % q + (x - (a + L))) (by omega) (by omega)
      have e3 := (rep_per W a p).add_mul x ((q - (n - L) % q) / p - k)
      exact e1.symm.trans ((zcongr (by omega)).trans
        (e2.trans ((zcongr (by rw [Int.sub_mul]; omega)).trans e3)))
  -- so it has a border
  have ubZ : Unbordered Z (l - q) q :=
    (unbordered_iff_crit perZ (l - q)).mpr (g.cl.unshift perZ)
  apply ubZ (q - p) (by omega) (by omega)
  intro i hi0 hi
  have l1 := lap (l - q + i) (by omega) (by omega)
  have l2 := lap (l - q + i + p) (by omega) (by omega)
  have l3 := rep_per W a p (l - q + i)
  exact l1.trans (l3.symm.trans (l2.symm.trans (zcongr (by omega))))

end Words

/-!
# The word lemma for whole powers

Let `W` have least period `n`.  Let the block `[a, a + p)` have no border, and
let the block `[a, a + L)`, with `L = k * p` and `0 < L ≤ n`, be the power of it
(it agrees with the repetition `rep W a p`).  Then a lap `[c, c + n)` without a
border contains the whole power.

This is the statement that the rank induction quotes: the designated lap of a
longer period can be chosen to contain a whole power of the designated lap of
a shorter one.
-/

namespace Words

/-- One step of the induction on the circumference. -/
theorem power_step {W : Int → Nat} {n : Int} (hW : Least W n) (ih : PowBelow n)
    {a p L k : Int} (hp : 0 < p) (hL : L = k * p) (hL0 : 0 < L) (hLn : L ≤ n)
    (ub : Unbordered W a p) (ag : AgreeOn W (rep W a p) a (a + L)) :
    ∃ c, c ≤ a ∧ a + L ≤ c + n ∧ Crit W n c := by
  have per := hW.1
  have hn := hW.2.1
  have hpL : p ≤ L := by
    by_cases hk : 1 ≤ k
    · have := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt hp)
      rw [Int.one_mul] at this
      omega
    · have hk' : k ≤ 0 := by omega
      have := Int.mul_le_mul_of_nonneg_right hk' (Int.le_of_lt hp)
      rw [Int.zero_mul] at this
      omega
  by_cases hfull : L = n
  · -- the power fills a whole lap
    by_cases hpn : p = n
    · exact ⟨a, Int.le_refl _, by omega,
        (unbordered_iff_crit per a).mp (by rw [← hpn]; exact ub)⟩
    · exfalso
      have perOn : PerOn W p a (a + n + p) := by
        intro x hx1 hx2
        by_cases hx : x + p < a + L
        · exact perOn_of_agree hp ag x hx1 hx
        · have e1 := ag x hx1 (by omega)
          have e2 := per (x + p - n)
          have e3 := ag (x + p - n) (by omega) (by omega)
          have e4 := (rep_per W a p).add_mul x (1 - k)
          exact e1.trans (e4.symm.trans ((zcongr (by rw [Int.sub_mul]; omega)).trans
            (e3.symm.trans (e2.symm.trans (zcongr (by omega))))))
      exact hW.2.2 p hp (by omega) (per.of_perOn hn perOn (by omega))
  · have hLn' : L < n := by omega
    by_cases hex : ∃ c, a + L ≤ c ∧ c ≤ a + n ∧ Crit W n c
    · -- a critical cut of `W` in the gap: take the lap that ends there
      obtain ⟨c, h1, h2, cc⟩ := hex
      exact ⟨c - n, by omega, by omega, cc.unshift per⟩
    · have nocrit : ∀ c, a + L ≤ c → c ≤ a + n → ¬ Crit W n c :=
        fun c h1 h2 cc => hex ⟨c, h1, h2, cc⟩
      obtain ⟨Z, q, c0, hq0, hqb, leastZ, h1, h2, cc0, rowZ⟩ :=
        power_model per hp hL hL0 ub ag hLn' nocrit
      have perZ := leastZ.1
      obtain ⟨l, s, hl1, hls, hs2, cl, cs, minl, maxs, agZ⟩ :=
        ends_model hq0 perZ h1 h2 cc0 rowZ
      by_cases hA : l - q ≤ a
      · -- the lap of the model that ends at `l` contains the power
        have ubZ : Unbordered Z (l - q) q :=
          (unbordered_iff_crit perZ (l - q)).mpr (cl.unshift perZ)
        have ubW : Unbordered W (l - q) q :=
          Unbordered.congr (fun i hi0 hi => agZ (l - q + i) (by omega) (by omega)) ubZ
        obtain ⟨c, hc1, hc2, uc⟩ := extension hW hq0 (by omega) ubW
        exact ⟨c, by omega, by omega, (unbordered_iff_crit per c).mp uc⟩
      · by_cases hB : a + n + L ≤ s + q
        · -- the lap of the model that starts at `s` contains the next copy
          have ubZ : Unbordered Z s q := (unbordered_iff_crit perZ s).mpr cs
          have ubW : Unbordered W (s - n) q :=
            Unbordered.congr (fun i hi0 hi =>
              ((zcongr (by omega)).trans (per (s - n + i))).symm.trans
                (agZ (s + i) (by omega) (by omega))) ubZ
          obtain ⟨c, hc1, hc2, uc⟩ := extension hW hq0 (by omega) ubW
          exact ⟨c, by omega, by omega, (unbordered_iff_crit per c).mp uc⟩
        · exact (Gap.false (W := W) (Z := Z) (k := k)
            ⟨per, hn, hW.2.2, hp, hL, hL0, hLn', ub, ag, hq0, hqb, leastZ, hl1, hls, hs2,
              cl, cs, minl, maxs, agZ, by omega, by omega⟩ ih).elim

theorem power_aux : ∀ N : Nat, ∀ (W : Int → Nat) (n : Int), n ≤ N → Least W n →
    ∀ a p L k : Int, 0 < p → L = k * p → 0 < L → L ≤ n → Unbordered W a p →
      AgreeOn W (rep W a p) a (a + L) → ∃ c, c ≤ a ∧ a + L ≤ c + n ∧ Crit W n c := by
  intro N
  induction N with
  | zero =>
    intro W n hn hW a p L k _ _ _ _ _ _
    have := hW.2.1
    omega
  | succ N ih =>
    intro W n hn hW a p L k hp hL hL0 hLn ub ag
    have below : PowBelow n := by
      intro Z q hq hZ a' p' L' k' hp' hL' hL0' hLq ub' ag'
      exact ih Z q (by omega) hZ a' p' L' k' hp' hL' hL0' hLq ub' ag'
    exact power_step hW below hp hL hL0 hLn ub ag

/-- **Word lemma.**  In a sequence of least period `n`, a power `[a, a + L)`,
`L = k * p ≤ n`, of a block `[a, a + p)` without a border lies inside a lap
`[c, c + n)` without a border. -/
theorem power_extension {W : Int → Nat} {n : Int} (hW : Least W n) {a p L k : Int}
    (hp : 0 < p) (hL : L = k * p) (hL0 : 0 < L) (hLn : L ≤ n) (ub : Unbordered W a p)
    (ag : AgreeOn W (rep W a p) a (a + L)) :
    ∃ c, c ≤ a ∧ a + L ≤ c + n ∧ Unbordered W c n := by
  obtain ⟨c, h1, h2, cc⟩ :=
    power_aux n.toNat W n (by omega) hW a p L k hp hL hL0 hLn ub ag
  exact ⟨c, h1, h2, (unbordered_iff_crit hW.1 c).mpr cc⟩

end Words
