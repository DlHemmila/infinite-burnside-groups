import InfiniteBurnside.Odd.Frame.Burnside.Words.Periods

set_option autoImplicit false

/-!
# The lexicographic order on the suffixes of a block

Letters are natural numbers.  `GtS f z p k l` says that the suffix `[k, p)` of
the block `[0, p)` is greater than the suffix `[l, p)`, where a proper prefix is
smaller and letters are compared in the usual order (`f = false`) or in the
opposite order (`f = true`).  This is the order of the critical cut lemma.
-/

namespace Words

/-- The order on letters, or its opposite. -/
def ltf (f : Bool) (a b : Nat) : Prop := if f then b < a else a < b

theorem ltf_irrefl (f : Bool) (a : Nat) : ¬ ltf f a a := by
  cases f <;> simp [ltf]

theorem ltf_trans {f : Bool} {a b c : Nat} (h1 : ltf f a b) (h2 : ltf f b c) : ltf f a c := by
  cases f <;> simp [ltf] at * <;> omega

theorem ltf_tri (f : Bool) (a b : Nat) : ltf f a b ∨ a = b ∨ ltf f b a := by
  cases f <;> simp [ltf] <;> omega

theorem ltf_flip {f : Bool} {a b : Nat} : ltf (!f) a b ↔ ltf f b a := by
  cases f <;> simp [ltf]

/-- The suffix `[k, p)` is greater than the suffix `[l, p)`. -/
def GtS (f : Bool) (z : Int → Nat) (p k l : Int) : Prop :=
  ∃ m : Int, 0 ≤ m ∧ (∀ i, 0 ≤ i → i < m → z (k + i) = z (l + i)) ∧
    ((k + m < p ∧ l + m < p ∧ ltf f (z (l + m)) (z (k + m))) ∨ (l + m = p ∧ k + m < p))

variable {f : Bool} {z : Int → Nat} {p : Int}

theorem GtS.irrefl {k : Int} : ¬ GtS f z p k k := by
  rintro ⟨m, _, _, h | h⟩
  · exact ltf_irrefl _ _ h.2.2
  · omega

theorem GtS.trans {a b c : Int} (h1 : GtS f z p a b) (h2 : GtS f z p b c) : GtS f z p a c := by
  obtain ⟨m1, hm1, ag1, d1⟩ := h1
  obtain ⟨m2, hm2, ag2, d2⟩ := h2
  rcases Int.lt_trichotomy m1 m2 with h | h | h
  · -- the first pair is decided first
    refine ⟨m1, hm1, fun i hi0 hi => (ag1 i hi0 hi).trans (ag2 i hi0 (by omega)), ?_⟩
    have e := ag2 m1 hm1 h
    rcases d1 with ⟨ha, hb, hlt⟩ | ⟨hb, ha⟩
    · left
      refine ⟨ha, ?_, ?_⟩
      · rcases d2 with ⟨_, hc, _⟩ | ⟨hc, _⟩ <;> omega
      · rw [← e]; exact hlt
    · rcases d2 with ⟨hb2, _, _⟩ | ⟨_, hb2⟩ <;> omega
  · subst h
    refine ⟨m1, hm1, fun i hi0 hi => (ag1 i hi0 hi).trans (ag2 i hi0 hi), ?_⟩
    rcases d1 with ⟨ha, hb, hlt⟩ | ⟨hb, ha⟩
    · rcases d2 with ⟨_, hc, hlt2⟩ | ⟨hc, _⟩
      · left; exact ⟨ha, hc, ltf_trans hlt2 hlt⟩
      · right; exact ⟨hc, ha⟩
    · rcases d2 with ⟨hb2, _, _⟩ | ⟨_, hb2⟩ <;> omega
  · -- the second pair is decided first
    refine ⟨m2, hm2, fun i hi0 hi => (ag1 i hi0 (by omega)).trans (ag2 i hi0 hi), ?_⟩
    have e := ag1 m2 hm2 h
    have ha : a + m2 < p := by
      rcases d1 with ⟨ha, _, _⟩ | ⟨_, ha⟩ <;> omega
    rcases d2 with ⟨_, hc, hlt⟩ | ⟨hc, _⟩
    · left
      refine ⟨ha, hc, ?_⟩
      rw [e]; exact hlt
    · right; exact ⟨hc, ha⟩

theorem GtS.asymm {k l : Int} (h1 : GtS f z p k l) (h2 : GtS f z p l k) : False :=
  GtS.irrefl (h1.trans h2)

/-- Equal first letters: compare the rest. -/
theorem GtS.cons {k l : Int} (e : z k = z l) (h : GtS f z p (k + 1) (l + 1)) : GtS f z p k l := by
  obtain ⟨m, hm, ag, d⟩ := h
  refine ⟨m + 1, by omega, ?_, ?_⟩
  · intro i hi0 hi
    by_cases h0 : i = 0
    · subst h0; simpa using e
    · have := ag (i - 1) (by omega) (by omega)
      have e1 : k + 1 + (i - 1) = k + i := by omega
      have e2 : l + 1 + (i - 1) = l + i := by omega
      rw [e1, e2] at this
      exact this
  · have e1 : k + (m + 1) = k + 1 + m := by omega
    have e2 : l + (m + 1) = l + 1 + m := by omega
    rw [e1, e2]
    exact d

theorem GtS.total_aux (f : Bool) (z : Int → Nat) (p : Int) :
    ∀ n : Nat, ∀ k l : Int, k ≤ p → l ≤ p → k ≠ l → p - k ≤ n →
      GtS f z p k l ∨ GtS f z p l k := by
  intro n
  induction n with
  | zero =>
    intro k l hk hl hne hn
    right
    exact ⟨0, by omega, fun i h0 h1 => by omega, Or.inr ⟨by omega, by omega⟩⟩
  | succ n ih =>
    intro k l hk hl hne hn
    by_cases hkp : k = p
    · right
      exact ⟨0, by omega, fun i h0 h1 => by omega, Or.inr ⟨by omega, by omega⟩⟩
    by_cases hlp : l = p
    · left
      exact ⟨0, by omega, fun i h0 h1 => by omega, Or.inr ⟨by omega, by omega⟩⟩
    rcases ltf_tri f (z k) (z l) with h | h | h
    · right
      exact ⟨0, by omega, fun i h0 h1 => by omega, Or.inl ⟨by omega, by omega, by simpa using h⟩⟩
    · rcases ih (k + 1) (l + 1) (by omega) (by omega) (by omega) (by omega) with g | g
      · left; exact g.cons h
      · right; exact g.cons h.symm
    · left
      exact ⟨0, by omega, fun i h0 h1 => by omega, Or.inl ⟨by omega, by omega, by simpa using h⟩⟩

/-- Two different suffixes are comparable. -/
theorem GtS.total (f : Bool) (z : Int → Nat) {p k l : Int} (hk : k ≤ p) (hl : l ≤ p)
    (hne : k ≠ l) : GtS f z p k l ∨ GtS f z p l k :=
  GtS.total_aux f z p (p - k).toNat k l hk hl hne (by omega)

/-- There is a greatest nonempty suffix. -/
theorem exists_greatest (f : Bool) (z : Int → Nat) {p : Int} (hp : 0 < p) :
    ∃ j, 0 ≤ j ∧ j < p ∧ ∀ k, 0 ≤ k → k < p → k ≠ j → GtS f z p j k := by
  have aux : ∀ n : Nat, 0 < n → (n : Int) ≤ p →
      ∃ j : Int, 0 ≤ j ∧ j < n ∧ ∀ k : Int, 0 ≤ k → k < n → k ≠ j → GtS f z p j k := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hnp
      by_cases hn : n = 0
      · subst hn
        exact ⟨0, by omega, by omega, fun k h0 h1 hne => by omega⟩
      · obtain ⟨j, hj0, hjn, hj⟩ := ih (by omega) (by omega)
        have h1 : j ≤ p := by omega
        have h2 : (n : Int) ≤ p := by omega
        have h3 : j ≠ (n : Int) := by omega
        rcases GtS.total f z h1 h2 h3 with g | g
        · refine ⟨j, hj0, by omega, ?_⟩
          intro k hk0 hk hne
          by_cases hkn : k = (n : Int)
          · subst hkn; exact g
          · exact hj k hk0 (by omega) hne
        · refine ⟨(n : Int), by omega, by omega, ?_⟩
          intro k hk0 hk hne
          by_cases hkj : k = j
          · subst hkj; exact g
          · exact g.trans (hj k hk0 (by omega) hkj)
  obtain ⟨j, hj0, hjn, hj⟩ := aux p.toNat (by omega) (by omega)
  exact ⟨j, hj0, by omega, fun k hk0 hk hne => hj k hk0 (by omega) hne⟩

/-- The greater suffix does not start with a smaller letter. -/
theorem GtS.first {k l : Int} (h : GtS f z p k l) (hl : l < p) : ¬ ltf f (z k) (z l) := by
  obtain ⟨m, hm, ag, d⟩ := h
  intro hlt
  by_cases h0 : m = 0
  · subst h0
    rcases d with ⟨_, _, h2⟩ | ⟨h2, _⟩
    · simp at h2
      exact ltf_irrefl _ _ (ltf_trans hlt h2)
    · omega
  · have := ag 0 (by omega) (by omega)
    simp at this
    rw [this] at hlt
    exact ltf_irrefl _ _ hlt

end Words

/-!
# The next unbordered cut

Let the lap `[0, p)` of a `p`-periodic sequence have no border, with `p > 1`.
Take the greatest suffix of the lap for the usual order of letters and for the
opposite order.  They start at different cuts.  The later of the two cuts is
critical, and the suffix that starts there occurs only once in the lap.
-/

namespace Words

theorem zcongr {z : Int → Nat} {a b : Int} (h : a = b) : z a = z b := by rw [h]

variable {f : Bool} {z : Int → Nat} {p j : Int}

/-- The greatest suffix occurs only once in the lap. -/
theorem greatest_unique (hjp : j < p)
    (gj : ∀ k, 0 ≤ k → k < p → k ≠ j → GtS f z p j k)
    (k : Int) (hk0 : 0 ≤ k) (hkj : k < j)
    (occ : ∀ e, 0 ≤ e → e < p - j → z (k + e) = z (j + e)) : False := by
  have g : GtS f z p k j := ⟨p - j, by omega, occ, Or.inr ⟨by omega, by omega⟩⟩
  exact (gj k hk0 (by omega) (by omega)).asymm g

/-- The four cases show that no square shorter than `p` is centred at the later cut. -/
theorem greatest_crit (per : Per z p) (c0 : Crit z p 0) {i : Int}
    (hi0 : 0 ≤ i) (hij : i < j) (hjp : j < p)
    (gj : ∀ k, 0 ≤ k → k < p → k ≠ j → GtS f z p j k)
    (gi : ∀ k, 0 ≤ k → k < p → k ≠ i → GtS (!f) z p i k) : Crit z p j := by
  intro d hd hdp hsq
  -- a period `d` on the whole lap is a border, which the lap does not have
  have border : (∀ x, 0 ≤ x → x < p - d → z x = z (x + d)) → False := by
    intro hb
    have hB : Border z 0 p (p - d) := by
      intro t ht0 ht
      exact (zcongr (by omega)).trans ((hb t ht0 ht).trans (zcongr (by omega)))
    exact c0 (p - d) (by omega) (by omega) ((border_iff_sq per 0 (p - d)).mp hB)
  by_cases h1 : d ≤ j
  · by_cases h2 : p - j ≤ d
    · -- case 1: the greatest suffix would occur at `j - d`
      refine greatest_unique hjp gj (j - d) (by omega) (by omega) ?_
      intro e he0 he
      exact (hsq (j - d + e) (by omega) (by omega)).trans (zcongr (by omega))
    · -- case 2: the suffix at `j - d` would be greater
      obtain ⟨m, hm, ag, dec⟩ := gj (j + d) (by omega) (by omega) (by omega)
      have g : GtS f z p (j - d) j := by
        refine ⟨m + d, by omega, ?_, ?_⟩
        · intro t ht0 ht
          by_cases htd : t < d
          · exact (hsq (j - d + t) (by omega) (by omega)).trans (zcongr (by omega))
          · exact (zcongr (by omega)).trans
              ((ag (t - d) (by omega) (by omega)).trans (zcongr (by omega)))
        · rcases dec with ⟨a1, a2, hlt⟩ | ⟨a1, a2⟩
          · left
            refine ⟨by omega, by omega, ?_⟩
            have e1 : z (j + (m + d)) = z (j + d + m) := zcongr (by omega)
            have e2 : z (j - d + (m + d)) = z (j + m) := zcongr (by omega)
            rw [e1, e2]; exact hlt
          · right; exact ⟨by omega, by omega⟩
      exact (gj (j - d) (by omega) (by omega) (by omega)).asymm g
  · by_cases h2 : p - j ≤ d
    · -- case 3: the square contains the lap
      exact border (fun x hx0 hx => hsq x (by omega) (by omega))
    · -- case 4
      have pre : ∀ x, 0 ≤ x → x < j → z x = z (x + d) :=
        fun x hx0 hx => hsq x (by omega) hx
      obtain ⟨m, hm, ag, dec⟩ := gj (j + d) (by omega) (by omega) (by omega)
      rcases dec with ⟨a1, a2, hlt⟩ | ⟨a1, a2⟩
      · -- decided by a letter: the other order prefers the suffix at `i + d`
        have g : GtS (!f) z p (i + d) i := by
          refine ⟨(j - i) + m, by omega, ?_, ?_⟩
          · intro t ht0 ht
            by_cases htj : i + t < j
            · exact (zcongr (by omega)).trans (pre (i + t) (by omega) htj).symm
            · exact (zcongr (by omega)).trans
                ((ag (t - (j - i)) (by omega) (by omega)).symm.trans (zcongr (by omega)))
          · left
            refine ⟨by omega, by omega, ?_⟩
            have e1 : z (i + (j - i + m)) = z (j + m) := zcongr (by omega)
            have e2 : z (i + d + (j - i + m)) = z (j + d + m) := zcongr (by omega)
            rw [e1, e2]
            exact ltf_flip.mpr hlt
        exact (gi (i + d) (by omega) (by omega) (by omega)).asymm g
      · -- a prefix: the lap has period `d`
        refine border ?_
        intro x hx0 hx
        by_cases hxj : x < j
        · exact pre x hx0 hxj
        · exact (zcongr (by omega)).trans
            ((ag (x - j) (by omega) (by omega)).trans (zcongr (by omega)))

theorem inner_of_pair {i : Int} (per : Per z p) (c0 : Crit z p 0)
    (hi0 : 0 ≤ i) (hij : i < j) (hjp : j < p)
    (gj : ∀ k, 0 ≤ k → k < p → k ≠ j → GtS f z p j k)
    (gi : ∀ k, 0 ≤ k → k < p → k ≠ i → GtS (!f) z p i k) :
    0 < j ∧ j < p ∧ Crit z p j ∧
      ∀ s, 0 < s → s ≤ j → ∀ k, 0 ≤ k → k < s →
        ¬ ∀ e, 0 ≤ e → e < p - s → z (k + e) = z (s + e) := by
  refine ⟨by omega, hjp, greatest_crit per c0 hi0 hij hjp gj gi, ?_⟩
  intro s hs0 hsj k hk0 hks occ
  refine greatest_unique hjp gj (k + (j - s)) (by omega) (by omega) ?_
  intro e he0 he
  exact (zcongr (by omega)).trans
    ((occ (j - s + e) (by omega) (by omega)).trans (zcongr (by omega)))

/-- Some cut strictly inside the lap is critical, and for
every cut `s` up to it the suffix `[s, p)` occurs only once in the lap. -/
theorem exists_inner_crit (z : Int → Nat) {p : Int} (hp : 1 < p) (per : Per z p)
    (c0 : Crit z p 0) :
    ∃ j, 0 < j ∧ j < p ∧ Crit z p j ∧
      ∀ s, 0 < s → s ≤ j → ∀ k, 0 ≤ k → k < s →
        ¬ ∀ e, 0 ≤ e → e < p - s → z (k + e) = z (s + e) := by
  obtain ⟨j1, a0, a1, g1⟩ := exists_greatest false z (p := p) (by omega)
  obtain ⟨j2, b0, b1, g2⟩ := exists_greatest true z (p := p) (by omega)
  have hne : j1 ≠ j2 := by
    intro h
    subst h
    -- one cut greatest for both orders: all letters of the lap are equal
    have all : ∀ l, 0 ≤ l → l < p → z l = z j1 := by
      intro l hl0 hl
      by_cases hlj : l = j1
      · rw [hlj]
      · have n1 := (g1 l hl0 hl hlj).first hl
        have n2 := (g2 l hl0 hl hlj).first hl
        simp [ltf] at n1 n2
        omega
    have hB : Border z 0 p 1 := by
      intro t ht0 ht
      have t0 : t = 0 := by omega
      subst t0
      exact (zcongr (by omega)).trans ((all 0 (by omega) (by omega)).trans
        ((all (p - 1) (by omega) (by omega)).symm.trans (zcongr (by omega))))
    exact c0 1 (by omega) hp ((border_iff_sq per 0 1).mp hB)
  rcases Int.lt_trichotomy j1 j2 with h | h | h
  · exact ⟨j2, inner_of_pair (f := true) per c0 a0 h b1 g2 g1⟩
  · exact absurd h hne
  · exact ⟨j1, inner_of_pair (f := false) per c0 b0 h a1 g1 g2⟩

end Words
