import InfiniteBurnside.Odd.Frame.Burnside.Words.CriticalCuts

set_option autoImplicit false

/-!
# Translating, reversing and repeating a sequence

Small tools for the critical cut lemma on local periods, including the statements about squares and critical
cuts move with a translation or a reversal, and `rep w c p` repeats the block
`[c, c + p)` of `w` with period `p`, in phase.
-/

namespace Words

variable {α : Type}

/-- Translate: the cut `j` of `shiftS w a` is the cut `j + a` of `w`. -/
def shiftS (w : Int → α) (a : Int) : Int → α := fun x => w (x + a)

theorem Per.shiftS {w : Int → α} {n : Int} (h : Per w n) (a : Int) : Per (shiftS w a) n := by
  intro i
  show w (i + n + a) = w (i + a)
  have e : i + n + a = i + a + n := by omega
  rw [e, h]

theorem sq_shiftS {w : Int → α} {a j d : Int} : Sq (shiftS w a) j d ↔ Sq w (j + a) d := by
  constructor
  · intro h x hx1 hx2
    have := h (x - a) (by omega) (by omega)
    simp only [shiftS] at this
    have e1 : x - a + a = x := by omega
    have e2 : x - a + d + a = x + d := by omega
    rw [e1, e2] at this
    exact this
  · intro h x hx1 hx2
    show w (x + a) = w (x + d + a)
    have := h (x + a) (by omega) (by omega)
    have e : x + a + d = x + d + a := by omega
    rw [e] at this
    exact this

theorem crit_shiftS {w : Int → α} {a n j : Int} :
    Crit (shiftS w a) n j ↔ Crit w n (j + a) := by
  constructor
  · intro c d hd hdn hs; exact c d hd hdn (sq_shiftS.mpr hs)
  · intro c d hd hdn hs; exact c d hd hdn (sq_shiftS.mp hs)

/-- Reverse: the cut `j` of `revS w` is the cut `-j` of `w`. -/
def revS (w : Int → α) : Int → α := fun x => w (-1 - x)

theorem Per.revS {w : Int → α} {n : Int} (h : Per w n) : Per (revS w) n := by
  intro i
  show w (-1 - (i + n)) = w (-1 - i)
  have e : -1 - (i + n) = (-1 - i) - n := by omega
  rw [e, h.sub]

theorem sq_revS {w : Int → α} {j d : Int} : Sq (revS w) j d ↔ Sq w (-j) d := by
  constructor
  · intro h y hy1 hy2
    have := h (-1 - y - d) (by omega) (by omega)
    simp only [revS] at this
    have e1 : -1 - (-1 - y - d) = y + d := by omega
    have e2 : -1 - (-1 - y - d + d) = y := by omega
    rw [e1, e2] at this
    exact this.symm
  · intro h x hx1 hx2
    show w (-1 - x) = w (-1 - (x + d))
    have := h (-1 - x - d) (by omega) (by omega)
    have e : -1 - x - d + d = -1 - x := by omega
    have e' : -1 - (x + d) = -1 - x - d := by omega
    rw [e] at this
    rw [e']
    exact this.symm

theorem crit_revS {w : Int → α} {n j : Int} : Crit (revS w) n j ↔ Crit w n (-j) := by
  constructor
  · intro c d hd hdn hs; exact c d hd hdn (sq_revS.mpr hs)
  · intro c d hd hdn hs; exact c d hd hdn (sq_revS.mp hs)

theorem agree_revS {w z : Int → α} {a b : Int} :
    AgreeOn (revS w) (revS z) a b ↔ AgreeOn w z (-b) (-a) := by
  constructor
  · intro h y hy1 hy2
    have := h (-1 - y) (by omega) (by omega)
    simp only [revS] at this
    have e : -1 - (-1 - y) = y := by omega
    rw [e] at this
    exact this
  · intro h x hx1 hx2
    exact h (-1 - x) (by omega) (by omega)

/-- Repeat the block `[c, c + p)` of `w` with period `p`. -/
def rep (w : Int → α) (c p : Int) : Int → α := fun x => w (c + (x - c) % p)

theorem rep_per (w : Int → α) (c p : Int) : Per (rep w c p) p := by
  intro x
  show w (c + (x + p - c) % p) = w (c + (x - c) % p)
  have e : x + p - c = (x - c) + p := by omega
  rw [e, Int.add_emod_right]

theorem rep_agree (w : Int → α) (c p : Int) : AgreeOn w (rep w c p) c (c + p) := by
  intro x hx1 hx2
  show w x = w (c + (x - c) % p)
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact congrArg w (by omega)

/-- With a square of size `p` at `c`, the repetition agrees with `w` on both halves. -/
theorem rep_agree_sq {w : Int → α} {c p : Int} (sq : Sq w c p) :
    AgreeOn w (rep w c p) (c - p) (c + p) := by
  intro x hx1 hx2
  by_cases h : c ≤ x
  · exact rep_agree w c p x h hx2
  · have h1 := sq x hx1 (by omega)
    have h2 := rep_agree w c p (x + p) (by omega) (by omega)
    have h3 := rep_per w c p x
    rw [h1, h2, h3]

/-- If `p` is the least size of a square at `c`, then `c` is critical in the repetition. -/
theorem rep_crit {w : Int → α} {c p : Int} (sq : Sq w c p)
    (least : ∀ d, 0 < d → d < p → ¬ Sq w c d) : Crit (rep w c p) p c := by
  intro d hd hdp hs
  apply least d hd hdp
  intro x hx1 hx2
  have a1 := rep_agree_sq sq x (by omega) (by omega)
  have a2 := rep_agree_sq sq (x + d) (by omega) (by omega)
  rw [a1, a2]
  exact hs x hx1 hx2

/-- `exists_inner_crit` at an arbitrary critical cut `j0`. -/
theorem exists_next_crit (Z : Int → Nat) {p j0 : Int} (hp : 1 < p) (per : Per Z p)
    (c0 : Crit Z p j0) :
    ∃ j, j0 < j ∧ j < j0 + p ∧ Crit Z p j ∧
      ∀ s, j0 < s → s ≤ j → ∀ k, j0 ≤ k → k < s →
        ¬ ∀ e, 0 ≤ e → e < j0 + p - s → Z (k + e) = Z (s + e) := by
  have c0' : Crit (shiftS Z j0) p 0 := crit_shiftS.mpr (by simpa using c0)
  obtain ⟨j, hj0, hjp, cj, uq⟩ := exists_inner_crit (shiftS Z j0) hp (per.shiftS j0) c0'
  refine ⟨j + j0, by omega, by omega, crit_shiftS.mp cj, ?_⟩
  intro s hs1 hs2 k hk1 hk2 occ
  refine uq (s - j0) (by omega) (by omega) (k - j0) (by omega) (by omega) ?_
  intro e he0 he
  show Z (k - j0 + e + j0) = Z (s - j0 + e + j0)
  exact (zcongr (by omega)).trans ((occ e he0 (by omega)).trans (zcongr (by omega)))

end Words

/-!
# A row of cuts with bounded local period

Let `w` have a least square of size `p` at the cut `c`, and a square of size at
most `p` at every cut of an interval `[lo, hi]` around `c`.  Let `Z` repeat the
block `[c, c + p)` with period `p`.  Then around every cut of the interval that
is critical for `Z`, the sequence `w` agrees with `Z` on `[j - p, j + p)`.
-/

namespace Words

/-- One step to the right, from a critical cut `j0` where agreement is known to
a critical cut `s` not beyond the range where the suffix from `s` is unique. -/
theorem step_right {w Z : Int → Nat} {p j0 s : Int} (per : Per Z p)
    (c0 : Crit Z p j0) (cs : Crit Z p s) (ag : AgreeOn w Z (j0 - p) (j0 + p))
    (hs1 : j0 < s) (hs2 : s ≤ j0 + p)
    (uniq : 1 < p → ∀ k, j0 ≤ k → k < s →
      ¬ ∀ e, 0 ≤ e → e < j0 + p - s → Z (k + e) = Z (s + e))
    (sqs : ∃ d, 0 < d ∧ d ≤ p ∧ Sq w s d) : AgreeOn w Z (s - p) (s + p) := by
  obtain ⟨d, hd0, hdp, sq⟩ := sqs
  have hdp' : d = p := by
    apply Classical.byContradiction
    intro hne
    have hlt : d < p := by omega
    have p1 : 1 < p := by omega
    by_cases h1 : s + d ≤ j0 + p
    · -- the square lies in the known region
      apply cs d hd0 hlt
      intro x hx1 hx2
      have a1 := ag x (by omega) (by omega)
      have a2 := ag (x + d) (by omega) (by omega)
      rw [← a1, ← a2]
      exact sq x hx1 hx2
    · by_cases h2 : s - j0 ≤ d
      · -- the square contains the lap at `j0`
        have hB : Border Z j0 p (p - d) := by
          intro i hi0 hi
          have a1 := ag (j0 + i) (by omega) (by omega)
          have a2 := ag (j0 + i + d) (by omega) (by omega)
          have := sq (j0 + i) (by omega) (by omega)
          exact a1.symm.trans (this.trans (a2.trans (zcongr (by omega))))
        exact c0 (p - d) (by omega) (by omega) ((border_iff_sq per j0 (p - d)).mp hB)
      · -- the suffix from `s` would occur again at `s - d`
        refine uniq p1 (s - d) (by omega) (by omega) ?_
        intro e he0 he
        have a1 := ag (s - d + e) (by omega) (by omega)
        have a2 := ag (s + e) (by omega) (by omega)
        have := sq (s - d + e) (by omega) (by omega)
        exact a1.symm.trans (this.trans ((zcongr (by omega)).trans a2))
  rw [hdp'] at sq
  intro y hy1 hy2
  by_cases hy : y < s
  · exact ag y (by omega) (by omega)
  · have a1 := ag (y - p) (by omega) (by omega)
    have := sq (y - p) (by omega) (by omega)
    have e : y - p + p = y := by omega
    rw [e] at this
    exact this.symm.trans (a1.trans (per.sub y))

/-- The last critical cut before `j`. -/
theorem last_crit {Z : Int → Nat} {p j : Int} :
    ∀ m : Nat, ∀ j0, j0 < j → j - j0 ≤ m → Crit Z p j0 →
      ∃ j1, j0 ≤ j1 ∧ j1 < j ∧ Crit Z p j1 ∧ ∀ t, j1 < t → t < j → ¬ Crit Z p t := by
  intro m
  induction m with
  | zero => intro j0 h1 h2 _; omega
  | succ m ih =>
    intro j0 h1 h2 c0
    by_cases h : ∃ t, j0 < t ∧ t < j ∧ Crit Z p t
    · obtain ⟨t, ht1, ht2, ct⟩ := h
      obtain ⟨j1, a1, a2, a3, a4⟩ := ih t ht2 (by omega) ct
      exact ⟨j1, by omega, a2, a3, a4⟩
    · exact ⟨j0, by omega, h1, c0, fun t ht1 ht2 ct => h ⟨t, ht1, ht2, ct⟩⟩

/-- Propagation to the right of `c`. -/
theorem row_right {w Z : Int → Nat} {p c hi : Int} (hp : 0 < p) (per : Per Z p)
    (cc : Crit Z p c) (agc : AgreeOn w Z (c - p) (c + p))
    (loc : ∀ s, c < s → s ≤ hi → ∃ d, 0 < d ∧ d ≤ p ∧ Sq w s d) :
    ∀ n : Nat, ∀ j, c ≤ j → j ≤ hi → j - c ≤ n → Crit Z p j →
      AgreeOn w Z (j - p) (j + p) := by
  intro n
  induction n with
  | zero =>
    intro j h1 _ h3 _
    have : j = c := by omega
    rw [this]; exact agc
  | succ n ih =>
    intro j h1 h2 h3 cj
    by_cases hjc : j = c
    · rw [hjc]; exact agc
    have hcj : c < j := by omega
    obtain ⟨j1, b1, b2, cj1, none⟩ := last_crit (j := j) (j - c).toNat c hcj (by omega) cc
    have ag1 := ih j1 b1 (by omega) (by omega) cj1
    by_cases p1 : 1 < p
    · obtain ⟨js, e1, e2, cjs, uq⟩ := exists_next_crit Z p1 per cj1
      have hle : j ≤ js := by
        apply Classical.byContradiction
        intro h
        exact none js e1 (by omega) cjs
      exact step_right per cj1 cj ag1 b2 (by omega) (fun _ => uq j b2 hle)
        (loc j (by omega) h2)
    · have hle : j ≤ j1 + 1 := by
        apply Classical.byContradiction
        intro h
        exact none (j1 + 1) (by omega) (by omega) (by intro d hd hdp; omega)
      exact step_right per cj1 cj ag1 b2 (by omega) (fun h => absurd h p1)
        (loc j (by omega) h2)

/-- Propagation of bounds on local periods. -/
theorem row {w : Int → Nat} {c p lo hi : Int} (hp : 0 < p) (hlo : lo ≤ c) (hhi : c ≤ hi)
    (sq : Sq w c p) (least : ∀ d, 0 < d → d < p → ¬ Sq w c d)
    (loc : ∀ s, lo ≤ s → s ≤ hi → ∃ d, 0 < d ∧ d ≤ p ∧ Sq w s d) :
    ∀ j, lo ≤ j → j ≤ hi → Crit (rep w c p) p j →
      AgreeOn w (rep w c p) (j - p) (j + p) := by
  intro j hj1 hj2 cj
  have per := rep_per w c p
  have cc := rep_crit sq least
  have agc := rep_agree_sq sq
  by_cases hjc : c ≤ j
  · exact row_right hp per cc agc (fun s hs1 hs2 => loc s (by omega) hs2)
      (j - c).toNat j hjc hj2 (by omega) cj
  · -- to the left of `c`: reverse both sequences
    have cc' : Crit (revS (rep w c p)) p (-c) := crit_revS.mpr (by simpa using cc)
    have agc' : AgreeOn (revS w) (revS (rep w c p)) (-c - p) (-c + p) := by
      apply agree_revS.mpr
      have e1 : -(-c + p) = c - p := by omega
      have e2 : -(-c - p) = c + p := by omega
      rw [e1, e2]; exact agc
    have loc' : ∀ s, -c < s → s ≤ -lo → ∃ d, 0 < d ∧ d ≤ p ∧ Sq (revS w) s d := by
      intro s hs1 hs2
      obtain ⟨d, hd0, hdp, hsq⟩ := loc (-s) (by omega) (by omega)
      exact ⟨d, hd0, hdp, sq_revS.mpr hsq⟩
    have cj' : Crit (revS (rep w c p)) p (-j) := crit_revS.mpr (by simpa using cj)
    have r := row_right hp per.revS cc' agc' loc' (-j - -c).toNat (-j) (by omega) (by omega)
      (by omega) cj'
    have r' := agree_revS.mp r
    have e1 : -(-j + p) = j - p := by omega
    have e2 : -(-j - p) = j + p := by omega
    rw [e1, e2] at r'
    exact r'

end Words
