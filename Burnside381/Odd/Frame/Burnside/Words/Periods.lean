set_option autoImplicit false

/-!
# Periodic sequences, squares at a cut, critical cuts

A two-sided sequence is a function `w : Int → α`.  Positions are cuts: the
letter `w x` lies between the cuts `x` and `x + 1`, and `[a, b)` is the block of
letters `a, …, b - 1`.

This is the language of the critical cut lemma.  A cut of an `n`-periodic sequence is
critical when no square shorter than `n` is centred there.  That is the same as
saying that the lap of `n` letters starting at the cut has no border.
-/

namespace Words

variable {α : Type}

/-- `w` has period `n`. -/
def Per (w : Int → α) (n : Int) : Prop := ∀ i, w (i + n) = w i

/-- A square of size `d` at the cut `j`: the blocks `[j - d, j)` and `[j, j + d)` agree. -/
def Sq (w : Int → α) (j d : Int) : Prop := ∀ x, j - d ≤ x → x < j → w x = w (x + d)

/-- No square shorter than `n` at the cut `j`. -/
def Crit (w : Int → α) (n j : Int) : Prop := ∀ d, 0 < d → d < n → ¬ Sq w j d

/-- `n` is the least period of `w`. -/
def Least (w : Int → α) (n : Int) : Prop :=
  Per w n ∧ 0 < n ∧ ∀ m, 0 < m → m < n → ¬ Per w m

/-- The block `[j, j + n)` has a border of length `d`. -/
def Border (w : Int → α) (j n d : Int) : Prop :=
  ∀ i, 0 ≤ i → i < d → w (j + i) = w (j + n - d + i)

/-- The block `[j, j + n)` has no border. -/
def Unbordered (w : Int → α) (j n : Int) : Prop := ∀ d, 0 < d → d < n → ¬ Border w j n d

/-- `w` and `z` agree on `[a, b)`. -/
def AgreeOn (w z : Int → α) (a b : Int) : Prop := ∀ x, a ≤ x → x < b → w x = z x

/-- `w` has period `p` inside `[a, b)`. -/
def PerOn (w : Int → α) (p a b : Int) : Prop := ∀ x, a ≤ x → x + p < b → w x = w (x + p)

theorem Per.add_nat {w : Int → α} {n : Int} (h : Per w n) (i : Int) :
    ∀ k : Nat, w (i + (k : Int) * n) = w i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have c : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have e : i + ((k + 1 : Nat) : Int) * n = (i + (k : Int) * n) + n := by
      rw [c, Int.add_mul, Int.one_mul, Int.add_assoc]
    rw [e, h, ih]

theorem Per.sub_nat {w : Int → α} {n : Int} (h : Per w n) (i : Int) (k : Nat) :
    w (i - (k : Int) * n) = w i := by
  have := h.add_nat (i - (k : Int) * n) k
  rw [Int.sub_add_cancel] at this
  exact this.symm

/-- A period may be applied any whole number of times, in either direction. -/
theorem Per.add_mul {w : Int → α} {n : Int} (h : Per w n) (i k : Int) :
    w (i + k * n) = w i := by
  by_cases hk : 0 ≤ k
  · have := h.add_nat i k.toNat
    rw [Int.toNat_of_nonneg hk] at this
    exact this
  · have hk' : 0 ≤ -k := by omega
    have := h.sub_nat i (-k).toNat
    rw [Int.toNat_of_nonneg hk'] at this
    have e : i - -k * n = i + k * n := by
      rw [Int.neg_mul]; omega
    rw [e] at this
    exact this

theorem Per.sub {w : Int → α} {n : Int} (h : Per w n) (i : Int) : w (i - n) = w i := by
  have := h (i - n)
  rw [Int.sub_add_cancel] at this
  exact this.symm

/-- A period is a square at every cut. -/
theorem Per.sq {w : Int → α} {n : Int} (h : Per w n) (j : Int) : Sq w j n := by
  intro x _ _
  exact (h x).symm

/-- A critical cut forces `n` to be the least period. -/
theorem Crit.least {w : Int → α} {n j : Int} (c : Crit w n j) (h : Per w n) (hn : 0 < n) :
    Least w n := by
  refine ⟨h, hn, ?_⟩
  intro m hm hmn hper
  exact c m hm hmn (hper.sq j)

theorem Crit.unshift {w : Int → α} {n j : Int} (c : Crit w n j) (h : Per w n) :
    Crit w n (j - n) := by
  intro d hd hdn hsq
  apply c d hd hdn
  intro x hx1 hx2
  have := hsq (x - n) (by omega) (by omega)
  have e : x - n + d = (x + d) - n := by omega
  rw [e, h.sub, h.sub] at this
  exact this

/-- In an `n`-periodic sequence a border of the lap at `j` is a square at `j`. -/
theorem border_iff_sq {w : Int → α} {n : Int} (h : Per w n) (j d : Int) :
    Border w j n d ↔ Sq w j d := by
  constructor
  · intro b x hx1 hx2
    have := b (x - (j - d)) (by omega) (by omega)
    have e1 : j + (x - (j - d)) = x + d := by omega
    have e2 : j + n - d + (x - (j - d)) = x + n := by omega
    rw [e1, e2, h] at this
    exact this.symm
  · intro s i hi1 hi2
    have := s (j - d + i) (by omega) (by omega)
    have e1 : j - d + i + d = j + i := by omega
    have e2 : j + n - d + i = (j - d + i) + n := by omega
    rw [e1] at this
    rw [e2, h]
    exact this.symm

/-- The lap at a cut has no border exactly when the cut is critical. -/
theorem unbordered_iff_crit {w : Int → α} {n : Int} (h : Per w n) (j : Int) :
    Unbordered w j n ↔ Crit w n j := by
  constructor
  · intro u d hd hdn hs
    exact u d hd hdn ((border_iff_sq h j d).mpr hs)
  · intro c d hd hdn hb
    exact c d hd hdn ((border_iff_sq h j d).mp hb)

/-- The period bound.  A sequence of period `n` that has period `p` inside a
block of at least `n + p` letters has period `p` everywhere. -/
theorem Per.of_perOn {w : Int → α} {n p a b : Int} (h : Per w n) (hn : 0 < n)
    (hp : PerOn w p a b) (hlen : n + p ≤ b - a) : Per w p := by
  intro x
  -- move `x` into `[a, a + n)` by whole periods
  have hr0 : 0 ≤ (x - a) % n := Int.emod_nonneg _ (by omega)
  have hr1 : (x - a) % n < n := Int.emod_lt_of_pos _ hn
  have hx : x = (a + (x - a) % n) + ((x - a) / n) * n := by
    have h1 := Int.emod_add_mul_ediv (x - a) n
    have h2 : n * ((x - a) / n) = (x - a) / n * n := Int.mul_comm _ _
    omega
  have e1 : w x = w (a + (x - a) % n) := by
    have := h.add_mul (a + (x - a) % n) ((x - a) / n)
    rw [← hx] at this
    exact this
  have e2 : w (x + p) = w (a + (x - a) % n + p) := by
    have := h.add_mul (a + (x - a) % n + p) ((x - a) / n)
    have e : a + (x - a) % n + p + (x - a) / n * n = x + p := by omega
    rw [e] at this
    exact this
  rw [e1, e2]
  exact (hp (a + (x - a) % n) (by omega) (by omega)).symm

end Words
