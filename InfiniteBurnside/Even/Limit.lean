import InfiniteBurnside.Even.GeneratorCollars
import InfiniteBurnside.Even.Quotient
/-!
Direct-limit argument for arbitrary exponents. The assumptions concern individual
stages and consecutive stages, never the word problem of the limit.
EOdd.Burnside is the quotient of words on two signed generators by the
least congruence with free cancellation and the indicated power law.
Its definition and universal property are independent of parity.
-/
set_option autoImplicit false
namespace EvenBurnside.Limit
open EOdd

/-- On the free tree each positive letter is one edge. -/
def syllable (i : Nat) : Word := [(EWords.tm i,true)]

def ray : Nat → Word
  | 0 => []
  | i+1 => ray i ++ syllable i

def segment (i : Nat) : Nat → Word
  | 0 => []
  | k+1 => segment i k ++ syllable (i+k)

theorem splitRay (i k : Nat) : ray (i+k) = ray i ++ segment i k := by
  induction k with
  | zero => simp [segment]
  | succ k ih => rw [Nat.add_succ,ray,segment,ih,List.append_assoc]

/-- Repetition is read on labels of successive directed edges. -/
structure Repeat (i k : Nat) where
  offset : Nat
  period : Nat
  large : 0 < period
  room : offset + 3*period ≤ k
  same : ∀ j, j < 2*period →
    EWords.tm (i+offset+j) = EWords.tm (i+offset+j+period)

theorem Repeat.impossible {i k : Nat} (r : Repeat i k) : False := by
  apply EWords.tm_no_cube r.large (i+r.offset)
  exact r.same

/-- The only fact needed from an axis is one comparison. Distances start
at the first departure, and are measured in symbols. A block of r-period
starting at offset k ends at offset k+15r. The first fork alternative
only occurs at or before the first departure. -/
structure Escape (has : Nat → Prop) where
  lap : Nat
  positive : 0 < lap
  later : Nat
  delay : 31*lap ≤ later
  fork : ∀ k, k + 15*lap ≤ later →
    k = 0 ∨ (k + 15*lap + 15*lap ≤ later → has lap)

theorem Escape.visible {has : Nat → Prop} (x : Escape has) : has x.lap := by
  have := x.delay
  have := x.positive
  exact ((x.fork 1 (by omega)).resolve_left (by decide)) (by omega)

/-- Current means a line filled at this step. A triple is 45 laps
on one such line. The two fork consequences are used for a product
triangle and for two translates of a ray. -/
structure Rank (N : Nat) where
  eqn : Word → Word → Prop
  group : Congruence eqn
  len : Word → Nat
  vanish : ∀ w, eqn w [] → len w = 0
  block : Word → Nat → Prop
  fit : ∀ w r, block w r → 0 < r ∧ 15*r ≤ len w
  triple : Word → Nat → Prop
  contains : ∀ w r, triple w r → block w r
  product : ∀ u v r, triple (u++v) r → block u r ∨ block v r
  /-- If the indicated power survives, the element has infinite order and
      translates a line. Use the two departure cuts for its 31st power. -/
  axis : ∀ w, ¬eqn (copies w N) [] → Nonempty (Escape (block (copies w 31)))

variable {N : Nat}

def Rank.Clean (g : Rank N) (w : Word) := ∀ r, ¬ g.block w r
def Rank.Short (g : Rank N) (w : Word) := ∀ r, ¬ g.triple w r

theorem Rank.Clean.short {g : Rank N} {w : Word} (h : g.Clean w) : g.Short w :=
  fun r k => h r (g.contains w r k)

structure Step (g h : Rank N) : Prop where
  quotient : ∀ u v, g.eqn u v → h.eqn u v
  /-- A nonempty block-free path can be compressed to a single corner.
      We need only monotonicity and preservation of nonemptiness. -/
  shrink : ∀ w, g.Short w → h.len w ≤ g.len w
  alive : ∀ w, g.Clean w → 0 < g.len w → 0 < h.len w
  lower : ∀ w, g.Short w → ∀ r, h.block w r → ∃ t, g.block w t ∧ 8*t < r

structure Tree (g : Rank N) : Prop where
  unit : g.Clean []
  letter : ∀ a, g.Clean [a]
  long : ∀ i k, 0 < k → 0 < g.len (segment i k)
  periodic : ∀ i k r, g.block (segment i k) r → Nonempty (Repeat i k)

structure Tower (N : Nat) where
  atRank : Nat → Rank N
  base : Tree (atRank 0)
  step : ∀ j, Step (atRank j) (atRank (j+1))

namespace Tower
variable (t : Tower N)

theorem keep {w : Word} {i : Nat} (h : (t.atRank i).Clean w) :
    ∀ k, (t.atRank (i+k)).Clean w ∧ (0 < (t.atRank i).len w → 0 < (t.atRank (i+k)).len w) := by
  intro k
  induction k with
  | zero => exact ⟨h,id⟩
  | succ k ih =>
    rw [Nat.add_succ]
    refine ⟨?_,fun p => (t.step _).alive _ ih.1 (ih.2 p)⟩
    intro r m
    obtain ⟨s,b,_⟩ := (t.step _).lower _ ih.1.short r m
    exact ih.1 s b

theorem eventually {w : Word} {i : Nat} (short : ∀ k, (t.atRank (i+k)).Short w) :
    ∃ n, ∀ j, n ≤ j → (t.atRank j).Clean w := by
  let size := (t.atRank i).len w
  have length : ∀ k, (t.atRank (i+k)).len w ≤ size := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [Nat.add_succ]
      exact Nat.le_trans ((t.step _).shrink _ (short k)) ih
  have pow : ∀ k, k < 15 * 8^k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have clean : (t.atRank (i+size)).Clean w := by
    apply Collar.stable (fun k r => (t.atRank (i+k)).block w r) size
    · intro j r h
      have f := ((t.atRank _).fit _ _ h).2
      exact Nat.le_trans f (length j)
    · exact fun j r h => ((t.atRank _).fit _ _ h).1
    · intro j r h
      rw [Nat.add_succ] at h
      exact (t.step _).lower _ (short j) _ h
    · exact pow size
  refine ⟨i+size,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (t.keep clean k).1

theorem stabilize (w : Word) : ∃ n, ∀ j, n ≤ j → (t.atRank j).Clean w := by
  induction w with
  | nil =>
    refine ⟨0,fun j _ => ?_⟩
    simpa using (t.keep t.base.unit j).1
  | cons a w ih =>
    obtain ⟨i,tail⟩ := ih
    apply t.eventually (i:=i)
    intro k r block
    have front : (t.atRank (i+k)).Clean [a] := by
      simpa using (t.keep (t.base.letter a) (i+k)).1
    exact ((t.atRank _).product [a] w r block).elim (front r) (tail (i+k) (by omega) r)

/-- No torsion assumption on the union is required. -/
theorem powerAt (w : Word) : ∃ j, (t.atRank j).eqn (copies w N) [] := by
  obtain ⟨i,clean⟩ := t.stabilize (copies w 31)
  refine ⟨i,?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨axis⟩ := (t.atRank i).axis w bad
  exact clean _ (Nat.le_refl _) _ axis.visible

def union (u v : Word) := ∃ i, (t.atRank i).eqn u v

theorem raiseTo {u v : Word} {i j : Nat} (h : (t.atRank i).eqn u v) (le : i ≤ j) :
    (t.atRank j).eqn u v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ]
    exact (t.step _).quotient _ _ (ih (by omega))

theorem combined : Congruence t.union where
  eqv := {
    refl := fun u => ⟨0,(t.atRank 0).group.eqv.refl _⟩
    symm := by
      rintro a b ⟨i,h⟩
      exact ⟨i,(t.atRank i).group.eqv.symm h⟩
    trans := by
      rintro a b c ⟨i,h⟩ ⟨j,k⟩
      exact ⟨i+j,(t.atRank _).group.eqv.trans (t.raiseTo h (by omega)) (t.raiseTo k (by omega))⟩
  }
  mul := by
    rintro a b c d ⟨i,h⟩ ⟨j,k⟩
    exact ⟨i+j,(t.atRank _).group.mul (t.raiseTo h (by omega)) (t.raiseTo k (by omega))⟩
  cancel x := ⟨0,(t.atRank 0).group.cancel x⟩

theorem detected {u v : Word} (eq : classOf N u = classOf N v) : t.union u v :=
  Burnside.equality eq t.union t.combined t.powerAt

private theorem cancel (R : Word → Word → Prop) (g : Congruence R) (u v w : Word)
    (h : R (u++v) (u++w)) : R v w := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    apply ih
    have c := g.cancel (opp a)
    have twice : opp (opp a) = a := by simp [opp]
    rw [twice] at c
    have l := g.mul c (g.eqv.refl (u++v))
    have r := g.mul c (g.eqv.refl (u++w))
    have e := g.mul (g.eqv.refl [opp a]) h
    exact g.eqv.trans (g.eqv.symm l) (g.eqv.trans e r)

theorem survives (i k : Nat) (pos : 0 < k) : ¬t.union (segment i k) [] := by
  rintro ⟨j,h⟩
  have orig : (t.atRank 0).Clean (segment i k) := by
    intro r bad
    obtain ⟨p⟩ := t.base.periodic i k r bad
    exact p.impossible
  have eq := (t.keep orig j).2 (t.base.long _ _ pos)
  rw [Nat.zero_add,(t.atRank j).vanish _ h] at eq
  exact Nat.lt_irrefl _ eq

include t in
theorem distinct {i j : Nat} (lt : i < j) :
    classOf N (ray i) ≠ classOf N (ray j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [splitRay]
  intro same
  apply t.survives i k (by omega)
  apply cancel _ t.combined (ray i)
  rw [List.append_nil]
  exact t.detected same.symm

include t in
/-- The only dependency here is the construction of a Tower. -/
theorem injective : ∀ i j : Nat,
    classOf N (ray i) = classOf N (ray j) → i = j := by
  intro i j h
  have a : ¬ i < j := fun e => t.distinct e h
  have b : ¬ j < i := fun e => t.distinct e h.symm
  omega

end Tower

theorem infiniteOfTower (t : Tower N) :
    ∃ f : Nat → EOdd.Burnside N, ∀ i j, f i = f j → i = j :=
  ⟨fun i => classOf N (ray i),t.injective⟩

end EvenBurnside.Limit
