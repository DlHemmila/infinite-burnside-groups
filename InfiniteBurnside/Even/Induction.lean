import InfiniteBurnside.Even.Start
import InfiniteBurnside.Even.Step
import InfiniteBurnside.Even.Stabilizer
/-!
Glue the quotient construction to the word quotient. The induction has two inputs,
collected in `Propagation` below: finite subgroups and axes at every stage.
They are proved in `Closure` and `AxesAfter`.
-/
namespace EB
open EvenBurnside.Limit
variable {n : ℕ}

open EPaths EPaths.Free in
theorem Base.noFinite {K : Subgroup EPaths.Free.FG} (h : Finite K)
    {x : EPaths.Free.FG} (mem : x ∈ K) : x = 1 := by
    by_contra ne
    obtain ⟨a,v,nv,r,move⟩ := Base.cyclicWord x ne
    have normal (j) : (a⁻¹ * (gpow x j * a)).val.length = j*v.length := by
      rw [gp_swap move,EPaths.inv_mul_left,← S.ev_wpow,fixed (r.powers nv j),length_wpow]
    have sz : 0 < v.length := by simp [List.length_pos_iff,nv]
    let f : ℕ → K := fun j => ⟨gpow x j,by rw [gpow_eq]; exact K.pow_mem mem j⟩
    have inj : Function.Injective f := by
      intro i j e
      have same : gpow x i = gpow x j := congrArg Subtype.val e
      have low := normal i
      rw [same,normal] at low
      exact (Nat.eq_of_mul_eq_mul_right sz low).symm
    letI : Finite ℕ := Finite.of_injective f inj
    exact not_finite ℕ

theorem Base.inputs (n : ℕ) : FiniteInput EPaths.Free.FG n where
  orbit := by
    intro K h t w e j
    have a := e 0 (by decide)
    simp only [pow_zero, inv_one, _root_.one_mul, _root_.mul_one] at a
    rw [Base.noFinite h a]
    simp
  model := by
    intro K h t _
    refine ⟨1,one_pow _,?_⟩
    intro k m
    rw [Base.noFinite h m]
    simp

structure Stage (n : ℕ) where
  space : Space
  rules : Rules space.S n
  axes : Axes space.S n
  inputs : FiniteInput space.G n

def initial (n : ℕ) : Stage n :=
  ⟨Base.space, Base.rules n, Base.axes n, Base.inputs n⟩

namespace Stage
variable (A : Stage n) (hn : 239 < n)

def rank : Rank n := A.space.rank A.rules A.axes

/-- No new path rules are supplied by the induction hypothesis on groups. -/
theorem rulesAfter (F : FiniteInput (QQ A.rules hn) n) :
    Rules (newS A.rules hn) n where
  exch := exch_new A.rules hn
  cut := fun z _ hF _ _ _ _ _ hm h hj => cut_new A.rules hn z hF hm h hj
  six := F.six
  pow := F.pow

noncomputable def after (F : FiniteInput (QQ A.rules hn) n)
    (X : Axes (newS A.rules hn) n) : Stage n :=
  ⟨A.space.fill A.rules hn,A.rulesAfter hn F,X,F⟩

theorem transition (F : FiniteInput (QQ A.rules hn) n) (X : Axes (newS A.rules hn) n) :
    Step A.rank (A.after hn F X).rank :=
  A.space.passage A.rules hn A.axes (A.rulesAfter hn F) X

end Stage

/-- The stages that the induction reaches. Each next group is fixed by the one before,
so no choices of the next group or path system are parameters. -/
inductive Reach (hn : 239 < n) : Stage n → Prop where
  | start : Reach hn (initial n)
  | add {A : Stage n} (h : Reach hn A) (F : FiniteInput (QQ A.rules hn) n)
        (X : Axes (newS A.rules hn) n) : Reach hn (A.after hn F X)

structure Propagation (hn : 239 < n) : Prop where
  finite : ∀ A : Stage n, Reach hn A → FiniteInput (QQ A.rules hn) n
  axes : ∀ A : Stage n, Reach hn A → Axes (newS A.rules hn) n

namespace Propagation
variable {hn : 239 < n} (p : Propagation hn)

noncomputable def next (A : {s // Reach hn s}) : {s // Reach hn s} :=
  ⟨_,.add A.property (p.finite _ A.property) (p.axes _ A.property)⟩

noncomputable def seq : ℕ → {s // Reach hn s}
  | 0 => ⟨initial n,.start⟩
  | i+1 => p.next (seq i)

noncomputable def tower : Tower n where
  atRank j := (p.seq j).val.rank
  base := Base.startup n
  step j := (p.seq j).val.transition hn (p.finite _ (p.seq j).property) (p.axes _ (p.seq j).property)

include p in
theorem infinite : Infinite (EOdd.Burnside n) :=
  Infinite.of_injective (fun i => EOdd.classOf n (EvenBurnside.Limit.ray i)) (fun i j => p.tower.injective i j)

end Propagation

end EB
