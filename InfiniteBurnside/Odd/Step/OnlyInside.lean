import InfiniteBurnside.Odd.Step.NoLeft

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# docs/odd.md, (6.7), the part about the chain

`Lf X` stands for "X is a left line". Two facts about left lines are used: `u` has nearly the price of `b` on them (`start`), and the end `c` of a turn
about another wide line does not lie far from `b` on the side of `a` (`next`). Then no left line is turned, in a chain of any length.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h s M N : Int} {I Z' : Type} {F : Views L f I Z'} {X Y T : I} {a b c t u x y z : Z'}

/-- On `X` the point `c` lies at most `M` from `b`, or not on the side of `a`. -/
def Kept (F : Views L f I Z') (M : Int) (a b : Z') (X : I) (c : Z') : Prop :=
  (F.p X a < F.p X b → F.p X b ≤ F.p X c + M) ∧ (F.p X b < F.p X a → F.p X c ≤ F.p X b + M)

theorem Kept.eq (k : F.Kept M a b X c) (e : F.p X c = F.p X x) : F.Kept M a b X x := by unfold Kept at *; omega

theorem Kept.not_turned (k : F.Kept M a b X c) (le : M ≤ h) (q : F.Turn h a b X c t) : False := by
  have ord := q.order
  have far := q.longStart
  unfold Kept at k
  unfold dst at far
  omega

/-- How a point of the chain was reached: every left line keeps it near `b`, at most `2 L`, or `4 L` behind a turn about a narrow line. -/
inductive Reached (F : Views L f I Z') (h s : Int) (Lf : I → Prop) (a b : Z') : Z' → Prop where
  | near {c} : (∀ X, ¬ F.Pinned X a b → Lf X → F.Kept (2 * L) a b X c) → Reached F h s Lf a b c
  | narrow {T x y c} : dst (F.r T a) (F.r T b) ≤ s → F.Pulse h a b T x y → F.Equal a b y c →
      (∀ X, ¬ F.Pinned X a b → Lf X → F.Kept (4 * L) a b X c) → Reached F h s Lf a b c

theorem Reached.kept {Lf : I → Prop} (L0 : 0 ≤ L) (r : F.Reached h s Lf a b c) (v : ¬ F.Pinned X a b) (l : Lf X) : F.Kept (4 * L) a b X c := by
  cases r with
  | near k => have := k X v l; unfold Kept at *; omega
  | narrow _ _ _ k => exact k X v l

theorem Reached.on (hh : Roomy L f h) (sf : s < f) (s2 : s ≤ 2 * L + 1) {Lf : I → Prop}
    (next : ∀ X Y c, ¬ F.Pinned X a b → Lf X → ¬ Lf Y → s < dst (F.r Y a) (F.r Y b) → F.Spent h a b Y c → F.Kept (2 * L) a b X c)
    {i : Nat} (q : F.Sequence h a b c z i) (r : F.Reached h s Lf a b c) : F.Reached h s Lf a b z := by
  have L0 := hh.fit.pos
  have four : 4 * L ≤ h := by have := hh.five; omega
  induction q with
  | done e =>
    cases r with
    | near k => exact .near fun X v l => (k X v l).eq (e X v)
    | narrow n p e' k => exact .narrow n p (e'.trans e) fun X v l => (k X v l).eq (e X v)
  | @step c x y _ Y _ e p _ ih =>
    have free : ¬ Lf Y := fun l => ((r.kept L0 p.live l).eq (e Y p.live)).not_turned four p.turn
    apply ih
    by_cases n : dst (F.r Y a) (F.r Y b) ≤ s
    · cases r with
      | narrow n' p' e' _ => exact (two_short hh.fit p' p (e'.trans e) (Int.lt_of_le_of_lt n' sf) (Int.lt_of_le_of_lt n sf)).elim
      | near k =>
        refine .narrow n p (fun _ _ => rfl) fun X v l => ?_
        have ne : Y ≠ X := by rintro rfl; exact free l
        have move := (p.turn.drift_of hh (by omega) ne (live v)).2.2
        have at' := (k X v l).eq (e X v)
        unfold Kept at *
        unfold dst at move
        omega
    · exact .near fun X v l => next X Y y v l free (by omega) (p.spent (fun _ _ => rfl))

/-- **No left line is turned.** -/
theorem Sequence.no_left (hh : Roomy L f h) (sf : s < f) (s2 : s ≤ 2 * L + 1) {Lf : I → Prop}
    (start : ∀ X, ¬ F.Pinned X a b → Lf X → F.Kept (2 * L) a b X u)
    (next : ∀ X Y c, ¬ F.Pinned X a b → Lf X → ¬ Lf Y → s < dst (F.r Y a) (F.r Y b) → F.Spent h a b Y c → F.Kept (2 * L) a b X c)
    {i : Nat} (q : F.Sequence h a b u c i) (p : F.Pulse h a b X c t) : ¬ Lf X := fun l =>
  ((Reached.on hh sf s2 next q (.near start)).kept hh.fit.pos p.live l).not_turned (by have := hh.five; have := hh.fit.pos; omega) p.turn

theorem Sequence.snoc {i : Nat} (q : F.Sequence h a b u c i) (e : F.Equal a b c x) (p : F.Pulse h a b X x y) (k : F.Equal a b y z) :
    F.Sequence h a b u z (i + 1) := by
  induction q with
  | done e' => exact .step (e'.trans e) p (.done k)
  | step e' p' _ ih => exact .step e' p' (ih e)

theorem Sequence.absorb {i : Nat} (q : F.Sequence h a b u c i) (e : F.Equal a b c x) : F.Sequence h a b u x i := by
  induction q with
  | done e' => exact .done (e'.trans e)
  | step e' p' _ ih => exact .step e' p' (ih e)

/-- The chain from the other side. -/
theorem Sequence.flip {i : Nat} (q : F.Sequence h a b u z i) : F.Sequence h b a z u i := by
  induction q with
  | done e => exact .done e.swap
  | step e p _ ih => exact ih.snoc (fun _ _ => rfl) p.flip e.swap

/-- A chain in which every line has the property `Q`. -/
inductive ChainOf (F : Views L f I Z') (h : Int) (Q : I → Prop) (a b : Z') : Z' → Z' → Nat → Prop where
  | done {u v} : F.Equal a b u v → ChainOf F h Q a b u v 0
  | step {u x y z X k} : Q X → F.Equal a b u x → F.Pulse h a b X x y → ChainOf F h Q a b y z k → ChainOf F h Q a b u z (k + 1)

private theorem Sequence.all_from {Q : I → Prop} {i : Nat} (q : F.Sequence h a b c z i) :
    (∀ X x y j k, F.Sequence h a b u x j → F.Pulse h a b X x y → F.Sequence h a b y z k → Q X) →
    ∀ j, F.Sequence h a b u c j → F.ChainOf h Q a b c z i := by
  induction q with
  | done e => exact fun _ _ _ => .done e
  | @step c x y _ Y _ e p rest ih =>
    intro each j before
    exact .step (each Y x y _ _ (before.absorb e) p rest) e p (ih each _ (before.snoc e p (fun _ _ => rfl)))

/-- If a property holds for each line at its place in the chain, it holds along the chain. -/
theorem Sequence.all {Q : I → Prop} {i : Nat} (q : F.Sequence h a b u z i)
    (each : ∀ X x y j k, F.Sequence h a b u x j → F.Pulse h a b X x y → F.Sequence h a b y z k → Q X) : F.ChainOf h Q a b u z i :=
  q.all_from each 0 (.done (fun _ _ => rfl))

/-- **Only lines from inside are turned**, if the two facts hold from both sides. -/
theorem Sequence.only_inside (hh : Roomy L f h) (sf : s < f) (s2 : s ≤ 2 * L + 1) {Lf Rt : I → Prop}
    (startL : ∀ X, ¬ F.Pinned X a b → Lf X → F.Kept (2 * L) a b X u)
    (nextL : ∀ X Y c, ¬ F.Pinned X a b → Lf X → ¬ Lf Y → s < dst (F.r Y a) (F.r Y b) → F.Spent h a b Y c → F.Kept (2 * L) a b X c)
    (startR : ∀ X, ¬ F.Pinned X b a → Rt X → F.Kept (2 * L) b a X z)
    (nextR : ∀ X Y c, ¬ F.Pinned X b a → Rt X → ¬ Rt Y → s < dst (F.r Y b) (F.r Y a) → F.Spent h b a Y c → F.Kept (2 * L) b a X c)
    {i : Nat} (q : F.Sequence h a b u z i) : F.ChainOf h (fun X => ¬ Lf X ∧ ¬ Rt X) a b u z i :=
  q.all fun _ _ _ _ _ before p behind => ⟨before.no_left hh sf s2 startL nextL p, behind.flip.no_left hh sf s2 startR nextR p.flip⟩

end Views
end Reading
