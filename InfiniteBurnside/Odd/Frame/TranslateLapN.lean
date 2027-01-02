import InfiniteBurnside.Odd.Frame.TranslateLap
import InfiniteBurnside.Odd.Frame.TurnOrder
import InfiniteBurnside.Odd.Frame.Crossing
import InfiniteBurnside.Odd.Frame.CyclicLiftN
import InfiniteBurnside.Odd.Frame.RaisedEnd

/-!
# The transverse lap

Let `t` move a line `X`, with a small angle at `X`, and let `a` and `b` be half a turn apart on `X`. Then one of the paths `a → t a` and `b → t b` contains a lap of
`X` or of `t X` (`exceptional`). Otherwise both diagonals `t a → b` and `a → t b` show laps of `X` and of `t X`, and on the shorter one each line reads the far
point at the price of the other line. That contradicts the small angle.

One of the two lines is read from its far end, which costs five laps. With `top + 2 e` laps (36) this does not matter (`track_compare`), and there are so many if
the price of `b` is its departure. If the price of `b` is raised there may be one lap less, but then the far end loses nothing (`RaisedEnd`), and `top + e` laps
(31) are enough (`raised_compare`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} [Ungapped O]
    {X Z : Observer C} {a b e f : Point C} {p q : Int} {i j i' j' k r : Nat}

/-- On the shorter diagonal, if the far point is raised on the first line. -/
theorem raised_diagonal (six : 6 ≤ O.d) (ne : X ≠ Z) (sz : (C.ln X.1).p = (C.ln Z.1).p) (two : O.d + O.d ≤ k) (top : (Policy.safePolicy C six).top ≤ k)
    (x : Track (C.ln X.1) p k (C.pt a.1) (C.pt b.1) i j) (z : Track (C.ln Z.1) q k (C.pt a.1) (C.pt b.1) i' j')
    (short : len O (C.pt a.1) (C.pt b.1) ≤ i' + (O.e + k) * (C.ln Z.1).p + j)
    (raised : (Policy.safePolicy C six).lap X.1 b.1 ≠ raw X b) :
    (Policy.safePolicy C six).grid X.1 Z.1 = (Policy.safePolicy C six).grid X.1 b.1 ∧
      (Policy.safePolicy C six).grid Z.1 X.1 = (Policy.safePolicy C six).grid Z.1 a.1 := by
  have de : O.d = O.e + 1 := rfl
  have sK : k * (C.ln X.1).p = k * (C.ln Z.1).p := by rw [sz]
  rw [Nat.add_mul] at short
  have gap := x.room two sz (C.differ _ _ X.2 Z.2 (distinct ne)) (C.cur _ X.2) (C.cur _ Z.2) z (by have := x.len_eq; omega)
  have see := x.after (by omega) z gap
  exact ⟨near_side six ne (see.mono top), far_side six ne (by omega) x top (see.mono (by omega)) raised⟩

/-- `track_compare` for `e + (e + r)` laps with `top ≤ e + r`, if the far points are raised. Both lines are read from the side of `a` and `e`. -/
theorem raised_compare (six : 6 ≤ O.d) (h : Framed O) (ne : X ≠ Z) (sz : (C.ln X.1).p = (C.ln Z.1).p) (dr : O.d ≤ r) (two : O.d + O.d ≤ O.e + r)
    (top : (Policy.safePolicy C six).top ≤ O.e + r)
    (x : Track (C.ln X.1) p (O.e + (O.e + r)) (C.pt a.1) (C.pt b.1) i j) (z : Track (C.ln Z.1) q (O.e + (O.e + r)) (C.pt e.1) (C.pt f.1) i j)
    (xa : ¬ OneOn C X.1 (C.pt a.1) (C.pt e.1)) (xb : ¬ OneOn C X.1 (C.pt b.1) (C.pt f.1))
    (za : ¬ OneOn C Z.1 (C.pt e.1) (C.pt a.1)) (zb : ¬ OneOn C Z.1 (C.pt f.1) (C.pt b.1))
    (rb : (Policy.safePolicy C six).lap X.1 b.1 ≠ raw X b) (rf : (Policy.safePolicy C six).lap Z.1 f.1 ≠ raw Z f) :
    ((Policy.safePolicy C six).grid X.1 Z.1 = (Policy.safePolicy C six).grid X.1 b.1 ∧
      (Policy.safePolicy C six).grid Z.1 X.1 = (Policy.safePolicy C six).grid Z.1 e.1) ∨
    ((Policy.safePolicy C six).grid Z.1 X.1 = (Policy.safePolicy C six).grid Z.1 f.1 ∧
      (Policy.safePolicy C six).grid X.1 Z.1 = (Policy.safePolicy C six).grid X.1 a.1) := by
  have d0 := O.d_pos
  have wx : C.Way X.1 (C.ln X.1) := .inl rfl
  have wz : C.Way Z.1 (C.ln Z.1) := .inl rfl
  have sN : (O.e + (O.e + r)) * (C.ln X.1).p = (O.e + (O.e + r)) * (C.ln Z.1).p := by rw [sz]
  have sum := x.parallelogram dr h wx xa xb
  have := x.len_eq; have := z.len_eq
  by_cases small : len O (C.pt e.1) (C.pt b.1) ≤ i + (O.e + (O.e + r)) * (C.ln Z.1).p + j
  · obtain ⟨_, u⟩ := x.trim (k := O.e + r) h wx (by omega) xa
    obtain ⟨_, v⟩ := z.trimEnd (k := O.e + r) h wz (by omega) zb
    exact .inl (raised_diagonal six ne sz two top u v small rb)
  · obtain ⟨_, u⟩ := z.trim (k := O.e + r) h wz (by omega) za
    obtain ⟨_, v⟩ := x.trimEnd (k := O.e + r) h wx (by omega) xb
    exact .inr (raised_diagonal six ne.symm sz.symm two top u v (by omega) rf)

end Paths.Scene.Measure

namespace Paths.Scene.Measure.SpinN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1)
local notation "π" => coord r₀ d n hn
local notation "K" => Policy.safePolicy (allScene r₀) d
variable {X : Obj R} {a b t : G}
local notation "C" => allScene r₀
open Tight (dst)

include d hn in
/-- Whether a point is raised does not change under a translation. -/
theorem raised_move (l : IsLine X) (l' : IsLine (act t X))
    (h : (K).lap X (.point b) ≠ raw (⟨X, l⟩ : Observer (C)) ⟨.point b, fun h => h⟩) :
    (K).lap (act t X) (.point (t * b)) ≠ raw (⟨act t X, l'⟩ : Observer (C)) ⟨.point (t * b), fun h => h⟩ := by
  obtain ⟨u, hu⟩ := (act_moves r₀ t).ln X l
  have v := coord_move r₀ d n hn l hu (z := .point b) (fun f => by rw [← f] at l; exact l)
  change 20100 * (K).lap (act t X) (.point (t * b)) = 20100 * (K).lap X (.point b) - 20100 * u at v
  have dep := hu.dep (point_dep (⟨X, l⟩ : Observer (C)) ⟨.point b, fun h => h⟩)
  have at' := (point_dep (⟨act t X, l'⟩ : Observer (C)) ⟨.point (t * b), fun h => h⟩).unique dep
  have same : raw (⟨act t X, l'⟩ : Observer (C)) ⟨.point (t * b), fun h => h⟩ = raw (⟨X, l⟩ : Observer (C)) ⟨.point b, fun h => h⟩ - u := by
    unfold raw
    rw [at']
    have e : ∀ y, ((C).ln (act t X)).up y = ((C).ln X).up y := fun y => by unfold Line.up; rw [hu.p]
    show ((C).ln (act t X)).up _ = _
    rw [e, show ∀ x : Int, x - u * (((C).ln X).p : Int) = x + (-u) * (((C).ln X).p : Int) from fun x => by rw [Int.neg_mul]; omega, Line.up_move]
    exact Int.sub_eq_add_neg.symm
  rw [same]; omega

/-- The short transverse paths must see at least one lap of X or its translate if the endpoint projection fails to be tight. Here `a` is departed first. -/
private theorem ordered_exceptional (h : Framed O) (s : SmallAt r₀ d n hn t) (l : IsLine X)
    (nt : X ≠ act t X) (far : (π).H ≤ (π).d X (.point a) (.point b))
    (less : raw (⟨X, l⟩ : Observer (C)) ⟨.point a, fun h => h⟩ ≤ raw (⟨X, l⟩ : Observer (C)) ⟨.point b, fun h => h⟩) :
    OneOn (C) X a (t*a) ∨ OneOn (C) X b (t*b) ∨
    OneOn (C) (act t X) a (t*a) ∨ OneOn (C) (act t X) b (t*b) := by
  have neg : X ≠ act t⁻¹ X := by
    intro e
    have f := congrArg (act t) e
    rw [act_mul,mul_inv,act_one] at f
    exact nt f.symm
  have pos : (π).H = 10050*n := rfl
  by_cases xa : OneOn (C) X a (t*a)
  · exact .inl xa
  by_cases xb : OneOn (C) X b (t*b)
  · exact .inr (.inl xb)
  by_cases za : OneOn (C) (act t X) a (t*a)
  · exact .inr (.inr (.inl za))
  by_cases zb : OneOn (C) (act t X) b (t*b)
  · exact .inr (.inr (.inr zb))
  have nz := (act_line_iff t X).mpr l
  let XX : Observer (C) := ⟨X, l⟩
  let ZZ : Observer (C) := ⟨act t X, nz⟩
  let pa : Point (C) := ⟨.point a, fun h => h⟩
  let pb : Point (C) := ⟨.point b, fun h => h⟩
  let qa : Point (C) := ⟨.point (t*a), fun h => h⟩
  let qb : Point (C) := ⟨.point (t*b), fun h => h⟩
  have nobs : XX ≠ ZZ := fun e => nt (congrArg Subtype.val e)
  obtain ⟨u, f⟩ := (act_moves r₀ t).ln X l
  have size := hn.size
  have gates := ReadingModel.gates O.d d
  have tops := Policy.safe_top (C) d
  have lows := (K).low_ge
  have tge := (K).top_ge
  have de : O.d = O.e+1 := rfl
  have c1 : raw XX pa ≤ (K).lap X (.point a) ∧ (K).lap X (.point a) ≤ raw XX pa + (O.d + 3) := (views111 (K)).cost XX pa
  have c2 : raw XX pb ≤ (K).lap X (.point b) ∧ (K).lap X (.point b) ≤ raw XX pb + (O.d + 3) := (views111 (K)).cost XX pb
  have wide : 10050 * n ≤ dst (20100 * (K).lap X (.point a)) (20100 * (K).lap X (.point b)) := far
  have less : raw XX pa ≤ raw XX pb := less
  have rise : (K).lap X (.point a) + ((K).top + 2 * O.d + 10) ≤ (K).lap X (.point b) := by
    rw [tops]; unfold dst at wide; omega
  have sz : ((C).ln X).p = ((C).ln (act t X)).p := f.p.symm
  have m' : ((K).grid X (act t X) = (K).grid X (.point b) ∧ (K).grid (act t X) X = (K).grid (act t X) (.point (t*a))) ∨
      ((K).grid (act t X) X = (K).grid (act t X) (.point (t*b)) ∧ (K).grid X (act t X) = (K).grid X (.point a)) := by
    by_cases up : (K).lap X (.point b) = raw XX pb
    · obtain ⟨i, j, v⟩ := tracked (show ((C).ln X).Phase ((raw XX pa + 3) * ((C).ln X).p) from ⟨_, rfl⟩)
        (block3 (X := XX) (a := pa) (b := pb) (k := O.e+(O.e+(K).top)) (i := raw XX pa + 3) (by omega) (Int.le_refl _) (by omega))
      exact track_compare (K) h (X:=X) (Z:=act t X) (A₀:=.point a) (B₀:=.point b)
        (E₀:=.point (t*a)) (F₀:=.point (t*b)) l nz nt (.inl rfl) (.inl rfl) sz
        (fun h => h) (fun h => h) (fun h => h) (fun h => h) v
        (v.translated f) xa xb (fun e => za e.rev) (fun e => zb e.rev)
    · obtain ⟨r, hr⟩ : ∃ r, (K).top = O.e + r := ⟨(K).top - O.e, by omega⟩
      obtain ⟨i, j, v⟩ := tracked (show ((C).ln X).Phase ((raw XX pa + 3) * ((C).ln X).p) from ⟨_, rfl⟩)
        (block3 (X := XX) (a := pa) (b := pb) (k := O.e+(O.e+r)) (i := raw XX pa + 3) (by omega) (Int.le_refl _) (by omega))
      exact raised_compare (X := XX) (Z := ZZ) (a := pa) (b := pb) (e := qa) (f := qb) d h nobs sz (by omega) (by omega) (by omega) v
        (v.translated f) xa xb (fun e => za e.rev) (fun e => zb e.rev) up (raised_move r₀ d n hn l nz up)
  have pull (u : G) (e : (K).grid (act t X) X = (K).grid (act t X) (.point (t*u))) :
      (π).p X (act t⁻¹ X) = (π).p X (.point u) := by
    obtain ⟨k,hk⟩ := (act_moves r₀ t).ln X l
    have g := coord_move r₀ d n hn l hk (Ne.symm neg)
    have v := coord_move r₀ d n hn l hk (z:=.point u) (fun f => by rw [←f] at l;exact l)
    rw [act_mul,mul_inv,act_one] at g
    change (π).p (act t X) X = (π).p (act t X) (act t (.point u)) at e
    omega
  have c := s X l neg
  rcases m' with ⟨i,e⟩|⟨e,i⟩
  · change (π).p X (act t X) = (π).p X (.point b) at i
    unfold Sharp.Proj.d at c far
    rw [i,pull a e] at c
    omega
  change (π).p X (act t X) = (π).p X (.point a) at i
  unfold Sharp.Proj.d at c far
  rw [i,pull b e] at c
  unfold dst at c far;omega

/-- The short transverse paths must see at least one lap of X or
its translate if the endpoint projection fails to be tight. -/
theorem exceptional (h : Framed O) (s : SmallAt r₀ d n hn t) (l : IsLine X)
    (nt : X ≠ act t X) (far : (π).H ≤ (π).d X (.point a) (.point b)) :
    OneOn (C) X a (t*a) ∨ OneOn (C) X b (t*b) ∨
    OneOn (C) (act t X) a (t*a) ∨ OneOn (C) (act t X) b (t*b) := by
  rcases Int.le_total (raw (⟨X, l⟩ : Observer (C)) ⟨.point a, fun h => h⟩) (raw (⟨X, l⟩ : Observer (C)) ⟨.point b, fun h => h⟩) with le | le
  · exact ordered_exceptional r₀ d n hn h s l nt far le
  · rcases ordered_exceptional r₀ d n hn (a := b) (b := a) h s l nt (by unfold Sharp.Proj.d dst at *; omega) le with e | e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr (.inr e))
    · exact .inr (.inr (.inl e))

end Paths.Scene.Measure.SpinN
