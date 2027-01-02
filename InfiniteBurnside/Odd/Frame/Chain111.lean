import InfiniteBurnside.Odd.Frame.Grid111
import InfiniteBurnside.Odd.Frame.ThreeTurns
import InfiniteBurnside.Odd.Frame.UnitCorridor
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.SceneReadings

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Real chains of turns

The prices of a stage are a projection system (`coord`) on which the full turns act (`turns`).
Above each point of the next group there is exactly one short point (`lift`), and two lifts are
connected by a row of full turns (`corridor111`). See (8.5) of docs/odd.md.
-/

namespace Paths.Scene.Policy
open Tight
open Paths.Scene.Measure (Narrow)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} [Ungapped O]

namespace Safe111
variable [Narrow O] (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) (hn : Room O.d n)

theorem size {r₀ : Raw R} {markSize : 6 ≤ O.d} {n : Int} (hn : Room O.d n) :
    2 * (2 * O.d + 9 + (safePolicy (allScene r₀) markSize).top) + 1 ≤ n := by
  rw [safe_top]; exact hn.size

noncomputable def coord : Sharp.Proj (Obj R) := (safePolicy (allScene r₀) markSize).sharp109 markSize n (size hn)
local notation "π" => coord r₀ markSize n hn

theorem coord_p (X z : Obj R) : (π).p X z =
    20100 * (safePolicy (allScene r₀) markSize).lap X z := rfl

theorem coord_move {t : G} {X : Obj R} (hX : IsLine X) {u : Int}
    (h : Line.Trans t ((allScene r₀).ln X) ((allScene r₀).ln (act t X)) u) {z : Obj R}
    (hz : z ≠ X) :
    (π).p (act t X) (act t z) = (π).p X z - 20100 * u := by
  have h1 := price_move markSize (act_moves r₀ t) (X:=X) hX h hz
  have hp := ((allScene r₀).ln X).p_pos
  rw [coord_p,coord_p]
  unfold lap
  rw [h1,h.p,show ((200:Nat):Int) = 200 by rfl]
  let p : Int := ((allScene r₀).ln X).p
  have e : ∀ c : Int, c - u * (200 * p) + p = c + p + -u * (200*p) := by
    intro c; rw [Int.neg_mul]; omega
  rw [e, Int.add_mul_ediv_right _ _ (by unfold p;omega)]
  unfold p; omega

noncomputable def turns (hodd : n % 2 = 1) : Sharp.Rot (π) where
  rot := rotation n
  zero := by
    intro X z _
    unfold rotation
    rw [Int.zero_mul, tau_zero, act_one]
  add := by
    intro X j k z _
    unfold rotation
    rw [act_mul, tau_add, Int.add_mul]
  fix := fun X k hX => tau_fix hX _
  line_iff := fun X k z _ => act_line_iff _ z
  shift := by
    intro X k z hX hz
    have hX' : IsLine X := hX
    have hf := tau_fix hX' (k * n)
    have h : Line.Trans (tau X (k * n)) ((allScene r₀).ln X)
        ((allScene r₀).ln (act (tau X (k * n)) X)) (-(k * n)) := by
      rw [hf]
      obtain ⟨q, rfl⟩ := (isLine_iff X).mp hX'
      exact Raw.turn_trans _ _
    have h1 := coord_move r₀ markSize n hn hX' h hz
    rw [hf] at h1
    show (π).p X (act (tau X (k * n)) z) = _ + k * (2 * (10050 * n))
    have e : 2 * (10050 * n) = 20100 * n := by omega
    rw [h1, e, Int.mul_left_comm]
    omega
  equi := by
    intro X k Y _ hY
    obtain ⟨u, h⟩ := (act_moves r₀ (tau X (k * n))).ln Y hY
    refine ⟨-(20100 * u), fun z hz => ?_⟩
    have h1 := coord_move r₀ markSize n hn hY h hz
    show (π).p (act _ Y) (act _ z) = _
    rw [h1]
    omega
  conj := by
    intro X j Y k z _ hY
    unfold rotation
    rw [act_mul, act_mul, tau_conj _ hY]
  odd := by
    intro X u v k _ _ _ hc
    rw [coord_p, coord_p] at hc
    have hH : (π).H = 10050 * n := rfl
    rw [hH, Int.mul_left_comm (2 * k + 1) 10050 n] at hc
    obtain ⟨h, hh⟩ : ∃ h, n = 2 * h + 1 := ⟨n / 2, by omega⟩
    have e : (2 * k + 1) * n = 2 * (2 * (k * h) + k + h) + 1 := by
      rw [hh, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_left_comm k 2 h]
      omega
    rw [e] at hc
    omega

theorem lift (odd : n % 2 = 1) (o z : G) :
    ∃ t, (turns r₀ markSize n hn odd).Orbit (.point z) t ∧
      (π).Tight (.point o) t ∧ ∀ s, (turns r₀ markSize n hn odd).Orbit (.point z) s →
      (π).Tight (.point o) s → s = t :=
  (turns r₀ markSize n hn odd).representative (fun h => h) (fun h => h)

local notation "D" => allScene r₀
variable {M a b : Obj R} {i j : Int}

theorem shift_raw (odd : n % 2 = 1) (v : (π).line M) (na : ¬ (π).line a) {k : Int} (e : b = (turns r₀ markSize n hn odd).rot M k a)
    (src : Dep ((D).ln M) (fun _ => (D).pt a) i) (tgt : Dep ((D).ln M) (fun _ => (D).pt b) j) :
    ((D).ln M).up j = ((D).ln M).up i + k*n := by
  have l : IsLine M := v
  have h : Line.Trans (tau M (k * n)) ((D).ln M) ((D).ln M) (-(k * n)) := by
    obtain ⟨q, rfl⟩ := (isLine_iff M).mp l
    exact Raw.turn_trans _ _
  have dep := h.dep src
  have pt : (D).pt b = tau M (k*n) * (D).pt a := by
    rw [e];exact (act_moves r₀ (tau M (k*n))).pt a na
  rw [pt] at tgt
  have eq := Dep.unique tgt dep
  have j' : j = i + k*n*((D).ln M).p := by rw [Int.neg_mul] at eq; omega
  rw [j',Line.up_move]

end Safe111
end Paths.Scene.Policy

namespace Paths.Scene.Measure
open Tight (dst)
open Policy
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} [Ungapped O] [Narrow O]
variable (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n) (odd : n % 2 = 1)
local notation "π" => Safe111.coord r₀ d n hn
local notation "ρ" => Safe111.turns r₀ d n hn odd
local notation "V" => views111 (safePolicy (allScene r₀) d)
variable {a b u v z : Point (allScene r₀)} {X : Observer (allScene r₀)}

/-- One corrected lift is a full turn in the sense of `Views`. -/
theorem unit111 (t : (π).Tight a.1 b.1) (s : (ρ).Unit a.1 b.1 X.1 u.1 v.1) : (V).Turn (n / 2) a b X u v := by
  have hp : ∀ (Y : Observer (allScene r₀)) (w : Point (allScene r₀)), (π).p Y.1 w.1 = 20100 * (V).p Y w := fun _ _ => rfl
  have hH : (π).H = 10050 * n := rfl
  have mid := t X.1 X.2 (point_ne b X).symm
  obtain ⟨k, g, e⟩ := s.turn
  have raws := Safe111.shift_raw r₀ d n hn odd X.2 u.2 e
    (point_dep X u) (point_dep X v)
  have raws : (V).r X v = (V).r X u + k * n := raws
  have pr := (ρ).shift X.1 k u.1 X.2 (point_ne u X)
  rw [← e, hp, hp, hH] at pr
  have h1 := s.atA
  have h2 := s.atB
  have h3 := s.pastB
  have h4 := s.pastA
  unfold Sharp.Proj.d at mid h1 h2 h3 h4
  rw [hp, hp, hH] at mid h1 h2 h3 h4
  have kn : k * n = n ∨ k * n = -n := by rcases g with rfl | rfl <;> omega
  have kp : k * (2 * (10050 * n)) = 20100 * n ∨ k * (2 * (10050 * n)) = -(20100 * n) := by rcases g with rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold dst at * <;> omega

theorem corridor111 (t : (π).Tight a.1 b.1) {u z : Obj R} (c : (ρ).Corridor a.1 b.1 u z)
    (nu : ¬ (allScene r₀).line u) (nz : ¬ (allScene r₀).line z) : (V).Row (n / 2) a b ⟨u, nu⟩ ⟨z, nz⟩ := by
  induction c with
  | stop => exact .nil
  | @step u v z X _ _ s _ ih =>
    have nv : ¬ (allScene r₀).line v := by
      obtain ⟨k, _, rfl⟩ := s.turn
      exact fun h => nu (((ρ).line_iff _ _ _ s.pivot).mp h)
    exact .cons (unit111 r₀ d n hn odd (X := ⟨X, s.pivot⟩) (u := ⟨u, nu⟩) (v := ⟨v, nv⟩) t s) (ih nv nz)

end Paths.Scene.Measure
