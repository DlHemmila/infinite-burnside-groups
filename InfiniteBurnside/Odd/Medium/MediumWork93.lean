import InfiniteBurnside.Odd.Medium.SingleArm93
import InfiniteBurnside.Odd.Assembly.Parts93

set_option autoImplicit false
namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated)
attribute [local instance] gates93
set_option maxHeartbeats 2200000

/-- **The medium runs at 93.** `MediumWork` holds for six laps with the gates 15, 20, 25 and every `n ≥ 93`, from the rule of six laps and (O) for the current laps. The three-lap
rule is used only through `Narrow`. -/
theorem medium_work {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} (r₀ : Raw R) [Ungapped O] [Narrow O] (d : 6 ≤ O.d) (d6 : O.d = 6)
    (fr : Framed O) (sep : Separated O) {n : Int} (big : 93 ≤ n) (edge : Edge93 (allScene r₀) d6) : MediumWork r₀ d n := by
  intro a b u z w v P D fails short long fork
  have elow : (Policy.safePolicy (allScene r₀) d).low = 15 := by change 2*O.d+3=15; omega
  have etop : (Policy.safePolicy (allScene r₀) d).top = 25 := by
    have : O.d = O.e + 1 := rfl
    change 2*O.d+3+2*O.e = 25
    omega
  rw [etop] at short
  have ll : ∀ {X : Observer (allScene r₀)}, LeftLine (Policy.safePolicy (allScene r₀) d).top a b P X → LeftLine 25 a b P X := fun l => by rwa [etop] at l
  have rr : ∀ {Z : Observer (allScene r₀)}, RightLine (Policy.safePolicy (allScene r₀) d).top a b D Z → LeftLine 25 b a (S.winv D) Z := fun l => by
    unfold RightLine at l; rwa [etop] at l
  rw [elow] at long
  have full := allScene_full r₀
  have mv : ∀ t, ∃ f, Moves (allScene r₀) t f := fun t => ⟨act t, act_moves r₀ t⟩
  have eK : (Policy.safePolicy (allScene r₀) d).lap = (policy97 (allScene r₀) d6).lap :=
    policy_lap (C := allScene r₀) d (by show 2 * O.d + 3 = 15; omega) (by show 2 * O.d + 3 ≤ 2 * O.d + 3; omega) (by omega)
  have hh : 46 ≤ n / 2 := by omega
  have base : O.pref (((allScene r₀).pt a.1)⁻¹ * (allScene r₀).pt b.1) = P ++ (seg w 0 (6 * v) ++ D) := by
    have := fails.base; rwa [d6] at this
  have T : Stage R ((allScene r₀).pt a.1) ((allScene r₀).pt b.1) P w v D := ⟨fails.late, short, base⟩
  have run : ∃ U t, RoundRun97 R w v U 15 t := by
    apply Classical.byContradiction
    intro no
    apply long
    intro V cV i pw
    obtain ⟨s, rn⟩ := roundRun fails.late cV (by decide : 2 ≤ 15) pw
    exact no ⟨V, s, rn⟩
  obtain ⟨U, k, x, s, y, sp, x2, y4⟩ := third_spot T run
  have spr := (sp.reverse).shift (reversed_late T.late).per 6
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have y5 : 2 * (v : Int) < -y + 6 * v := by omega
  have y6 : -x + 6 * (v : Int) < 4 * v := by omega
  have revRun : ∃ V t, RoundRun97 R (rv S.bar w) v V 15 t := by
    refine ⟨_, roundRun T.flip.late spr.cur (by decide : 2 ≤ 15) (t:=-(s + ((k * U.length : Nat) : Int)) + 6 * v) ?_⟩
    simpa using spr.part (i:=0) (j:=15) (by have := spr.size; omega)
  cases fork with
  | pair l r p q => exact medium fr sep d6 full mv edge T run (misled_of _ d6 eK hh (ll l) p) (misled_of _ d6 eK hh (rr r) q)
  | between l r p q small t => exact between fr sep d6 full mv edge _ eK etop hh T run (ll l) (rr r) p q (Int.le_trans small (by omega)) t
  | noLeft r q => exact no_left fr d6 full mv T sp x2 y4 fails.left (misled_of _ d6 eK hh (rr r) q)
  | noLeftTurn r q t => exact no_left_turn fr sep d6 full mv edge run _ eK hh T sp x2 y4 fails.left (misled_of _ d6 eK hh (rr r) t) q t
  | noRight l q => exact no_left fr d6 full mv T.flip spr y5 y6 fails.right (by rw [S.winv_winv]; exact misled_of _ d6 eK hh (ll l) q)
  | noRightTurn l q t => exact no_left_turn fr sep d6 full mv edge revRun _ eK hh T.flip spr y5 y6 fails.right (by rw [S.winv_winv]; exact misled_of _ d6 eK hh (ll l) q) t.flip q

def EdgeInput93 (n : Nat) : Prop :=
  ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O)
    (_ : Separated u.O) (_ : NoReturn.Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    Edge93 (allScene r) (by rw [u.clock]; rfl)

theorem medium93_of_edge {n : Nat} (big : 93 ≤ n) (edge : EdgeInput93 n) : Medium93 n := by
  intro i u fr l3 sep cov r
  letI : Ungapped u.O := fr.rules l3
  letI : Narrow u.O := l3.narrow
  intro a b p q w v P D fail upper lower fork
  exact medium_work r (clocked six_laps u) (by rw [u.clock]; rfl) fr sep (by omega : 93 ≤ (n : Int))
    (edge u fr l3 sep cov r) fail upper lower fork

end Paths.TowerD
