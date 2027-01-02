import InfiniteBurnside.Odd.Frame.Burnside.Basis.Quotient
import Std
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Pass

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# One step of the induction

Grade zero is current. After filling these periods the remaining grades
drop by one. At an active stage each remaining lap is longer than the stage
index. If no current line exists, the same group already satisfies
the power law and can be used at every subsequent stage.
-/
namespace Paths
open Scene
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Grades
variable (t : Grades O)
theorem inside (U : List A) (l : O.Lap U) (p : 0 < t.ht U) :
    ∃ V X Y, O.Lap V ∧ t.ht V = 0 ∧ U = X ++ wpow V O.d ++ Y := by
  obtain ⟨V, X, Y, v, h, e⟩ := t.prev U l p
  by_cases z : t.ht V = 0
  · exact ⟨V, X, Y, v, z, e⟩
  obtain ⟨W, L, T, w, j, d⟩ := inside V v (by omega)
  refine ⟨W, X ++ L, T ++ wpow V O.e ++ Y, w, j, ?_⟩
  rw [e, show wpow V O.d = (L ++ wpow W O.d ++ T) ++ wpow V O.e by rw [← d]; rfl]
  simp only [List.append_assoc]
termination_by t.ht U

def ranks : Ranks O where
  Cur := fun U => O.Lap U ∧ t.ht U = 0
  cur_lap := fun _ h => h.1
  cur_inv := fun U h => ⟨O.lap_inv U h.1, (t.rev U h.1).trans h.2⟩
  clean := t.clean
  unbordered := t.bare
  one_phase := t.phase
  shorter := fun U V h j => t.shorter U V h.1 j.1 (h.2.trans j.2.symm)
  descend := by
    intro U u l _ _ _ _ _
    obtain ⟨V, X, Y, v, h, e⟩ := t.inside U u (Nat.pos_of_ne_zero (fun h => l ⟨u, h⟩))
    exact ⟨V, X, Y, ⟨v, h⟩, e⟩

variable {G' : Type} [Grp G'] {S' : Gens G' A}
def next (O' : Old S') (inv : S'.winv = S.winv) (d : O'.d = O.d) (sub : ∀ w, O'.Pref w → O.Pref w)
    (lap : ∀ U, O'.Lap U ↔ O.Lap U ∧ ¬ t.ranks.Cur U) : Grades O' where
  clean := by intro P T Q h; rw [inv]; exact t.clean P T Q (sub _ h)
  ht := fun U => t.ht U - 1
  rev := by intro U h; rw [inv, t.rev U ((lap U).mp h).1]
  bare := fun U h => t.bare U ((lap U).mp h).1
  phase := fun X Y h k => t.phase X Y ((lap _).mp h).1 ((lap _).mp k).1
  shorter := by
    intro U V u v e
    obtain ⟨hu, lu⟩ := (lap U).mp u
    obtain ⟨hv, lv⟩ := (lap V).mp v
    have a : t.ht U ≠ 0 := fun h => lu ⟨hu, h⟩
    have b : t.ht V ≠ 0 := fun h => lv ⟨hv, h⟩
    rw [d]
    exact t.shorter U V hu hv (by omega)
  prev := by
    intro U l h
    obtain ⟨V, X, Y, v, k, e⟩ := t.prev U ((lap U).mp l).1 (by omega)
    rw [d]
    exact ⟨V, X, Y, (lap V).mpr ⟨v, fun j => by have := j.2; omega⟩, by omega, e⟩

theorem next_big {i : Nat} (a : ∀ V, O.Lap V → i < V.length) (U : List A)
    (u : O.Lap U) (l : ¬ t.ranks.Cur U) : i + 1 < U.length := by
  obtain ⟨V, X, Y, v, _, e⟩ := t.prev U u (Nat.pos_of_ne_zero (fun h => l ⟨u, h⟩))
  have := a V v
  have := O.two_le V.length
  rw [e, List.length_append, List.length_append, length_wpow]
  omega

end Grades

/-- Every failure of the exponent law gives a current marked line.
If no such line exists, this stage can be repeated forever. -/
theorem Old.Carries.active {z : G} (seed : O.Carries z) (R : Ranks O) :
    Nonempty (Raw R) := by
  obtain ⟨U, W, Z, _, _, l, w, _⟩ := seed
  have visible : ∃ V X Y, R.Cur V ∧ O.Pref (X ++ wpow V O.d ++ Y) := by
    by_cases c : R.Cur U
    · exact ⟨U, W, Z, c, w⟩
    obtain ⟨V, P, T, v, e⟩ := R.descend _ l c _ W Z w rfl
    refine ⟨V, W ++ P, T ++ wpow U O.e ++ Z, v, ?_⟩
    have split : wpow U O.d = (P ++ wpow V O.d ++ T) ++ wpow U O.e := by rw [← e]; rfl
    rw [split] at w
    simpa only [List.append_assoc] using w
  obtain ⟨V, X, Y, c, p⟩ := visible
  rcases strong_or (R.cur_lap V c) with v | v
  · exact ⟨⟨⟨V, c, ⟨X, Y, p⟩, v⟩, 1⟩⟩
  have w := p.inv
  rw [S.winv_append, S.winv_append, S.winv_wpow, ← List.append_assoc] at w
  exact ⟨⟨⟨S.winv V, R.cur_inv V c, ⟨_, _, w⟩, v⟩, 1⟩⟩

open Odd (Letter Word)

/-- At stage i, every remaining period has length greater than i.
The size condition is needed only if another quotient is taken. -/
structure Level [T₀ : Turns] (n : Nat) (i : Nat) where
  G : Type
  [gr : Grp G]
  S : Gens G Letter
  O : Old S
  clock : O.d = T₀.d
  law : O.Periods n
  plan : Grades O
  wide : Nonempty (Raw plan.ranks) → ∀ U, O.Lap U → i < U.length

attribute [instance] Level.gr
namespace Level
variable [T₀ : Turns] {n : Nat} {i : Nat}

/-- The limit needs only these two facts about successive stages.
Equality persists. Losing a preferred word costs a long power. -/
structure Link (u : Level n i) (v : Level n (i + 1)) : Prop where
  carry : ∀ a b : Word, u.S.ev a = u.S.ev b → v.S.ev a = v.S.ev b
  loss : ∀ w, u.O.Pref w → ¬ v.O.Pref w →
    ∀ k : Nat, 2 * k + 6 * T₀.d ≤ n →
      ∃ U L T, u.O.Lap U ∧ i < U.length ∧ w = L ++ wpow U k ++ T

end Level
end Paths
