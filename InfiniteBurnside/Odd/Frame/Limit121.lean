import InfiniteBurnside.Odd.Frame.Start

set_option autoImplicit false

/- The limit uses the lower bound only at the power `d + 2`. -/
namespace Paths
open Odd (Letter Word copies BurnRel Congruence)
namespace Level
variable [T₀ : Turns] {n i : Nat}
theorem Link.shortProduct {u : Level n i} {v : Level n (i + 1)} (l : u.Link v) (hn : 8 * T₀.d + 4 ≤ n)
    {a b : Word} (sa : (u.norm a).length ≤ i) (sb : (u.norm b).length ≤ i) :
    v.norm (a ++ b) = u.norm (a ++ b) := by
  apply l.fixed (k := T₀.d + 2) (by omega)
  intro U lap long L T e
  unfold norm at e sa sb
  rw [u.S.ev_append] at e
  have h : u.O.pref (u.S.ev a * u.S.ev b) =
      (L ++ U) ++ wpow U u.O.d ++ (U ++ T) := by
    rw [e, u.clock, show T₀.d + 2 = 1 + T₀.d + 1 by omega, wpow_add, wpow_add]
    simp only [wpow_succ, wpow_zero, List.append_nil, List.append_assoc]
  rcases u.O.cover _ _ _ _ _ lap h with ⟨_,_,_,_,f⟩ | ⟨_,_,_,_,f⟩
  · rw [f, List.length_append, List.length_append] at sa
    omega
  · rw [f, List.length_append, List.length_cons, List.length_append] at sb
    omega

end Level

/-- All data needed after the geometric construction. The stage zero
conditions are just free cancellation and the spelling of a letter. -/
structure TowerOfLinks [T₀ : Turns] (n : Nat) where
  large : 8 * T₀.d + 4 ≤ n
  stage : (i : Nat) → Level n i
  link : ∀ i, (stage i).Link (stage (i + 1))
  atom : ∀ a, (stage 0).norm [a] = [a]
  cancel : ∀ a, (stage 0).S.ev [a, Odd.opp a] = (stage 0).S.ev []

namespace TowerOfLinks

variable [T₀ : Turns] {n : Nat} (t : TowerOfLinks n)
local notation "L" => t.stage

/-- Each safe word retains its original spelling throughout the tower. -/
theorem survives {k : Nat} (hk : 2 * k + 6 * T₀.d ≤ n) (w : Word) (base : (L 0).norm w = w)
    (safe : ∀ U : Word, U ≠ [] → ¬ Odd.Contains w (copies U k)) (j : Nat) :
    (L j).norm w = w := by
  induction j with
  | zero => exact base
  | succ j ih =>
    refine ((t.link j).fixed hk w ?_).trans ih
    intro U lap _ P Q e
    exact safe U ((L j).O.lap_ne _ lap) ⟨P, Q, ih.symm.trans e⟩

private theorem letter (a : Letter) (j : Nat) : (L j).norm [a] = [a] := by
  apply t.survives (k := T₀.d + 2) (by have := t.large; omega) _ (t.atom a) _ j
  rintro U ne ⟨p, q, eq⟩
  have h := congrArg List.length eq
  have := List.length_pos_iff.mpr ne
  simp only [copies, List.length_cons, List.length_nil, List.length_append, length_wpow] at h
  have := Nat.mul_le_mul_right U.length (show 2 ≤ T₀.d + 2 by omega)
  omega

/-- Stabilization is an induction on the input word. Once both factors
stay short, every subsequent link preserves their product. -/
theorem stable (w : Word) : ∃ k, ∀ j, k ≤ j → (L j).norm w = (L k).norm w := by
  induction w with
  | nil =>
    refine ⟨0, fun j _ => ?_⟩
    simp only [Level.norm, Gens.ev_nil, Old.pref_one]
  | cons a b ih =>
    obtain ⟨i, tail⟩ := ih
    let k := max i ((L i).norm b).length + 1
    refine ⟨k, ?_⟩
    intro j hj
    induction hj with
    | refl => rfl
    | @step j hj ih =>
      have small := Nat.le_trans (Nat.le_succ _) hj
      refine ((t.link j).shortProduct t.large (a := [a]) (b := b) ?_ ?_).trans ih
      · rw [t.letter]
        exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hj
      · rw [tail j (Nat.le_trans (Nat.le_max_left ..) small)]
        exact Nat.le_trans (Nat.le_max_right ..) small

/-- A violation at stage j forces the power `d + 2` to have length greater than j. -/
theorem power (w : Word) : ∃ j, (L j).S.ev (copies w n) = (L j).S.ev [] := by
  obtain ⟨k, fixed⟩ := t.stable (copies w (T₀.d + 2))
  let j := max k ((L k).norm (copies w (T₀.d + 2))).length
  refine ⟨j, ?_⟩
  apply Classical.byContradiction
  intro bad
  rw [copies, Gens.ev_wpow, Gens.ev_nil] at bad
  have seed := (L j).law _ bad
  have long := Old.long_power ((L j).wide (seed.active _)) seed
  rw [(L j).clock, ← Gens.ev_wpow] at long
  change j < ((L j).norm (copies w (T₀.d + 2))).length at long
  rw [fixed j (Nat.le_max_left ..)] at long
  exact Nat.not_lt_of_ge (Nat.le_max_right ..) long

/-- Equality at some finite stage. -/
def Related (a b : Word) : Prop := ∃ j, (L j).S.ev a = (L j).S.ev b

theorem persist {a b : Word} {i j : Nat} (h : i ≤ j) (e : (L i).S.ev a = (L i).S.ev b) :
    (L j).S.ev a = (L j).S.ev b := by
  induction h with
  | refl => exact e
  | @step j _ ih => exact (t.link j).carry _ _ ih

/-- Read two witnesses at the larger of their stages. -/
theorem congruence : Congruence t.Related where
  eqv := {
    refl := fun _ => ⟨0, rfl⟩
    symm := by rintro _ _ ⟨k, h⟩; exact ⟨k, h.symm⟩
    trans := by
      rintro a b c ⟨i, h⟩ ⟨j, k⟩
      exact ⟨max i j, (t.persist (by omega) h).trans (t.persist (by omega) k)⟩ }
  mul := by
    rintro a b c d ⟨i, h⟩ ⟨j, k⟩
    refine ⟨max i j, ?_⟩
    rw [Gens.ev_append, Gens.ev_append, t.persist (Nat.le_max_left i j) h,
      t.persist (Nat.le_max_right i j) k]
  cancel := fun a => ⟨0, t.cancel a⟩

/-- A Burnside equality holds at some finite stage of this tower. -/
theorem reflect {a b : Word} (e : Odd.classOf n a = Odd.classOf n b) : t.Related a b :=
  Odd.Burnside.equality e _ t.congruence t.power

theorem separate {k : Nat} (hk : 2 * k + 6 * T₀.d ≤ n)
    {a b : Word} (pa : (L 0).norm a = a) (pb : (L 0).norm b = b)
    (sa : ∀ U : Word, U ≠ [] → ¬ Odd.Contains a (copies U k))
    (sb : ∀ U : Word, U ≠ [] → ¬ Odd.Contains b (copies U k))
    (e : Odd.classOf n a = Odd.classOf n b) : a = b := by
  obtain ⟨j, eq⟩ := t.reflect e
  calc
    a = (L j).norm a := (t.survives hk a pa sa j).symm
    _ = (L j).norm b := congrArg (L j).O.pref eq
    _ = b := t.survives hk b pb sb j

end TowerOfLinks
end Paths
