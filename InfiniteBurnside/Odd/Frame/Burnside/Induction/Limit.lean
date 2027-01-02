import InfiniteBurnside.Odd.Frame.Burnside.Induction.Step

set_option autoImplicit false

/-!
# From the tower to the exponent law

A lost word must display a long power. This keeps safe words fixed
and stabilizes arbitrary normal forms one letter at a time. Conversely,
failure of the law makes a fixed power grow. Equality at some finite
stage therefore gives a congruence containing every required relation.
-/
namespace Paths
open Odd (Letter Word copies BurnRel Congruence)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-- A mark with a spare lap on each side forces a full lap into one factor.
The insertion argument needs the actual prefix in the first alternative. -/
private theorem interior {U P T : List A} {b c : G} {k : Nat}
    (lap : O.Lap U) (hk : O.d + 2 ≤ k)
    (display : O.pref (b * c) = P ++ wpow U k ++ T) :
    (∃ B, O.pref b = (P ++ U) ++ B) ∨ U.length < (O.pref c).length := by
  obtain ⟨s, rfl⟩ : ∃ s, k = 1 + O.d + (s + 1) := ⟨k - (O.d + 2), by omega⟩
  have middle : O.pref (b * c) =
      (P ++ U) ++ wpow U O.d ++ (U ++ (wpow U s ++ T)) := by
    rw [display, wpow_add, wpow_add]
    simp only [wpow_succ, wpow_zero, List.append_nil, List.append_assoc]
  rcases O.cover b c _ U _ lap middle with ⟨_, _, B, _, eq⟩ | ⟨_, _, _, _, eq⟩
  · exact .inl ⟨_, eq⟩
  · right
    rw [eq, List.length_append, List.length_cons, List.length_append]
    omega

private theorem peel (t v : List A) (nt : 0 < t.length) :
    ∃ k w, v = wpow t k ++ w ∧ ¬ ∃ r, w = t ++ r := by
  by_cases starts : ∃ r, v = t ++ r
  · obtain ⟨r, e⟩ := starts
    have lt : r.length < v.length := by rw [e, List.length_append]; omega
    obtain ⟨k, w, eq, ne⟩ := peel t r nt
    exact ⟨k + 1, w, by rw [e, eq, wpow_succ, List.append_assoc], ne⟩
  exact ⟨0, v, rfl, starts⟩
termination_by v.length

/-- Slide the insertion past the initial copies of U in the suffix.
The first factor then has no more copies to give. -/
private theorem raises {U P T : List A} {b c : G} {k : Nat}
    (lap : O.Lap U) (hk : O.d + 2 ≤ k)
    (hs : O.pref b = P ++ T) (hl : O.pref (b * c) = P ++ wpow U k ++ T) :
    U.length < (O.pref c).length := by
  obtain ⟨j, B, hB, clear⟩ := peel U T (List.length_pos_iff.mpr (O.lap_ne _ lap))
  have shifted : O.pref (b * c) = (P ++ wpow U j) ++ wpow U k ++ B := by
    rw [hl, hB, ← List.append_assoc, List.append_assoc P, ← wpow_add, Nat.add_comm k j,
      wpow_add, ← List.append_assoc P]
  apply (interior lap hk shifted).resolve_left
  rintro ⟨tail, eq⟩
  rw [hs, hB, ← List.append_assoc, List.append_assoc (P ++ wpow U j) U] at eq
  exact clear ⟨tail, List.append_cancel_left eq⟩

/-- A surviving element has a long fixed power in the present language. -/
theorem Old.long_power {g : G} {i : Nat} (w : ∀ U, O.Lap U → i < U.length)
    (seed : O.Carries g) : i < (O.pref (gpow g (O.d + 2))).length := by
  obtain ⟨U, A₁, B, a, m, l, h, hm, e⟩ := seed
  obtain ⟨c, P, T, p⟩ := Old.middle l h a⁻¹ a⁻¹
  let j := c + O.d
  let k := j * m - c
  let r := (O.d + 2) * m
  have room : c + O.d ≤ j * m := Nat.le_mul_of_pos_right j hm
  have offset : c + k = j * m := by unfold k; omega
  have copies : O.d ≤ k := by unfold k; omega
  have enough : O.d + 2 ≤ r := Nat.le_mul_of_pos_right _ hm
  have tr : ∀ q, a⁻¹⁻¹ * (gpow (S.ev U) (q * m) * a⁻¹) = gpow g q := by
    intro q
    rw [inv_inv, ← gp_mul, ← mul_assoc, ← gp_swap e]
    group
  have before := p k copies
  rw [offset, tr] at before
  have after := p (k + r) (by omega)
  have add : c + (k + r) = (j + (O.d + 2)) * m := by
    rw [← Nat.add_assoc, offset, Nat.add_mul j (O.d + 2)]
  rw [add, tr, gp_add, wpow_add, ← List.append_assoc P] at after
  exact Nat.lt_trans (w U l) (raises l enough before after)

namespace Level
variable [T₀ : Turns] {n : Nat} {i : Nat}

def norm (u : Level n i) (w : Word) : Word := u.O.pref (u.S.ev w)

theorem norm_ev (u : Level n i) (w : Word) : u.S.ev (u.norm w) = u.S.ev w :=
  u.O.ev_pref _

/-- A normal word persists if it contains no power that can pay for its loss. -/
theorem Link.fixed {u : Level n i} {v : Level n (i + 1)} (l : u.Link v)
    {k : Nat} (hk : 2 * k + 6 * T₀.d ≤ n) (w : Word)
    (avoid : ∀ U, u.O.Lap U → i < U.length → ∀ L T, u.norm w ≠ L ++ wpow U k ++ T) :
    v.norm w = u.norm w := by
  have pref : v.O.Pref (u.norm w) := by
    apply Classical.byContradiction
    intro lost
    obtain ⟨U, L, T, lap, long, eq⟩ := l.loss _ (u.O.pref_pref _) lost k hk
    exact avoid U lap long L T eq
  exact (congrArg v.O.pref (l.carry _ _ (u.norm_ev w)).symm).trans pref

end Level

end Paths
