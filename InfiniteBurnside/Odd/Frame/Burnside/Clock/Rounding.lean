import InfiniteBurnside.Odd.Frame.Burnside.Paths.Coordinates

set_option autoImplicit false

/-!
# Finiteness of large readings

A line that reads two objects far apart has a witness on a preferred path. There are finitely many
such witnesses for a pair of objects.
-/

namespace Paths

open Tight (dst)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

theorem list_bound {α : Type} (Q : Nat → α → Prop) (h : ∀ t, ∃ xs : List α, ∀ Y, Q t Y → Y ∈ xs) :
    ∀ N : Nat, ∃ xs : List α, ∀ Y t, t < N → Q t Y → Y ∈ xs := by
  intro N
  induction N with
  | zero => exact ⟨[], fun _ _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨xs, hx⟩ := ih
    obtain ⟨ys, hy⟩ := h N
    refine ⟨xs ++ ys, fun Y t ht hq => ?_⟩
    by_cases c : t = N
    · subst c
      exact List.mem_append_right _ (hy Y hq)
    · exact List.mem_append_left _ (hx Y t (by lomega) hq)

theorem list_one {α : Type} (Q : α → Prop) (h : ∀ Y Y', Q Y → Q Y' → Y = Y') :
    ∃ xs : List α, ∀ Y, Q Y → Y ∈ xs := by
  by_cases c : ∃ Y, Q Y
  · obtain ⟨Y, hY⟩ := c
    exact ⟨[Y], fun Y' hY' => by rw [h Y' Y hY' hY]; exact List.mem_singleton.mpr rfl⟩
  · exact ⟨[], fun Y hY => absurd ⟨Y, hY⟩ c⟩

/-- The mark of `n` that ends `t` letters before the end of the paths from `s`
to `o`. -/
def Spot (s : Nat → G) (o : G) (n : Line O) (t : Nat) : Prop :=
  ∃ q T, n.Phase q ∧ T.length = t ∧ n.vtx (q + O.d * n.p) * S.ev T = o ∧
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P, O.pref ((s i)⁻¹ * o) = P ++ wpow n.V O.d ++ T

/-- The place and the lap length determine the line. -/
theorem Spot.shift {s : Nat → G} {o : G} {n n' : Line O} {t : Nat} (h : Spot s o n t)
    (h' : Spot s o n' t) (hp : n.p = n'.p) : ∃ r, Line.Shift n n' r := by
  obtain ⟨q, T, hq, hT, v, i₀, hi⟩ := h
  obtain ⟨q', T', hq', hT', v', i₁, hi'⟩ := h'
  obtain ⟨P, f⟩ := hi (i₀ + i₁) (by lomega)
  obtain ⟨P', f'⟩ := hi' (i₀ + i₁) (by lomega)
  obtain ⟨e1, _⟩ := List.append_inj' (f.symm.trans f') (by lomega)
  obtain ⟨eP, eV⟩ := List.append_inj' e1
    (by rw [length_wpow, length_wpow, n.length_V, n'.length_V, hp])
  have a1 := Line.mark_source hq f v
  have a2 := Line.mark_source hq' f' v'
  have hr : Line.Runs n n' q q' (O.d * n.p) := by
    refine ⟨by rw [← a1, ← a2, eP], ?_⟩
    rw [n.seg_mark hq, eV, ← n'.seg_mark hq', hp]
  have hr2 : Line.Runs n n' q q' (n.p + n'.p) := hr.mono (by lomega)
  exact ⟨_, hr2.shift⟩

namespace Scene

variable {R : Ranks O} {α : Type} (C : Scene R α)

/-- A common bound on the period and tail gives a finite list of lines.
The argument works for any number of visible laps. -/
theorem finite_of_spots {u : α} {s : Nat → G} {o : G} {k : Nat}
    (bound : ∃ N : Nat, ∀ (Y : α) (n : Line O) (q : Int), C.line Y → Y ≠ u →
      C.Way Y n → Line.Shows s n q k o → ∃ t, t < N ∧ n.p < N ∧ Spot s o n t) :
    ∃ xs : List α, ∀ Y, C.line Y → Y ≠ u →
      (∃ n q, C.Way Y n ∧ Line.Shows s n q k o) → Y ∈ xs := by
  obtain ⟨N, hN⟩ := bound
  -- one direction at a time
  have one : ∀ (w : α → Line O) (_ : ∀ Y Y' r, C.line Y → C.line Y' → Y ≠ Y' →
      ¬ Line.Shift (w Y) (w Y') r), ∃ xs : List α, ∀ Y, C.line Y →
      (∃ t, t < N ∧ (w Y).p < N ∧ Spot s o (w Y) t) → Y ∈ xs := by
    intro w hw
    obtain ⟨xs, hx⟩ := list_bound
      (fun t Y => ∃ p, p < N ∧ C.line Y ∧ (w Y).p = p ∧ Spot s o (w Y) t) (fun t => by
        obtain ⟨xs, hx⟩ := list_bound
          (fun p Y => C.line Y ∧ (w Y).p = p ∧ Spot s o (w Y) t) (fun p => list_one _ (by
            intro Y Y' h h'
            by_cases c : Y = Y'
            · exact c
            · obtain ⟨r, hr⟩ := h.2.2.shift h'.2.2 (h.2.1.trans h'.2.1.symm)
              exact absurd hr (hw Y Y' r h.1 h'.1 c))) N
        exact ⟨xs, fun Y ⟨p, hp, h⟩ => hx Y p hp h⟩) N
    exact ⟨xs, fun Y lY ⟨t, ht, hp, h⟩ => hx Y t ht ⟨_, hp, lY, rfl, h⟩⟩
  obtain ⟨xs, hx⟩ := one C.ln (fun Y Y' r l l' c => (C.differ Y Y' l l' c).1 r)
  obtain ⟨ys, hy⟩ := one (fun Y => (C.ln Y).rev)
    (fun Y Y' r l l' c => (C.differ Y Y' l l' c).rev_left.rev_right.1 r)
  refine ⟨xs ++ ys, fun Y lY ne ⟨n, q, w, h⟩ => ?_⟩
  have h1 := hN Y n q lY ne w h
  rcases w with rfl | rfl
  · exact List.mem_append_left _ (hx Y lY h1)
  · exact List.mem_append_right _ (hy Y lY h1)

/-- Only finitely many lines display `d + 1` laps between an object and a point. -/
theorem finite_displays {u : α} {s : Nat → G} (hs : C.At u s)
    (hb : ¬ C.line u ∨ s = (C.ln u).back) (o : G) :
    ∃ xs : List α, ∀ Y, C.line Y → Y ≠ u →
      (∃ n q, C.Way Y n ∧ Line.Shows s n q (O.d + 1) o) → Y ∈ xs := by
  apply C.finite_of_spots
  have common : ∀ (n : Line O) (q : Int), Line.Shows s n q (O.d + 1) o → ∃ T, n.Phase q ∧
      n.vtx (q + O.d * n.p) * S.ev T = o ∧ n.p ≤ T.length ∧
      ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P, O.pref ((s i)⁻¹ * o) = P ++ wpow n.V O.d ++ T := by
    intro n q h
    obtain ⟨T, v, i₀, hi⟩ := (h.mono (by lomega : O.d ≤ O.d + 1)).tail
    refine ⟨T, h.1, v, ?_, i₀, hi⟩
    obtain ⟨en, Rn, hn⟩ := n.exists_ray o
    obtain ⟨hq, i₁, hi₁⟩ := h
    obtain ⟨P, f⟩ := hi (i₀ + i₁) (by lomega)
    obtain ⟨P₂, T₂, f₂, v₂⟩ := hi₁ (i₀ + i₁) (by lomega)
    have hp := O.pref_pref ((s (i₀ + i₁))⁻¹ * o)
    have e7 : (O.d + 1 : Nat) = 1 + O.d := Nat.add_comm _ _
    have f₃ : O.pref ((s (i₀ + i₁))⁻¹ * o) = (P₂ ++ wpow n.V 1) ++ wpow n.V O.d ++ T₂ := by
      rw [f₂, e7, wpow_add]
      simp only [List.append_assoc]
    have hp' := hp
    rw [f] at hp
    rw [f₃] at hp'
    obtain ⟨_, t1⟩ := hn.of_mark hp hq v
    have v₃ : n.vtx (q + n.p + O.d * n.p) * S.ev T₂ = o := by
      have e : q + n.p + O.d * (n.p : Int) = q + ((O.d + 1 : Nat) : Int) * n.p := by
        rw [Int.natCast_add, Int.add_mul]
        omega
      rw [e]
      exact v₂
    have hq2 : n.Phase (q + n.p) := by
      have := hq.add 1
      rw [Int.one_mul] at this
      exact this
    obtain ⟨l2, _⟩ := hn.of_mark hp' hq2 v₃
    have h1 := length_sg n.lab (by lomega : q + O.d * (n.p : Int) ≤ en)
    rw [t1, List.length_append]
    lomega
  rcases hs with ⟨hl, rfl⟩ | ⟨hl, _⟩
  · refine ⟨(O.pref ((C.pt u)⁻¹ * o)).length + 1, fun Y n q _ _ _ h => ?_⟩
    obtain ⟨T, hq, v, hp, i₀, hi⟩ := common n q h
    obtain ⟨P, f⟩ := hi i₀ (Nat.le_refl _)
    have f' : O.pref ((C.pt u)⁻¹ * o) = P ++ wpow n.V O.d ++ T := f
    have h1 := congrArg List.length f'
    rw [List.length_append] at h1
    exact ⟨T.length, by lomega, by lomega, q, T, hq, rfl, v, i₀, hi⟩
  · have hb' : s = (C.ln u).back := hb.resolve_left (fun h => h hl)
    subst hb'
    obtain ⟨e, r, hr⟩ := (C.ln u).exists_ray o
    refine ⟨r.length, fun Y n q lY ne w h => ?_⟩
    obtain ⟨T, hq, v, hp, hi⟩ := common n q h
    have h1 := Line.Shows.tail_lt hq (w.not_on C hl lY (Ne.symm ne) hq) hr v hi
    exact ⟨T.length, h1, by lomega, q, T, hq, rfl, v, hi⟩

end Scene

namespace Coord

variable {R : Ranks O} {α : Type} {C : Scene R α}

theorem std_at (C : Scene R α) (u : α) :
    ∃ s, C.At u s ∧ (¬ C.line u ∨ s = (C.ln u).back) := by
  by_cases h : C.line u
  · exact ⟨_, Or.inr ⟨h, Or.inl rfl⟩, Or.inr rfl⟩
  · exact ⟨_, Or.inl ⟨h, rfl⟩, Or.inl h⟩

end Coord

end Paths
