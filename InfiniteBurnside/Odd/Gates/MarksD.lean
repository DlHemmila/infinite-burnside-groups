import InfiniteBurnside.Odd.Frame.RootTranslate

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! # Transport through two marks at any phases

A variant of `Run.splice_shift` with a free phase
on both runs. -/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
namespace Line
variable {ℓ n n' : Line O} {s₁ s₂ : Nat → G} {t : G}

/-- A path that passes the specified mark of the run on `n`, with a prefix that does not
depend on the destination. -/
theorem Run.mark_after (ρ : Run ℓ n) {j0 : Int} (ph : n.Phase j0) (hs : ρ.s ≤ j0) {s : Nat → G}
    (h : Agree ℓ s n.rev.back (ρ.at (j0 + O.d * n.p))) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ T,
      ℓ.far i (s j) = (ρ.U i ++ sg n.lab ρ.s j0) ++ wpow n.V O.d ++ T := by
  obtain ⟨j₀, hr⟩ := ρ.read (by lomega : ρ.s ≤ j0 + O.d * n.p) h (Int.le_refl _)
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨i₀, hr⟩ := hr j hj
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨T, f⟩ := hr i hi
  exact ⟨T, by rw [f, ρ.split_mark ph hs]⟩

/-- Paths which pass a mark of `n` agree as far as the translated ones after the
translated mark. -/
theorem splice_marks (ρ : Run ℓ n) (τ : Run ℓ n') {q₀ q' : Int} (ph₀ : n.Phase q₀) (hs₀ : ρ.s ≤ q₀)
     (ph : n'.Phase q') (ht : τ.s ≤ q')
    (hV : n'.V = n.V)
    (hv : n'.vtx q' = t * n.vtx q₀) {v c : Int} (hat : τ.at q' = ρ.at q₀ + v)
    (h₁ : Agree ℓ s₁ n.rev.back (ρ.at (q₀ + O.d * n.p)))
    (h₂ : Agree ℓ s₂ n.rev.back (ρ.at (q₀ + O.d * n.p)))
    (hc : ρ.at (q₀ + O.d * n.p) ≤ c) :
    Agree ℓ s₁ s₂ c ↔ Agree ℓ (fun j => t * s₁ j) (fun j => t * s₂ j) (c + v) := by
  have hs := hs₀
  have hp : n'.p = n.p := by rw [← n'.length_V, hV, n.length_V]
  have lm : (wpow n.V O.d).length = O.d * n.p := by rw [length_wpow, n.length_V]
  have em : ((O.d * n.p : Nat) : Int) = O.d * n.p := Int.natCast_mul _ _
  -- the translated paths
  have far : ∀ s : Nat → G, Agree ℓ s n.rev.back (ρ.at (q₀ + O.d * n.p)) →
      ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ T,
        ℓ.far i (s j) = ((ρ.U i ++ sg n.lab ρ.s q₀) ++ wpow n.V O.d) ++ T ∧
        ℓ.far i (t * s j) = ((τ.U i ++ sg n'.lab τ.s q') ++ wpow n.V O.d) ++ T := by
    intro s h
    obtain ⟨j₀, r⟩ := ρ.mark_after ph₀ hs₀ h
    obtain ⟨j₁, r'⟩ := τ.mark_after ph ht (Agree.refl ℓ n'.rev.back _)
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨i₀, r⟩ := r j hj
    obtain ⟨i₁, r'⟩ := r' j₁ (Nat.le_refl _)
    refine ⟨i₀ + i₁ + ρ.i₁ + τ.i₁, fun i hi => ?_⟩
    obtain ⟨T, f⟩ := r i (by omega)
    obtain ⟨T', f'⟩ := r' i (by omega)
    refine ⟨T, f, ?_⟩
    have p := ℓ.far_pref i (s j)
    have p' := ℓ.far_pref i (n'.rev.back j₁)
    rw [f] at p
    rw [f', hV] at p'
    have q := Old.Pref.splice n.lapV p' p (Nat.le_refl O.d)
    apply ℓ.far_eq q
    have e1 := ρ.src_at (i := i) (by omega) hs
    have e2 := τ.src_at (i := i) (by omega) ht
    have e3 := O.ev_pref ((ℓ.back i)⁻¹ * s j)
    have e4 : O.pref ((ℓ.back i)⁻¹ * s j) = _ := f
    rw [e4, List.append_assoc, S.ev_append] at e3
    have e5 : S.ev ℓ.W * ((ℓ.vtx (ℓ.pos i))⁻¹ * (t * s j)) = (ℓ.back i)⁻¹ * (t * s j) := by
      unfold back; group
    rw [e5]
    apply mul_left_cancel (a := ℓ.back i)
    rw [mul_inv_left, List.append_assoc, S.ev_append, ← mul_assoc, e2, hv, ← e1, mul_assoc,
      mul_assoc, e3, mul_inv_left]
  obtain ⟨a₁, F₁⟩ := far s₁ h₁
  obtain ⟨a₂, F₂⟩ := far s₂ h₂
  have cut : ∀ i, ρ.i₁ + τ.i₁ + (-c).toNat + (-(c + v)).toNat ≤ i → ∃ r : Nat,
      ℓ.idx i c = ((ρ.U i ++ sg n.lab ρ.s q₀) ++ wpow n.V O.d).length + r ∧
      ℓ.idx i (c + v) = ((τ.U i ++ sg n'.lab τ.s q') ++ wpow n.V O.d).length + r := by
    intro i hi
    have l1 := ρ.len_to (i := i) (by omega) hs
    have l2 := τ.len_to (i := i) (by omega) ht
    refine ⟨(c - ρ.at (q₀ + O.d * n.p)).toNat, ?_, ?_⟩
    · rw [List.length_append (bs := wpow n.V O.d), lm]
      unfold idx
      unfold Run.at at *
      omega
    · rw [List.length_append (bs := wpow n.V O.d), lm]
      unfold idx
      unfold Run.at at *
      omega
  constructor
  · rintro ⟨j₀, H⟩
    refine ⟨j₀ + a₁ + a₂, fun j hj => ?_⟩
    obtain ⟨b₁, F₁⟩ := F₁ j (by omega)
    obtain ⟨b₂, F₂⟩ := F₂ j (by omega)
    obtain ⟨i₀, H⟩ := H j (by omega)
    refine ⟨i₀ + b₁ + b₂ + (ρ.i₁ + τ.i₁ + (-c).toNat + (-(c + v)).toNat), fun i hi => ?_⟩
    obtain ⟨T₁, x₁, y₁⟩ := F₁ i (by omega)
    obtain ⟨T₂, x₂, y₂⟩ := F₂ i (by omega)
    obtain ⟨r, k1, k2⟩ := cut i (by omega)
    have := H i (by omega)
    rw [x₁, x₂, take_beyond k1] at this
    show (ℓ.far i (t * s₁ j)).take _ = (ℓ.far i (t * s₂ j)).take _
    rw [y₁, y₂, take_beyond k2]
    exact this
  · rintro ⟨j₀, H⟩
    refine ⟨j₀ + a₁ + a₂, fun j hj => ?_⟩
    obtain ⟨b₁, F₁⟩ := F₁ j (by omega)
    obtain ⟨b₂, F₂⟩ := F₂ j (by omega)
    obtain ⟨i₀, H⟩ := H j (by omega)
    refine ⟨i₀ + b₁ + b₂ + (ρ.i₁ + τ.i₁ + (-c).toNat + (-(c + v)).toNat), fun i hi => ?_⟩
    obtain ⟨T₁, x₁, y₁⟩ := F₁ i (by omega)
    obtain ⟨T₂, x₂, y₂⟩ := F₂ i (by omega)
    obtain ⟨r, k1, k2⟩ := cut i (by omega)
    have : (ℓ.far i (t * s₁ j)).take _ = (ℓ.far i (t * s₂ j)).take _ := H i (by omega)
    rw [y₁, y₂, take_beyond k2] at this
    rw [x₁, x₂, take_beyond k1]
    exact this

end Line
end Paths
