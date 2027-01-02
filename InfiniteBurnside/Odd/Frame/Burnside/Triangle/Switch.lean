import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Reach

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
# Two lines with laps of the same length

If a new display has the period length of the line being left, even its first lap cannot lie on that
line.
-/
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
namespace Line
variable {ℓ n : Line O}
theorem lap_inside {i : Nat} {q c : Int} {P R₀ Y : List A} (hq : n.Phase q)
    (hP : ℓ.back i * S.ev P = n.vtx q) (hWP : ℓ.W.length ≤ P.length) (hc : ℓ.pos i ≤ c)
    (hw0 : ℓ.W ++ sg ℓ.lab (ℓ.pos i) c ++ R₀ = P ++ wpow n.V 1 ++ Y)
    (hl : (P ++ wpow n.V 1).length ≤ (ℓ.W ++ sg ℓ.lab (ℓ.pos i) c).length) :
    ∃ c', Runs ℓ n c' q (1 * n.p) := by
  obtain ⟨M, hM, _⟩ := prefix_cut hw0.symm hl
  rw [List.append_assoc] at hM
  obtain ⟨M₁, hM₁, hM₂⟩ := prefix_cut hM hWP
  obtain ⟨x, hx⟩ : ∃ x : Nat, c = ℓ.pos i + x := ⟨(c - ℓ.pos i).toNat, by lomega⟩
  have hlen := congrArg List.length hM₂
  rw [hx, sg_eq_seg, length_seg] at hlen
  simp only [List.length_append, length_wpow, n.length_V] at hlen
  rw [hx, sg_eq_seg, hlen, seg_add, seg_add] at hM₂
  obtain ⟨a1, a2⟩ := List.append_inj hM₂ (length_seg _ _ _)
  obtain ⟨a3, _⟩ := List.append_inj a2 (by rw [length_seg, length_wpow, n.length_V])
  refine ⟨ℓ.pos i + M₁.length, ?_, ?_⟩
  · rw [ℓ.vtx_seg, a1, ← hP, hM₁, S.ev_append]
    unfold back
    group
  · rw [a3, Scene.Vis.seg_power n hq 1]

end Line

end Paths
