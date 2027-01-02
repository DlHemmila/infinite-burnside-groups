import InfiniteBurnside.Odd.Frame.LocalPrice

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Line

/-- Distance from the reference point of a source to the target along a preferred path. -/
def lengthAt (ℓ : Line O) (i : Nat) (u : G) : Int :=
  ((ℓ.far i u).length : Int) - ℓ.W.length + ℓ.pos i

theorem Run.measure (ρ : Run ℓ n) {q : Int} {z : G} {a : Int} {T : List A}
    (r : IsRay n z a T) (v : Shows ℓ.back n q O.d z) :
    ∃ i₀, ∀ i, i₀ ≤ i → ℓ.lengthAt i z =
      ρ.at q + (wpow n.V O.d).length + (sg n.lab (q + O.d * n.p) a ++ T).length := by
  obtain ⟨ph, i₀, h⟩ := v
  refine ⟨i₀ + ρ.i₁, fun i hi => ?_⟩
  obtain ⟨P,U,f,b⟩ := h i (by omega)
  have hp := O.pref_pref ((ℓ.back i)⁻¹ * z)
  rw [f] at hp
  have tail := (r.of_mark hp ph b).2
  have src := mark_source ph f b
  have src' : n.vtx q * (S.ev P)⁻¹ = ℓ.back i := by rw [← src]; group
  obtain ⟨l,rp⟩ := ρ.mark i q P U (by omega) ph hp src'
  have len := ρ.len_to (i := i) (by omega) l
  unfold lengthAt far
  rw [f, rp, ← tail, List.length_append, List.length_append]
  omega

/-- Two sightings of the same oriented mark give an exact difference, even
when the original destinations are represented by sequences. -/
def Offset (ℓ m : Line O) (s : Nat → G) (k : Int) : Prop :=
  ∃ j₀, ∀ j, j₀ ≤ j → ∃ i₀, ∀ i, i₀ ≤ i → ℓ.lengthAt i (s j) - m.lengthAt i (s j) = k

theorem Offset.cancel {a b : Int} (h₁ : Offset ℓ m s a) (h₂ : Offset m ℓ s b) : a + b = 0 := by
  obtain ⟨j₁,h₁⟩ := h₁
  obtain ⟨j₂,h₂⟩ := h₂
  obtain ⟨i₁,f⟩ := h₁ (j₁+j₂) (by omega)
  obtain ⟨i₂,g⟩ := h₂ (j₁+j₂) (by omega)
  have := f (i₁+i₂) (by omega)
  have := g (i₁+i₂) (by omega)
  omega

theorem Run.offset (ρ : Run ℓ n) (τ : Run m n) {q : Int}
    (v : ∃ j₀, ∀ j, j₀ ≤ j → Shows ℓ.back n q O.d (s j) ∧ Shows m.back n q O.d (s j)) :
    Offset ℓ m s (ρ.at q - τ.at q) := by
  obtain ⟨j₀,v⟩ := v
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨a,T,r⟩ := n.exists_ray (s j)
  obtain ⟨i₁,f⟩ := ρ.measure r (v j hj).1
  obtain ⟨i₂,g⟩ := τ.measure r (v j hj).2
  refine ⟨i₁+i₂,fun i hi => ?_⟩
  rw [f i (by omega),g i (by omega)]
  omega

end Line
end Paths
