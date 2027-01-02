import InfiniteBurnside.Odd.Frame.Jump
import InfiniteBurnside.Odd.Frame.Burnside.Reading.ChangeEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# A reading with its vertex

`Pinned`: the paths to a destination show the later laps at a fixed place. `Pinned.agree`: then they agree
up to the end of the fifth lap with every path that shows these laps. `Located` collects what is known
about such a reading.
-/
namespace Paths.Scene
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α}
  {w : Int → A} {v : Nat}

open Words (Per)

/-- The reading remembers its vertex as well as the letters. -/
def Pinned (_ : C.line X) (s : C.Dest X) (w : Int → A) (v : Nat) (o β : Int) (g : G) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Q T,
    (C.ln X).far i (s.1 j) = Q ++ sg w β (5 * v) ++ T ∧
      (Q.length : Int) = (C.ln X).W.length + (o + β - (C.ln X).pos i) ∧
      (C.ln X).back i * S.ev Q = g * S.ev (sg w 0 β)

/-- In a direct reading from zero the entire visible part after lap one is off X.
This strengthens the off-line clause in Vis, including when β equals v. -/
def FreeStart (hX : C.line X) (s : C.Dest X) (v : Nat) (o β : Int) : Prop :=
  ∀ q, (C.ln X).Phase q → o + v ≤ q → o + β ≤ q → ¬ q + O.d * (C.ln X).p ≤ (tree hX).D s

def Sees (R : Ranks O) (ℓ : Line O) (w : Int → A) (v : Nat) (g : G) (s : Nat → G) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ β, Seen R ℓ w v g (s j) β

theorem Pinned.agree {hX : C.line X} {s : C.Dest X} {g : G} {o β : Int}
    (pin : Pinned hX s w v o β g) (L : Late R w v) (lo : 0 ≤ β) (hi : β ≤ 2 * v)
    {t : Nat → G} (ht : Sees R (C.ln X) w v g t) :
    Line.Agree (C.ln X) s.1 t (o + 5 * v) := by
  obtain ⟨j₁, h₁⟩ := pin
  obtain ⟨j₂, h₂⟩ := ht
  refine ⟨j₁ + j₂, fun j hj => ?_⟩
  obtain ⟨i₁, path⟩ := h₁ j (by omega)
  obtain ⟨β', hz⟩ := h₂ j (by omega)
  obtain ⟨i₂, read⟩ := hz.rd
  refine ⟨i₁ + i₂, fun i hi' => ?_⟩
  obtain ⟨Q, T, f, len, e⟩ := path i (by omega)
  obtain ⟨Q', T', f', e'⟩ := read i (by omega)
  rw [f, L.share lo hi hz.β_nonneg hz.β_le f e f' e']
  apply take_same
  have := length_sg w (by omega : β ≤ 5 * (v : Int))
  rw [List.length_append]
  unfold Line.idx
  omega

/-- The comparison only uses the view and pin. The short triangle also
uses the branch and the absence of a mark beyond lap one. -/
structure Located (hX : C.line X) (s : C.Dest X) (w : Int → A) (v : Nat)
    (o β : Int) (g : G) : Prop where
  nonneg : 0 ≤ β
  view : Vis hX s w v o β
  pin : Pinned hX s w v o β g
  branch : CleanBranch hX s v o β
  free : FreeStart hX s v o β

end Paths.Scene
