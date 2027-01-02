import InfiniteBurnside.Odd.Frame.Burnside.Reading.Splice

set_option autoImplicit false

/-!
# Five laps of a later line, read from one end of a line

`Seen R ℓ w v g z β`: the paths from far back on `ℓ` to `z` show the periodic word `w` from the entry
`β` on, which lies in the first two laps. If `β` is not 0, they come from a branch without a mark.
-/
namespace Paths.Scene
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α}
  {w : Int → A} {v : Nat}

open Words (Per)

/-- A reading from the designated end, with its entry and branch data. -/
structure Seen (R : Ranks O) (ℓ : Line O) (w : Int → A) (v : Nat) (g z : G) (β : Int) : Prop where
  rd : Rd ℓ w v g z β
  β_nonneg : 0 ≤ β
  β_le : β ≤ 2 * v
  seen : ∀ U, R.Cur U → ∀ y, (v : Int) ≤ y → y + ((O.d * U.length : Nat) : Int) ≤ 5 * v →
    seg w y (O.d * U.length) = wpow U O.d → β ≤ y + ((O.d * U.length : Nat) : Int)
  early : β = 0 ∨ ∃ e D K, ℓ.IsRay z e (D ++ K) ∧ (O.Free D ∧ ℓ.LastRest z D K) ∧
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Q T,
      ℓ.far i z = Q ++ sg w β (5 * v) ++ T ∧
      ℓ.back i * S.ev Q = g * S.ev (sg w 0 β) ∧ K.length ≤ (sg w β (5 * v)).length + T.length
  off : β ≠ 0 → ∀ q y, ℓ.Phase q → (v : Int) ≤ y → y + O.d * ℓ.p ≤ 5 * v →
    seg w y (O.d * ℓ.p) = wpow ℓ.V O.d → ℓ.vtx q ≠ g * S.ev (sg w 0 y)

theorem Seen.direct {ℓ : Line O} {g z : G} (h : Rd ℓ w v g z 0) :
    Seen R ℓ w v g z 0 :=
  ⟨h, Int.le_refl _, by omega, fun _ _ _ _ _ _ => by omega, .inl rfl,
    fun nonzero => (nonzero rfl).elim⟩

end Paths.Scene
