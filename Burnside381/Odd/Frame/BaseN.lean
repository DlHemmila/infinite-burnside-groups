import Burnside381.Odd.Frame.Chain111
import Burnside381.Odd.Frame.Ridge111
import Burnside381.Odd.Frame.GateBound
import Burnside381.Odd.Frame.TranslateLap

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Short names for the prices and turns of `Chain111`, and when a price gap shows laps -/

namespace Paths.Scene.Policy.SafeN
open Tight
open Paths.Scene.Measure (Narrow)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} [Ungapped O] [Narrow O]
variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) (hn : Room O.d n)

noncomputable abbrev coord : Sharp.Proj (Obj R) := Safe111.coord r₀ markSize n hn
noncomputable abbrev turns (odd : n % 2 = 1) : Sharp.Rot (coord r₀ markSize n hn) :=
  Safe111.turns r₀ markSize n hn odd

theorem _root_.Paths.Scene.Measure.roomy {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} (hn : Room O.d n) :
    5 * (O.d + 6 + (safePolicy (allScene r₀) d).top : Int) < 2 * n := by
  rw [safe_top]; exact hn.five

theorem coord_move {t : G} {X : Obj R} (hX : IsLine X) {u : Int}
    (h : Line.Trans t ((allScene r₀).ln X) ((allScene r₀).ln (act t X)) u) {z : Obj R} (hz : z ≠ X) :
    (coord r₀ markSize n hn).p (act t X) (act t z) = (coord r₀ markSize n hn).p X z - 20100 * u :=
  Safe111.coord_move r₀ markSize n _ hX h hz

theorem lift (odd : n % 2 = 1) (o z : G) :
    ∃ t, (turns r₀ markSize n hn odd).Orbit (.point z) t ∧ (coord r₀ markSize n hn).Tight (.point o) t ∧
      ∀ s, (turns r₀ markSize n hn odd).Orbit (.point z) s → (coord r₀ markSize n hn).Tight (.point o) s → s = t :=
  Safe111.lift r₀ markSize n _ odd o z

end Paths.Scene.Policy.SafeN

namespace Paths.Scene.Measure
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}

/-- `k + d + 7` laps in price show `k` laps. -/
theorem showsN [Ungapped O] [Narrow O] (K : Policy C) (X : Observer C) (U V : Point C) {k : Nat} (big : O.d ≤ k)
    (far : 20100 * (k + O.d + 6 : Int) < Tight.dst (K.grid X.val U.val) (K.grid X.val V.val)) :
    ∃ ℓ p i j, C.Way X.val ℓ ∧ Track ℓ p k (C.pt U.val) (C.pt V.val) i j := by
  have c1 : raw X U ≤ K.lap X.1 U.1 ∧ K.lap X.1 U.1 ≤ raw X U + (O.d + 3) := (views111 K).cost X U
  have c2 : raw X V ≤ K.lap X.1 V.1 ∧ K.lap X.1 V.1 ≤ raw X V + (O.d + 3) := (views111 K).cost X V
  unfold Policy.grid Tight.dst at far
  let L := C.ln X.val
  by_cases less : raw X U < raw X V
  · have h := block3 (X := X) (a := U) (b := V) (k := k) (i := raw X U + 3) big (Int.le_refl _) (by omega)
    obtain ⟨i, j, e⟩ := tracked (show L.Phase ((raw X U + 3)*L.p) from ⟨_, rfl⟩) h
    exact ⟨L, _, i, j, .inl rfl, e⟩
  have h := block3 (X := X) (a := V) (b := U) (k := k) (i := raw X V + 3) big (Int.le_refl _) (by omega)
  obtain ⟨i, j, e⟩ := tracked (show L.Phase ((raw X V + 3)*L.p) from ⟨_, rfl⟩) h
  exact ⟨L.rev, _, j, i, .inr rfl, e.rev⟩

/-- `top + 2 e + d + 7` laps in price show `top + 2 e` laps. -/
theorem showN [Ungapped O] [Narrow O] (K : Policy C) (X : Observer C)
    (U V : Point C) (far : 20100 * (K.top + 2 * O.e + O.d + 6 : Int) < Tight.dst (K.grid X.val U.val) (K.grid X.val V.val)) :
    ∃ ℓ p i j, C.Way X.val ℓ ∧ Track ℓ p (O.e+(O.e+K.top)) (C.pt U.val) (C.pt V.val) i j :=
  showsN K X U V (by have := K.low_ge; have := K.top_ge; omega) (by omega)

end Paths.Scene.Measure
