import InfiniteBurnside.Odd.Frame.RawTransfer

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {s : Nat → G} {e f : Int}

abbrev Observer (C : Scene R α) := {X // C.line X}
abbrev Point (C : Scene R α) := {x // ¬ C.line x}

open Classical in
noncomputable def atRay (X : Observer C) (s : Nat → G) : Int :=
  if h : ∃ i, Dep (C.ln X.1) s i then h.choose else 0

noncomputable def atPoint (X : Observer C) (z : Point C) : Int :=
  atRay X (fun _ => C.pt z.1)

noncomputable def atLine (X Y : Observer C) : Int := atRay X (C.ln Y.1).back

noncomputable def raw (X : Observer C) (z : Point C) := (C.ln X.1).up (atPoint X z)
noncomputable def sight (X Y : Observer C) := (C.ln X.1).up (atLine X Y)

variable {X Y : Observer C} {a b z : Point C}

theorem point_ne (z : Point C) (X : Observer C) : z.1 ≠ X.1 :=
  fun e => z.2 (e.symm ▸ X.2)

theorem distinct (ne : X ≠ Y) : X.1 ≠ Y.1 := fun e => ne (Subtype.ext e)

theorem atRay_dep (X : Observer C) (h : ∃ i, Dep (C.ln X.1) s i) :
    Dep (C.ln X.1) s (atRay X s) := by rw [atRay,dif_pos h];exact h.choose_spec

theorem point_dep (X : Observer C) (z : Point C) :
    Dep (C.ln X.1) (fun _ => C.pt z.1) (atPoint X z) :=
  atRay_dep X (C.dep_exists X.2 (point_ne z X) (.inl ⟨z.2,rfl⟩))

theorem line_dep (ne : X ≠ Y) : Dep (C.ln X.1) (C.ln Y.1).back (atLine X Y) :=
  atRay_dep X (C.dep_exists X.2 (distinct ne.symm) (Coord.back_at Y.2))

variable (K : Policy C) [Ungapped O]

theorem budget {i : α} (ne : i ≠ X.1) (atI : C.At i s)
    (dep : Dep (C.ln X.1) s e) :
    (C.ln X.1).up e ≤ K.lap X.1 i ∧ K.lap X.1 i ≤ (C.ln X.1).up e + 2 * O.e := by
  have dd : (O.d : Int) = O.e + 1 := by unfold Old.d; omega
  obtain ⟨r,hr⟩ := Policy.opposite_dep X.2 ne atI
  have h := K.fullRange X.2 ne atI dep hr
  unfold Line.width at h
  omega

theorem point_cost (X : Observer C) (z : Point C) :
    raw X z ≤ K.lap X.1 z.1 ∧ K.lap X.1 z.1 ≤ raw X z + 2 * O.e :=
  budget K (point_ne z X) (.inl ⟨z.2,rfl⟩) (point_dep X z)

end Paths.Scene.Measure
