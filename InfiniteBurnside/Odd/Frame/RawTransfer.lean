import InfiniteBurnside.Odd.Frame.Departure

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X Y z : α} {e f q : Int} {n : Line O}
    {k : Nat} [Ungapped O]

omit [Ungapped O] in
/-- Keep the particular end of X, rather than existentially hiding it. -/
theorem redirect (lx : C.line X) (ly : C.line Y) (ne : X ≠ Y)
    (side : C.Way X n) (shown : Line.Shows (C.ln Y).back n q O.d (C.pt z))
    (raw : Dep (C.ln Y) (fun _ => C.pt z) f) :
    Dep (C.ln Y) n.rev.back f := by
  obtain ⟨e',j,he⟩ := C.dep_exists ly ne (side.at_end C lx)
  obtain ⟨i,h⟩ := raw
  obtain ⟨_,hz⟩ := h i (Nat.le_refl _)
  let l := j+(q+O.d*(n.p:Int)).toNat
  obtain ⟨_,r⟩ := he l (by unfold l;omega)
  have a := shown.redirect (Nat.le_refl _) (side.not_on C ly lx ne.symm shown.1)
    hz (j:=l) (by have := n.pos_le l;unfold l at *;omega) r
  exact ⟨j,by rw [a]; exact he⟩

end Paths.Scene.Measure
