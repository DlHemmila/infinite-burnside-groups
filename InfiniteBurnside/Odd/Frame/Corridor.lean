import InfiniteBurnside.Odd.Frame.PhaseGrid

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Scene
open Clock Tight
namespace Policy

variable (K : Policy C) [Ungapped O]

omit [Ungapped O] in
theorem shown_cut {a : Nat} (lx : C.line X) (m : C.Dir X) (dim : O.d ≤ a) {q : Int}
    (vis : ∃ j₀, ∀ j, j₀ ≤ j → Line.Shows (C.ln X).back m.val q a (s j)) :
    Line.Agree (C.ln X) s m.e.val ((tree lx).cut m a) := by
  obtain ⟨j,v⟩ := vis
  have mark := (v j (by omega)).1
  obtain ⟨lo,g⟩ := (m.run lx).of_shows (s:=s) dim (q:=q) ⟨j,v⟩
  have less : (m.run lx).q ≤ q := m.1.up_le_phase mark lo
  apply g.mono
  change (m.run lx).at (m.run lx).q + (a:Int) * m.1.p ≤ _
  unfold Line.Run.at; omega

omit [Ungapped O] in
theorem freeze (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) (zx : Z ≠ X)
    (tz : C.At Z s) (h : C.Displays X Y K.top s) : K.cash X Y = K.cash X Z := by
  obtain ⟨n,q,w,j,r⟩ := h
  let m : C.Dir X := ⟨n,Y,ly,xy.symm,w⟩
  rw [K.eval lx xy.symm (w.at_end C ly), K.eval lx zx tz]
  symm
  apply (K.good lx).freeze _ m
  exact shown_cut lx m (a := K.top) (q:=q) (by have := K.low_ge; have := K.top_ge; omega) ⟨j,r⟩

end Policy
end Scene
end Paths
