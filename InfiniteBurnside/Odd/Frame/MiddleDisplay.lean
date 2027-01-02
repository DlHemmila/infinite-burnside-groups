import InfiniteBurnside.Odd.Frame.BothEnds

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}

namespace Line
variable {b : G}

/-- The two extreme inequalities recorded by a long display. -/
theorem Shows.limits {k : Nat} {U : List A} (h : Shows ℓ.back n q k b)
    (src : Dep n.rev ℓ.back r) (dst : n.IsRay b e U) (hk : O.d ≤ k) :
    -r ≤ q ∧ q + k*n.p ≤ e := by
  obtain ⟨i,f⟩ := src
  obtain ⟨ph,j,hj⟩ := h
  obtain ⟨_,ar⟩ := f (i+j) (by omega)
  have full : n.Block (ℓ.back (i+j)) b q k := hj _ (by omega)
  have m : Shows (fun _ => ℓ.back (i+j)) n q k b := ⟨ph,0,fun _ _ => full⟩
  have t := (m.mono hk).2.choose_spec _ (Nat.le_refl _)
  have ph' := n.rev_phase (ph.add k)
  have m' : Shows (fun _ => b) n.rev (-(q+k*n.p)) k (ℓ.back (i+j)) :=
    ⟨ph',0,fun _ _ => full.flip ph⟩
  have t' := (m'.mono hk).2.choose_spec _ (Nat.le_refl _)
  have dst' : n.rev.rev.IsRay b e U := by rw [rev_rev]; exact dst
  have lim := ((block_iff dst' ar ph').mp t').1
  exact ⟨((block_iff ar dst ph).mp t).1, by omega⟩

end Line

end Paths
