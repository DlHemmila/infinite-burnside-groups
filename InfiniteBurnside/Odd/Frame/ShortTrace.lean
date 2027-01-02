import InfiniteBurnside.Odd.Frame.ShortBefore

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

variable {s e : Int} {U J : List A} {z u : C.Dest X}

theorem Strip.initial (read : Strip ℓ a w o l r) (hx : R.Cur ℓ.V)
    {x y : Int} (dep : Dep ℓ a t) (lo : l ≤ x) (hi : y ≤ r) (h : o+y ≤ t) :
    Straight R w x y := by
  obtain ⟨j₀,F⟩ := read
  obtain ⟨j₁,H⟩ := dep
  obtain ⟨i₀,M⟩ := F (j₀+j₁) (by omega)
  obtain ⟨D,rD⟩ := H (j₀+j₁) (by omega)
  obtain ⟨i₁,L⟩ := rD.reads
  refine ⟨ℓ,o,hx,fun j hj hj' => ?_⟩
  let i := i₀+i₁+(-(o+x)).toNat
  obtain ⟨P,T,f,len⟩ := M i (by unfold i;omega)
  obtain ⟨_,g⟩ := L i (by unfold i;omega)
  have q : seg ℓ.lab (o+j) 1 = seg w j 1 := by
    have := ℓ.pos_le i
    apply mid (g.symm.trans f) <;> unfold i at * <;> omega
  rw [seg_succ,seg_succ] at q
  exact (List.cons.inj q).1

theorem Slot.depart (f : Slot R w v s e U J) (hX : C.line X)
    (read : Strip (C.ln X) z.val w o l r)
    (entry : l ≤ s) (reach : s+v+U.length ≤ r) :
    (tree hX).D z < o+s+v+U.length := by
  apply Int.lt_of_not_ge
  intro bad
  apply (end_lap f.late f.cur f.power f.stop f.start f.fit).1
  have dep : Dep (C.ln X) z.val ((tree hX).D z) := (z.dep hX).choose_spec
  exact read.initial (C.cur X hX) dep entry reach (by omega)

end Paths.Scene.Measure
