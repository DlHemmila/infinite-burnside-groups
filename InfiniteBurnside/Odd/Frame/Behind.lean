import InfiniteBurnside.Odd.Frame.Lead

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

variable {A₀ B₀ Z : G} {H P V D U J : List A} {q : Int}

/-- The far point of the forward end lies beyond every fixed
forbidden fragment. The argument uses the actual suffix collar. -/
theorem behind_misses (cur : R.Cur ℓ.V)
    (st : Str O A₀ B₀ ℓ q O.d H) (le : H.length ≤ P.length) (ban : ¬OnLine R D) :
    ∃ j₀ : Nat, ∀ i, j₀ ≤ i → ¬ (P ++ D <+: O.pref (A₀⁻¹*ℓ.rev.back i)) := by
  obtain ⟨T,e⟩ := st.word
  have good := O.pref_pref (A₀⁻¹*B₀)
  rw [e,←List.append_assoc] at good
  obtain ⟨f,Y,y⟩ := ℓ.rev.exists_ray A₀
  obtain ⟨lo,pre⟩ := y.before_mark good st.phase (by rw [st.src];group)
  obtain ⟨m,g⟩ := y.reads
  refine ⟨m+(q+P.length+D.length).toNat,fun i hi => ?_⟩
  rintro ⟨F,bad⟩
  obtain ⟨_,r⟩ := g i (by omega)
  have high : q ≤ -ℓ.pos i := by have := ℓ.pos_le i;omega
  have eq : O.pref (A₀⁻¹*ℓ.rev.back i) = H ++ sg ℓ.lab q (-ℓ.pos i) ++ ℓ.Z := by
    have swap : O.pref (A₀⁻¹*ℓ.rev.back i) = S.winv (ℓ.rev.far i A₀) := by
      unfold Line.far
      rw [←O.pref_inv,mul_inv_rev,inv_inv]
    rw [swap,r,S.winv_append,S.winv_append,ℓ.rev_sg,S.winv_winv,ℓ.rev_W,S.winv_winv,
      ℓ.rev_pos,pre,sg_split _ lo high]
    simp only [List.append_assoc]
  apply ban (fragment cur le (bad.trans eq) _ high)
  have := length_sg ℓ.lab high
  have := ℓ.pos_le i
  omega

end Paths.Scene.Measure
