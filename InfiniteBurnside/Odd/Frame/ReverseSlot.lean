import InfiniteBurnside.Odd.Frame.DisplayWords

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}
    {ℓ Y : Line O} {a b x : Point C} {X : Observer C} {w : Int → A} {l r o t : Int} {v : Nat}
variable {s e q : Int} {U J P D H F Y : List A} {A₀ B₀ Z : G}

theorem reflect (O : Old S) (a b : G) :
    O.pref (b⁻¹*a) = S.winv (O.pref (a⁻¹*b)) := by
  rw [← O.pref_inv,mul_inv_rev,inv_inv]

theorem turn_over (L : Late R w v) : Late R (rv S.bar w) v := by
  have q : seg (rv S.bar w) 0 v = S.winv (seg w 0 v) := by
    rw [seg_rv,show (-0:Int)-v = 0+(-1)*(v:Int) by omega,seg_per L.per]
  refine ⟨L.v_pos,?_,?_,?_,?_⟩
  · intro i
    unfold rv
    rw [show -(i+v)-1 = -i-1-v by omega,L.per.sub]
  · rw [q];exact O.lap_inv _ L.lap
  · rw [q]
    intro h
    have := R.cur_inv _ h
    rw [S.winv_winv] at this
    exact L.later this
  · obtain ⟨B,T,y⟩ := L.occurs
    have h := y.inv
    simp only [S.winv_append,S.winv_wpow,List.append_assoc] at h
    exact ⟨S.winv T,S.winv B,by rw [q,List.append_assoc];exact h⟩

theorem Short.flip {g : Nat} (short : Short R w g) : Short R (rv S.bar w) g := by
  intro V cur i eq
  rw [seg_rv] at eq
  have h := congrArg S.winv eq
  rw [S.winv_winv,S.winv_wpow] at h
  apply short _ (R.cur_inv _ cur) (-i-↑(g*V.length))
  rwa [S.length_winv]

theorem Slot.flip (f : Slot R w v s e U J) :
    Slot R (rv S.bar w) v (v-e) (v-s) (S.winv U) (S.winv J) := by
  have e₀ := f.stop
  have len := f.len
  refine ⟨turn_over f.late,R.cur_inv _ f.cur,?_,?_,by have := f.fit;omega,
    by have := f.start;omega,?_,?_⟩
  · rw [S.length_winv,seg_rv,show -(v-e)-↑(O.d*U.length) = s+(-1)*(v:Int) by omega,
      seg_per f.late.per,f.power,S.winv_wpow]
  · rw [S.length_winv];omega
  · rw [S.length_winv,S.length_winv];exact len
  · rw [S.length_winv,seg_rv,show -(v-s)-↑J.length = e+(-2)*(v:Int) by omega,
      seg_per f.late.per,f.gap]

end Paths.Scene.Measure
