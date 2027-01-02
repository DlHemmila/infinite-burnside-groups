import InfiniteBurnside.Odd.Frame.CutTwelve

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

variable {A₀ B₀ : G} {P D : List A} {k E : Int}

/-- Coordinate of a point destination measured from the starting end.
It is independent of how far back the representative of the end is taken. -/
def Ends (ℓ : Line O) (b : G) (E : Int) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ((ℓ.far i b).length:Int) = ℓ.W.length+(E-ℓ.pos i)

theorem ends_at (ℓ : Line O) (b : G) : ∃ E, Ends ℓ b E := by
  obtain ⟨e,R,ray⟩ := ℓ.exists_ray b
  obtain ⟨i₀,h⟩ := ray.reads
  refine ⟨e+R.length,i₀,fun i hi => ?_⟩
  obtain ⟨low,eq⟩ := h i hi
  rw [eq,List.length_append,List.length_append,Int.natCast_add,Int.natCast_add,length_sg _ low]
  omega

theorem Common.strip (c : Common ℓ A₀ B₀ k) (len : Ends ℓ B₀ (o+r+D.length))
    (base : O.pref (A₀⁻¹*B₀) = P ++ sg w l r ++ D)
    {x : Int} (start : l ≤ x) (end' : x ≤ r) (le : k ≤ o+x) :
    Strip ℓ (fun _ => B₀) w o x r := by
  obtain ⟨ic,h⟩ := c
  obtain ⟨il,h'⟩ := len
  rw [sg_split w start end',←List.append_assoc,List.append_assoc (P++sg w l x)] at base
  refine ⟨0,fun _ _ => ⟨ic+il,fun i hi => ?_⟩⟩
  obtain ⟨Q,Y,f,n,U,u⟩ := h i (by omega)
  have size := h' i (by omega)
  rw [f,List.length_append] at size
  have S' := length_sg w end'
  obtain ⟨L,b,_⟩ := suffix_cut (u.trans base) (by rw [List.length_append];omega)
  refine ⟨Q++L,D,?_,?_⟩
  · simp only [f,b,List.append_assoc]
  · rw [List.length_append]
    rw [b,List.length_append,List.length_append] at size
    omega

theorem Strip.slide (read : Strip ℓ a w o l r) (per : Words.Per w v) (j : Int) :
    Strip ℓ a w (o+j*v) (l-j*v) (r-j*v) := by
  obtain ⟨j₀,h⟩ := read
  refine ⟨j₀,fun b hb => ?_⟩
  obtain ⟨i₀,g⟩ := h b hb
  refine ⟨i₀,fun i hi => ?_⟩
  obtain ⟨P,Q,f,len⟩ := g i hi
  refine ⟨P,Q,?_,by omega⟩
  have same : sg w l r = sg w (l-j*v) (r-j*v) := by
    unfold sg
    rw [show r-j*v-(l-j*v) = r-l by omega]
    simpa only [Int.sub_add_cancel] using seg_per per (l-j*v) j (r-l).toNat
  rwa [← same]

end Paths.Scene.Measure
