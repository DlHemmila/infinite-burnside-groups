import InfiniteBurnside.Odd.Frame.CrossMarks
import InfiniteBurnside.Odd.Frame.RidgeLast
import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.InFrame
import InfiniteBurnside.Odd.Frame.Row

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}
namespace Scene.Measure
variable {Y : α}
variable {u v t : G} {i j h : Nat} {r : Int}

/-- A full-period address in a finite path. The two offsets count
letters from either end, so reversal exchanges them exactly. -/
def Track (ℓ : Line O) (p : Int) (k : Nat) (a b : G) (i j : Nat) : Prop :=
  ∃ J T : List A, J.length = i ∧ T.length = j ∧ ℓ.Phase p ∧
    O.pref (a⁻¹*b) = J ++ (wpow ℓ.V k ++ T) ∧ ℓ.vtx p = a*S.ev J

def len (O : Old S) (a b : G) := (O.pref (a⁻¹*b)).length

theorem Track.len_eq (x : Track ℓ p k a b i j) : len O a b = i + k*ℓ.p + j := by
  obtain ⟨J,T,rfl,rfl,_,e,_⟩ := x
  unfold len;rw [e,List.length_append,List.length_append,length_wpow,ℓ.length_V]
  omega

theorem Track.str (x : Track ℓ p k a b i j) :
    ∃ J : List A, J.length = i ∧ Str O a b ℓ p k J := by
  obtain ⟨J,T,ji,_,ph,e,r⟩ := x
  exact ⟨J,ji,ph,⟨T,e⟩,r⟩

theorem Track.rev (x : Track ℓ p k a b i j) :
    Track ℓ.rev (-(p+(k:Int)*ℓ.p)) k b a j i := by
  obtain ⟨J,T,ji,tj,ph,e,r⟩ := x
  have w := Str.rev ph e r
  refine ⟨S.winv T,S.winv J,by rw [S.length_winv,tj],by rw [S.length_winv,ji],w.phase,?_,w.src⟩
  rw [show b⁻¹*a=(a⁻¹*b)⁻¹ by group,O.pref_inv,e,S.winv_append,S.winv_append,
    S.winv_wpow,Line.rev_V,List.append_assoc]

theorem Track.translated (x : Track ℓ p k a b i j) (y : Line.Trans t ℓ m r) :
    Track m (p-r*ℓ.p) k (t*a) (t*b) i j := by
  obtain ⟨J,T,ji,tj,ph,e,r'⟩ := x
  refine ⟨J,T,ji,tj,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := ph
    exact ⟨z-r,by rw [y.p,Int.sub_mul,hz]⟩
  · rw [y.V,show (t*a)⁻¹*(t*b)=a⁻¹*b by group];exact e
  rw [y.vtx,Int.sub_add_cancel,r',mul_assoc]

theorem Track.unique {i' j' : Nat} (x : Track ℓ p k a b i j) (y : Track ℓ p k a b i' j')
    (h : O.d ≤ k) : i=i' := by
  obtain ⟨P,r,z⟩ := x.str
  obtain ⟨Q,t,w⟩ := y.str
  obtain ⟨A₀,e⟩ := (z.mono h).word
  obtain ⟨B₀,f⟩ := (w.mono h).word
  have u := O.pref_pref (a⁻¹*b)
  have v := u
  rw [e,←List.append_assoc] at u
  rw [f,←List.append_assoc] at v
  have same := Old.Pref.eq_before ℓ.lapV u v (mul_left_cancel (z.src.symm.trans w.src))
  rw [same] at r;exact r.symm.trans t

def OneOn (C : Scene R α) (X : α) (a b : G) : Prop :=
  ∃ ℓ p i j, C.Way X ℓ ∧ Track ℓ p 1 a b i j

theorem OneOn.rev (x : OneOn C X a b) : OneOn C X b a := by
  obtain ⟨ℓ,p,i,j,e,f⟩ := x;exact ⟨_,_,_,_,e.rev,f.rev⟩

theorem ways_diff (x : C.Way X ℓ) (y : C.Way Y m)
    (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) : ℓ.Differ m := by
  have d := C.differ X Y lx ly xy
  rcases x with rfl|rfl <;> rcases y with rfl|rfl
  · exact d
  · exact d.rev_right
  · exact d.rev_left
  · exact d.rev_left.rev_right

theorem same_lap {j' : Nat} (x : Track ℓ p 1 a b i j) (y : Track m q 1 a b i j')
    (e : ℓ.p = m.p) : ℓ.Runs m p q ℓ.p := by
  obtain ⟨P,T,s,_,f,l,r⟩ := x
  obtain ⟨Q,D,h,_,g,z,u⟩ := y
  obtain ⟨eq,t⟩ := List.append_inj (l.symm.trans z) (by omega)
  rw [Str.interval f,Str.interval g,Nat.one_mul,Nat.one_mul,←e] at t
  exact ⟨by rw [r,eq,u],(List.append_inj t (by rw [length_seg,length_seg])).1⟩

end Scene.Measure
end Paths
