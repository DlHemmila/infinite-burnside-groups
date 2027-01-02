import InfiniteBurnside.Odd.Frame.LapAddress

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}
namespace Scene.Measure
variable {u v t : G} {i j h : Nat} {r : Int}
variable {Y : α}

theorem finite_one (C : Scene R α) (a b : G) :
    ∃ xs : List α, ∀ X, C.line X → OneOn C X a b → X ∈ xs := by
  let B := len O a b + 1
  let Q (i m : Nat) (X : α) := C.line X ∧ ∃ ℓ p j, C.Way X ℓ ∧ ℓ.p = m ∧ Track ℓ p 1 a b i j
  have uniq (i m : Nat) : ∃ xs : List α, ∀ X, Q i m X → X ∈ xs := by
    apply list_one
    rintro X Y ⟨x,ℓ,p,j,z,s,k⟩ ⟨y,n,q,j',w,t,l⟩
    apply Classical.byContradiction;intro ne
    exact Line.shorter R k.str.choose_spec.2.phase (ways_diff z w x y ne).1
      (same_lap k l (s.trans t.symm)) (by omega)
  have row (i : Nat) : ∃ xs : List α, ∀ X, (∃ m, m<B ∧ Q i m X) → X ∈ xs := by
    obtain ⟨xs,h⟩ := list_bound (Q i) (uniq i) B
    exact ⟨xs,fun X ⟨m,e,z⟩ => h X m e z⟩
  obtain ⟨xs,t⟩ := list_bound (fun i X => ∃ m, m<B ∧ Q i m X) row B
  refine ⟨xs,?_⟩
  rintro X x ⟨ℓ,p,i,j,w,k⟩
  have := k.len_eq
  exact t X i (by unfold B;omega) ⟨ℓ.p,by unfold B;omega,x,ℓ,p,j,w,rfl,k⟩

theorem Track.trimOf (h : Framed O) (f : Track ℓ p (O.e+k) a b i j)
    (pos : 0<k) (off : ∀ z, ¬ Track ℓ p 1 a u i z) :
    ∃ w, Track ℓ (p+O.e*ℓ.p) k u b w j := by
  obtain ⟨P,T,l,t,ph,e,r⟩ := f
  have de : O.d = O.e+1 := rfl
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  have eq : O.pref ((a⁻¹*u)*(u⁻¹*b)) = P ++ wpow ℓ.V O.d ++ (wpow ℓ.V n ++ T) := by
    rw [show (a⁻¹*u)*(u⁻¹*b)=a⁻¹*b by group,e,show O.e+(n+1)=O.d+n by omega,wpow_add]
    simp only [List.append_assoc]
  rcases h ℓ.V ℓ.lapV _ _ _ _ eq with ⟨z,L,F,_,front⟩|⟨W,y,F,_,back⟩
  · apply False.elim; apply off (z::F).length
    refine ⟨P,z::F,l,rfl,ph,?_,r⟩
    simpa only [wpow_succ,wpow_zero,List.append_nil,List.append_assoc] using front
  let Q := F ++ [y]
  have alt : O.pref (u⁻¹*b) = Q ++ (wpow ℓ.V (n+1) ++ T) := by
    rw [back,wpow_succ];unfold Q
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have src : ℓ.vtx (p+O.e*ℓ.p) = u*S.ev Q := by
    have one := Line.end_of ph e r
    have stop := O.ev_pref (u⁻¹*b)
    rw [alt,S.ev_append,S.ev_append (wpow ℓ.V (n+1)) T] at stop
    have pos : p+O.e*ℓ.p ≤ p+O.e*(ℓ.p:Int)+↑(n+1:Nat)*ℓ.p :=
      Int.le_add_of_nonneg_right (Int.mul_nonneg (by omega) (by omega))
    have add := ℓ.vtx_sg pos
    rw [ℓ.sg_phase (ph.add O.e) (n+1) rfl] at add
    have E : p + ↑(O.e+(n+1):Nat)*ℓ.p = p+O.e*(ℓ.p:Int)+↑(n+1:Nat)*ℓ.p := by
      rw [Int.natCast_add,Int.add_mul];omega
    rw [E,add] at one
    apply mul_right_cancel (b:=S.ev (wpow ℓ.V (n+1))*S.ev T)
    rw [←mul_assoc,one,mul_assoc,stop,mul_inv_left]
  exact ⟨_,Q,T,rfl,t,ph.add O.e,alt,src⟩

theorem Track.trim (h : Framed O) (x : C.Way X ℓ) (f : Track ℓ p (O.e+k) a b i j)
    (pos : 0<k) (off : ¬ OneOn C X a u) :
    ∃ w, Track ℓ (p+O.e*ℓ.p) k u b w j := by
  exact f.trimOf h pos (fun _ g => off ⟨_,_,_,_,x,g⟩)

theorem Track.trimEnd (h : Framed O) (x : C.Way X ℓ) (f : Track ℓ p (O.e+k) a b i j)
    (pos : 0<k) (off : ¬ OneOn C X b u) :
    ∃ w, Track ℓ p k a u i w := by
  obtain ⟨w,r⟩ := f.rev.trim h x.rev pos off
  have t := r.rev
  rw [Line.rev_rev,Line.rev_p,show -(-(p+↑(O.e+k:Nat)*ℓ.p)+O.e*ℓ.p+(k:Int)*ℓ.p) = p by
    rw [Int.natCast_add,Int.add_mul];omega] at t
  exact ⟨_,t⟩

/-- Strict quadrilateral equality, without a bound on the length
of the two transverse paths. -/
theorem Track.parallelogram {r : Nat} (pr : O.d ≤ r) (h : Framed O)
    (x : C.Way X ℓ) (f : Track ℓ p (O.e+(O.e+r)) a b i j)
    (off : ¬ OneOn C X a u) (off' : ¬ OneOn C X b v) :
    len O a v + len O u b = len O a b + len O u v := by
  have d0 := O.d_pos
  obtain ⟨m,s⟩ := f.trim (k:=O.e+r) h x (by omega) off
  obtain ⟨l,t⟩ := f.trimEnd (k:=O.e+r) h x (by omega) off'
  obtain ⟨r',w⟩ := s.trimEnd (k:=r) h x (by omega) off'
  obtain ⟨j',z⟩ := t.trim (k:=r) h x (by omega) off
  have := w.unique z pr
  have := s.len_eq; have := t.len_eq;have := f.len_eq;have := w.len_eq;have := z.len_eq
  simp only [Nat.add_mul] at *
  omega

end Scene.Measure
end Paths
