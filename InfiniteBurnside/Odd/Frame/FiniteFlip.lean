import InfiniteBurnside.Odd.Frame.PeriodicTrim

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

theorem Track.block (x : Track ℓ p k a b i j) : ℓ.Block a b p k := by
  obtain ⟨P,T,_,_,ph,e,r⟩ := x
  exact ⟨P,T,by rw [List.append_assoc];exact e,Line.end_of ph e r⟩

theorem tracked (ph : ℓ.Phase p) (s : ℓ.Block a b p k) :
    ∃ i j, Track ℓ p k a b i j := by
  obtain ⟨P,x,⟨D,e⟩,r⟩ := Str.of_shows (show Line.Shows (fun _ => a) ℓ p k b from
    ⟨ph,0,fun _ _ => s⟩)
  exact ⟨_,_,P,D,rfl,rfl,x,e,r⟩

theorem no_first (R : Ranks O) (d : m.Differ ℓ) (le : ℓ.p ≤ m.p)
    (lo : ℓ.W.length ≤ j) (hi : O.d+j+m.p ≤ h) :
    ∀ w, ¬ Track m q 1 (ℓ.back i) (ℓ.rev.back h) j w := by
  rintro w ⟨P,T,e,_,ph,f,r⟩
  have stop : ℓ.pos i ≤ -ℓ.pos h := by have := ℓ.pos_le i;have := ℓ.pos_le h;omega
  have word : ℓ.W ++ sg ℓ.lab (ℓ.pos i) (-ℓ.pos h) ++ ℓ.Z =
      P ++ wpow m.V 1 ++ T := by
    rw [ℓ.sg_phase (ℓ.phase_pos i) (i+h) (ℓ.pos_neg_add i h),←ℓ.far_cross (by omega),
      List.append_assoc]
    exact f
  obtain ⟨c,run⟩ := Line.lap_inside ph r.symm (by omega) stop word (by
    rw [ℓ.sg_phase (ℓ.phase_pos i) (i+h) (ℓ.pos_neg_add i h),
      List.length_append,List.length_append,length_wpow,length_wpow,ℓ.length_V,m.length_V]
    have := Nat.le_mul_of_pos_right (i+h) ℓ.p_pos;omega)
  rw [Nat.one_mul] at run
  exact Line.shorter R ph d.1 run.symm le

/-- The stronger triangular coverage saves one switching
lap. This estimate concerns actual words, not rounded prices. -/
theorem flip_far {r : Nat} (hr₀ : 0 < r) (R : Ranks O) (h : Framed O)
    (dm : m.Differ ℓ) (le : ℓ.p ≤ m.p) (s : Line.Shows ℓ.back m q (O.e+r) b) :
    Line.Shows ℓ.rev.back m (q+O.e*m.p) r b := by
  obtain ⟨e,T,j,_,hr⟩ := dm.rev_left.ray_end
  obtain ⟨ph,k,z⟩ := s
  let i := j+k
  obtain ⟨u,v,t⟩ := tracked ph (show m.Block (ℓ.back i) b q (O.e+r) from z i (by unfold i;omega))
  have lo : ℓ.W.length ≤ u := by
    obtain ⟨P,l,p⟩ := t.str
    obtain ⟨_,f⟩ := (p.mono (show O.d ≤ O.e+r by have : O.d = O.e+1 := rfl; omega)).word
    have a := O.pref_pref ((ℓ.back i)⁻¹*b)
    rw [f,← List.append_assoc] at a
    have r := (hr i (by unfold i; omega)).before_mark a ph (by rw [p.src];group)
    rw [r.2] at l
    simp only [List.length_append,S.length_winv] at l
    omega
  refine ⟨ph.add O.e,O.d+u+m.p,fun k hk => ?_⟩
  obtain ⟨_,w⟩ := t.trimOf (k:=r) h hr₀ (no_first R dm le lo hk)
  exact w.block

variable {b₀ : α}
theorem freeze_near (K : Policy C) (h : Framed O)
    (lx : C.line X) (lz : C.line Z) (xz : X ≠ Z) (nb : ¬C.line b₀)
    (wx : C.Way X ℓ) (wz : C.Way Z m) (sz : ℓ.p ≤ m.p)
    (s : Line.Shows ℓ.back m q (O.e+K.top) (C.pt b₀)) :
    K.grid X Z = K.grid X b₀ := by
  have bx : b₀ ≠ X := fun e => nb (e.symm ▸ lx)
  have vis : C.Displays X Z K.top (fun _ => C.pt b₀) := by
    have diff := ways_diff wz wx lz lx (Ne.symm xz)
    rcases wx with rfl|rfl
    · exact ⟨m,q,wz,0,fun _ _ => s.mono (by omega)⟩
    have alt := flip_far (by have := K.low_ge; have := K.top_ge; have := O.d_pos; omega) R h diff sz s
    rw [Line.rev_rev] at alt
    exact ⟨m,_,wz,0,fun _ _ => alt⟩
  unfold Policy.grid Policy.lap
  rw [K.freeze lx lz xz bx (.inl ⟨nb,rfl⟩) vis]

end Scene.Measure
end Paths
