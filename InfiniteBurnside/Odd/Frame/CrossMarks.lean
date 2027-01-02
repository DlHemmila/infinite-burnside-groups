import InfiniteBurnside.Odd.Frame.OrderMarks

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}

theorem Str.either_way (d : ℓ.Differ m) (l : R.Cur ℓ.V) (r : R.Cur m.V)
    (ph : ℓ.Phase p) (z : m.Phase q) :
    ∃ i₀ j₀, ∀ i j : Nat, i₀ ≤ i → j₀ ≤ j → ∀ {a b}, ℓ.Block a b p O.d →
      m.Block a b q k → m.Block a (ℓ.rev.back i) q k ∨
      m.rev.Block b (ℓ.back j) (-(q+(k:Int)*m.p)) k := by
  obtain ⟨i₀,u⟩ := Str.uniform ph
  obtain ⟨j₀,v⟩ := Str.uniform (ℓ.rev_phase (ph.add O.d))
  refine ⟨i₀,j₀,fun i j hi hj a b t w => ?_⟩
  obtain ⟨J,x⟩ := Str.of_shows (show Line.Shows (fun _ => a) ℓ p O.d b from
    ⟨ph,0,fun _ _ => t⟩)
  obtain ⟨K,y⟩ := Str.of_shows (show Line.Shows (fun _ => a) m q k b from
    ⟨z,0,fun _ _ => w⟩)
  by_cases le : K.length + k*m.p ≤ J.length + O.d*ℓ.p
  · exact .inl (x.transfer y le (u i hi x))
  have ge : J.length ≤ K.length := Nat.le_of_not_gt fun h =>
    x.uncovered d l r y (by omega) (by omega)
  obtain ⟨T,t'⟩ := x.word
  obtain ⟨W,w'⟩ := y.word
  have e := congrArg List.length (t'.symm.trans w')
  simp only [List.length_append,length_wpow,m.length_V,ℓ.length_V] at e
  have len : (S.winv W).length + k*m.rev.p ≤ (S.winv T).length + O.d*ℓ.rev.p := by
    rw [S.length_winv,S.length_winv,m.rev_p,ℓ.rev_p];omega
  have x' := Str.rev ph t' x.src
  have alt := x'.transfer (Str.rev z w' y.src) len (v j hj x')
  rw [Line.rev_rev] at alt
  exact .inr alt

namespace Scene

theorem misses {s : Nat → G} (w : C.Way Z m) (ph : m.Phase q)
    (bad : ¬ C.Displays U Z k s) (j₀ : Nat) :
    ∃ j, j₀ ≤ j ∧ ∀ i₀, ∃ i, i₀ ≤ i ∧ ¬ m.Block ((C.ln U).back i) (s j) q k := by
  apply Classical.byContradiction
  intro neg
  apply bad
  refine ⟨m,q,w,j₀,fun j hj => ⟨ph,?_⟩⟩
  apply Classical.byContradiction
  intro miss
  apply neg
  refine ⟨j,hj,fun t => ?_⟩
  apply Classical.byContradiction
  intro all
  exact miss ⟨t,fun i hi => Classical.byContradiction fun e => all ⟨i,hi,e⟩⟩

theorem across_marks (lx : C.line X) (lz : C.line Z) (xz : X ≠ Z)
    (mx : C.Displays U X O.d (C.ln V).back) (mz : C.Displays U Z k (C.ln V).back) :
    (∃ t, C.At X t ∧ C.Displays U Z k t) ∨ (∃ t, C.At X t ∧ C.Displays V Z k t) := by
  obtain ⟨ℓ,p,wx,j₁,h₁⟩ := mx
  obtain ⟨m,q,wz,j₂,h₂⟩ := mz
  have d : ℓ.Differ m := by
    have t := C.differ X Z lx lz xz
    rcases wx with rfl|rfl <;> rcases wz with rfl|rfl
    · exact t
    · exact t.rev_right
    · exact t.rev_left
    · exact t.rev_left.rev_right
  have ph := (h₁ j₁ (Nat.le_refl _)).1
  have z := (h₂ j₂ (Nat.le_refl _)).1
  obtain ⟨i₀,j₀,pair⟩ := Str.either_way (k:=k) d (wx.cur lx) (wz.cur lz) ph z
  by_cases a : C.Displays U Z k ℓ.rev.back
  · exact .inl ⟨_,wx.at_end C lx,a⟩
  right
  refine ⟨ℓ.back,by have c := wx.rev.at_end C lx;rwa [Line.rev_rev] at c,?_⟩
  apply Classical.byContradiction
  intro b
  obtain ⟨i,hi,u⟩ := misses wz z a i₀
  obtain ⟨j,hj,v⟩ := misses wz.rev (m.rev_phase (z.add k)) b j₀
  obtain ⟨r,hr,dv⟩ := v (j₁+j₂)
  obtain ⟨_,r₁,t⟩ := h₁ r (by omega)
  obtain ⟨_,r₂,w⟩ := h₂ r (by omega)
  obtain ⟨s,hs,du⟩ := u (r₁+r₂)
  exact (pair i j hi hj (t s (by omega)) (w s (by omega))).elim du dv

end Scene
end Paths
