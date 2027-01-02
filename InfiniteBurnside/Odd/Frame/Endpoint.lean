import InfiniteBurnside.Odd.Frame.Observer

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}

namespace Line

/-- Number of whole phase boundaries passed going from the forward
departure to the opposite departure, both read on the original line. -/
def width (ℓ : Line O) (e r : Int) : Int := ℓ.up (-r) - ℓ.up e

theorem up_iff {i y : Int} : ℓ.up i ≤ y ↔ i ≤ y*ℓ.p := by
  have pos := ℓ.p_pos
  constructor
  · intro h
    exact Int.le_trans (ℓ.up_spec i).1
      (Int.mul_le_mul_of_nonneg_right h (by omega))
  · intro h
    apply Int.le_of_not_gt
    intro bad
    have b := Int.mul_le_mul_of_nonneg_right (show y+1 ≤ ℓ.up i by omega)
      (show (0:Int) ≤ ℓ.p by omega)
    rw [Int.add_mul,Int.one_mul] at b
    have := ℓ.up_le h
    omega

theorem width_le {u : Int} : ℓ.width e r ≤ u ↔ -r ≤ ℓ.nextPhase e + u*ℓ.p := by
  unfold width nextPhase
  rw [← Int.add_mul,← up_iff]; omega

theorem width_bound [g : Scene.Ungapped O] (deep : Deep O.pref O.d ℓ.V)
    (de : Dep ℓ s e) (dr : Dep ℓ.rev s r) : ℓ.width e r ≤ O.e - 1 := by
  obtain ⟨i,a⟩ := id de
  obtain ⟨j,b⟩ := id dr
  obtain ⟨_,u⟩ := a (i+j) (by omega)
  obtain ⟨_,v⟩ := b (i+j) (by omega)
  rw [width_le]
  apply Int.le_of_not_gt
  intro bad
  rw [Int.sub_mul] at bad
  exact g.exclude ℓ s ⟨_,_,de,dr,by omega,before_six deep u v (ℓ.phase_up e) (ℓ.up_spec e).1⟩

/-- A different line can supply at most `d` phases beyond the
reverse departure. The bound is strict in letter coordinates. -/
theorem margin (diff : ℓ.Differ n)
    (avoid : ∀ q, ℓ.Phase q → ∀ c, ¬ Runs n ℓ c q (O.d*ℓ.p))
    (dr : Dep ℓ.rev n.back r) (df : Dep ℓ n.rev.back f) :
    ℓ.up f ≤ ℓ.up (-r) + O.d := by
  have t := no_bracket diff avoid dr df (ℓ.phase_up (-r)) (ℓ.up_spec (-r)).1
  rw [up_iff,Int.add_mul]
  omega
end Line

namespace Scene.Policy
open Clock
variable [Ungapped O] (K : Policy C)

/-- A price increase has a witness viewed from *both* ends. -/
theorem twoEnds (l : C.line X) (z : C.Dest X)
    (de : Dep (C.ln X) z.val e) (dr : Dep (C.ln X).rev z.val r)
    (raised : (C.ln X).kap 200 e < K.val l z) :
    ∃ (m : C.Dir X) (f : Int), Dep (C.ln X) m.val.rev.back e ∧
      Dep (C.ln X).rev m.val.rev.back r ∧ Dep (C.ln X) m.val.back f ∧
      (C.ln X).kap 200 f = K.val l z ∧ (C.ln X).up f ≤ (C.ln X).up (-r) + O.d := by
  have h : (tree l).D z = e := Dep.unique (z.dep l).choose_spec de
  obtain ⟨m,b,v,a⟩ := K.donor l z (by rwa [h])
  have low : Dep (C.ln X) m.val.rev.back e := by
    rw [← h,← b]; exact (m.e.dep l).choose_spec
  have high : Dep (C.ln X) m.val.back ((tree l).D m.rev.e) := by
    rw [← m.e_rev]; exact (m.rev.e.dep l).choose_spec
  have cur : R.Cur (C.ln X).rev.V := by rw [Line.rev_V]; exact R.cur_inv _ (C.cur X l)
  have diff := m.differ l
  have back : Dep (C.ln X).rev m.val.rev.back r := by
    refine (m.run l).mirror diff
      (fun _ ph _ run => R.no_mark_on m.rev.cur cur diff.rev_left.rev_right.symm.1 ph run.symm)
      (fun _ _ ph run => R.no_mark_on m.cur cur diff.rev_left.symm.1 ph run.symm) ?_ dr
    change Line.Agree _ _ _ ((m.run l).at (m.run l).q + (O.d+(O.e+4))*m.val.p) at a
    apply a.mono; unfold Line.Run.at; omega
  refine ⟨m,_,low,back,high,v,?_⟩
  exact Line.margin diff.rev_right
    (fun _ ph _ run => R.no_mark_on (C.cur X l) m.rev.cur diff.rev_right.1 ph run.symm)
    back (by rw [Line.rev_rev];exact high)

end Scene.Policy
end Paths
