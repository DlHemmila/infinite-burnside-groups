import InfiniteBurnside.Odd.Frame.Crossing
import InfiniteBurnside.Odd.Frame.CrossMarks

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X Y : Observer C} {a b u z c : Point C}
    {L N : Line O} {e f g : Int} {s : Nat → G} {k : Nat}

/-- Both rays from c read the same mark in the same place. -/
def Tied (L : Line O) (a b c : G) : Prop :=
  ∃ q J, Str O c a L q O.d J ∧ Str O c b L q O.d J

theorem Shared.tied {a b c : G} (w : Shared L a b c) : Tied L.rev a b c := by
  obtain ⟨_,_,_,x,y⟩ := w
  obtain ⟨T,p⟩ := x.word
  obtain ⟨V,r⟩ := y.word
  have h := tails x y p r
  subst V
  exact ⟨_,_,Str.rev x.phase p x.src,Str.rev y.phase r y.src⟩

def Identical (L : Line O) (a b : G) : Prop :=
  ∃ i, Dep L (fun _ => a) i ∧ Dep L (fun _ => b) i

theorem Tied.behind {a b c : G} {J P : List A}
    (d : L.Differ N) (l : R.Cur L.V) (n : R.Cur N.V)
    (x : Str O c a L e O.d J) (y : Str O c b L e O.d J)
    (v : Str O c a N f O.d P) (w : Str O c b N f O.d P)
    (ord : J.length ≤ P.length) : Identical L a b := by
  have r : J.length + O.d * L.p ≤ P.length + O.d * N.p :=
    Nat.le_of_not_gt fun h => v.uncovered d.symm n l x ord (by omega)
  obtain ⟨T,t⟩ := x.word
  obtain ⟨U,j⟩ := v.word
  obtain ⟨W,o⟩ := y.word
  obtain ⟨H,h⟩ := w.word
  have ax := congrArg List.length (t.symm.trans j)
  have bx := congrArg List.length (o.symm.trans h)
  simp only [List.length_append,length_wpow,L.length_V,N.length_V] at ax bx
  have lft := Str.rev x.phase t x.src
  have rgt := Str.rev y.phase o y.src
  have va := Str.rev v.phase j v.src
  have vb := Str.rev w.phase h w.src
  obtain ⟨i₀,ext⟩ := Str.uniform lft.phase
  have va' : Line.Shows L.back N f O.d a := by
    refine ⟨v.phase,i₀,fun i hi => ?_⟩
    have hq := (lft.transfer va (by
      rw [S.length_winv,S.length_winv,L.rev_p,N.rev_p];omega) (ext i hi lft)).flip va.phase
    simpa only [Line.rev_rev,Line.rev_p,Int.neg_neg,Int.neg_add,
      Int.neg_add_cancel_right] using hq
  have vb' : Line.Shows L.back N f O.d b := by
    refine ⟨w.phase,i₀,fun i hi => ?_⟩
    have hq := (rgt.transfer vb (by
      rw [S.length_winv,S.length_winv,L.rev_p,N.rev_p];omega) (ext i hi rgt)).flip vb.phase
    simpa only [Line.rev_rev,Line.rev_p,Int.neg_neg,Int.neg_add,
      Int.neg_add_cancel_right] using hq
  obtain ⟨i,_,ai⟩ := L.exists_ray a
  obtain ⟨u,_,bu⟩ := L.exists_ray b
  obtain ⟨k,_,m,_,nk⟩ := d.rev_right.ray_end
  let z := m + (f + O.d*(N.p:Int)).toNat
  have no : ∀ r, ¬ L.Runs N r f (O.d*N.p) :=
    fun _ t => R.no_mark_on n l d.symm.1 v.phase t.symm
  have lim : f + O.d*(N.p:Int) ≤ -N.pos z := by
    have := N.pos_le z
    unfold z at *
    omega
  have r1 := va'.redirect (Nat.le_refl _) no ai lim (nk z (by unfold z;omega))
  have r2 := vb'.redirect (Nat.le_refl _) no bu lim (nk z (by unfold z;omega))
  subst i
  subst u
  exact ⟨_,⟨0,fun _ _ => ⟨_,ai⟩⟩,⟨0,fun _ _ => ⟨_,bu⟩⟩⟩

theorem Tied.compare {a b c : G}
    (d : L.Differ N) (l : R.Cur L.V) (n : R.Cur N.V)
    (x : Tied L a b c) (y : Tied N a b c) :
    Identical L a b ∨ Identical N a b := by
  obtain ⟨_,_,p,q⟩ := x
  obtain ⟨_,_,r,s⟩ := y
  exact (Nat.le_total _ _).imp (Tied.behind d l n p q r s) (Tied.behind d.symm n l r s p q)

end Paths.Scene.Measure
