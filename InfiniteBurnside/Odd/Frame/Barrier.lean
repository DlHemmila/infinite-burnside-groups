import InfiniteBurnside.Odd.Frame.MiddleDisplay
import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Switch

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 880000
namespace Paths.Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {ℓ n : Line O} {q : Int} {z : G}

/-- When ℓ has the shorter period, a switch costs only a single mark.
In the deep direction even one lap on the crossing path would be
impossible. In the reverse direction the same lap would be trapped
between the two departures. -/
theorem switch_far {k : Nat} (hk : O.d + 1 ≤ k) (R : Ranks O) (dm : n.Differ ℓ) (le : ℓ.p ≤ n.p)
    (h : Shows ℓ.rev.back n q (O.d+k) z) : Shows ℓ.back n (q+O.d*n.p) k z := by
  obtain ⟨e,A₀,j,_,hr⟩ := dm.rev_left.rev_right.ray_end
  obtain ⟨ph,i₀,read⟩ := h
  let i := i₀+j
  obtain ⟨P,T,f,v⟩ := read i (by unfold i; omega)
  have f7 : O.pref ((ℓ.rev.back i)⁻¹*z) = P ++ wpow n.V O.d ++ (wpow n.V k ++ T) := by
    rw [f,wpow_add,List.append_assoc,List.append_assoc]
    simp only [List.append_assoc]
  have v7 : n.vtx (q+O.d*n.p)*S.ev (wpow n.V k++T)=z := by
    have nn : (0:Int) ≤ k*(n.p:Int) := Int.mul_nonneg (by omega) (by omega)
    have go := n.vtx_sg (by omega : q+O.d*n.p ≤ q+O.d*n.p+k*n.p)
    rw [n.sg_phase (ph.add O.d) k (by omega)] at go
    rw [S.ev_append,← mul_assoc,← go,show q+O.d*n.p+k*n.p=q+((O.d+k:Nat):Int)*n.p by rw [Int.natCast_add,Int.add_mul];omega]; exact v
  have src := mark_source ph f7 v7
  have pref := O.pref_pref ((ℓ.rev.back i)⁻¹*z)
  rw [f7] at pref
  have before := (hr i (by unfold i;omega)).before_mark pref ph (by rw [← src]; group)
  have endpt : n.vtx (q+O.d*n.p+(k:Int)*n.p)*S.ev T=z := by
    rw [show q+O.d*n.p+(k:Int)*n.p=q+((O.d+k:Nat):Int)*n.p by rw [Int.natCast_add,Int.add_mul];omega]; exact v
  refine ⟨ph.add O.d,?_⟩
  rcases O.direction n.V n.lapV with deep|deep
  · have long : ℓ.rev.W.length ≤ P.length := by
      rw [before.2]
      simp only [List.length_append,S.length_winv]; omega
    refine ⟨O.d+P.length+n.p,fun t ht => ?_⟩
    rcases deep ((ℓ.rev.back i)⁻¹ * ℓ.back t) ((ℓ.back t)⁻¹*z) P (wpow n.V k++T)
        (by rw [mul_assoc,← mul_assoc (ℓ.back t),mul_inv,one_mul];exact f7) with ⟨x,U,V,_,head⟩|⟨_,y,L,_,tail⟩
    · have eq := ℓ.rev.far_cross (j:=i) (k:=t) (by omega)
      rw [rev_rev] at eq
      have stop : ℓ.rev.pos i ≤ -ℓ.rev.pos t := by
        have := ℓ.rev.pos_le i; have := ℓ.rev.pos_le t; omega
      have eq' : ℓ.rev.W ++ sg ℓ.rev.lab (ℓ.rev.pos i) (-ℓ.rev.pos t) ++ ℓ.rev.Z =
          P ++ wpow n.V 1 ++ x :: V := by
        rw [ℓ.rev.sg_phase (ℓ.rev.phase_pos i) (i+t) (ℓ.rev.pos_neg_add i t),← eq,
          show wpow n.V 1 = n.V by rw [wpow_succ,wpow_zero,List.append_nil]]
        exact head
      obtain ⟨c,run⟩ := lap_inside ph src long stop eq' (by
        rw [ℓ.rev.sg_phase (ℓ.rev.phase_pos i) (i+t) (ℓ.rev.pos_neg_add i t),
          List.length_append,List.length_append,length_wpow,length_wpow,n.length_V,ℓ.rev.length_V]
        have := Nat.le_mul_of_pos_right (i+t) ℓ.rev.p_pos
        omega)
      rw [Nat.one_mul] at run
      exact (shorter R ph dm.rev_right.1 run.symm (by simpa using le)).elim
    · exact ⟨L++[y],T,by rw [tail];simp only [List.append_assoc,List.cons_append,List.nil_append],endpt⟩
  · have deep' : Deep O.pref O.d n.rev.V := by rw [n.rev_V]; exact deep
    obtain ⟨e',_,j',_,ha⟩ := dm.rev_left.ray_end
    have low : -e' ≤ q + O.d*n.p := by
      apply Int.le_of_not_gt
      intro late
      have dn := O.d_mul (n.p:Int)
      have top := before.1
      obtain ⟨c,run⟩ := run_between (m:=ℓ) (k:=1) (by decide) deep' ha hr
        (n.rev_phase (ph.add O.d)) (by omega) (by rw [n.rev_p]; omega)
      rw [Nat.one_mul] at run
      exact shorter R ((n.rev_phase (ph.add O.d)).add O.e) dm.rev_left.1 run (by simpa using le)
    obtain ⟨v',B,hb⟩ := n.exists_ray z
    have src' : Dep n.rev ℓ.rev.back e := ⟨j,fun k hk => ⟨_,hr k hk⟩⟩
    have full : Shows ℓ.rev.back n q (O.d+k) z := ⟨ph,i₀,read⟩
    have hi := (full.limits src' hb (by omega)).2
    rw [Int.natCast_add,Int.add_mul] at hi
    refine ⟨j',fun t ht => ?_⟩
    exact bridge (ha t ht) hb (ph.add O.d) low (by omega) (by omega)
end Paths.Line

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}

namespace Scene.Policy
open Clock
variable [Ungapped O] (K : Policy C) {a b t : α} {m : Line O}

omit [Ungapped O] in
theorem freeze_far (lx : C.line X) (lz : C.line Z) (xz : X ≠ Z) (nb : ¬C.line b)
    (wx : C.Way X ℓ) (wz : C.Way Z n)
    (le : ℓ.p ≤ n.p) (h : Line.Shows ℓ.back n q (O.d+K.top) (C.pt b)) :
    K.lap X Z = K.lap X b := by
  have bx : b ≠ X := fun e => nb (e.symm ▸ lx)
  have vis : C.Displays X Z K.top (fun _ => C.pt b) := by
    rcases wx with rfl|rfl
    · exact ⟨n,q,wz,0,fun _ _ => h.mono (by omega)⟩
    have diff : n.Differ (C.ln X) := by
      have diff := (C.differ _ _ lx lz xz).symm
      rcases wz with rfl|rfl
      · exact diff
      · exact diff.rev_left
    have alt := Line.switch_far (by have := K.low_ge; have := K.top_ge; have := O.e_pos; unfold Old.d at *; omega) R diff (by rw [Line.rev_p] at le;exact le) h
    exact ⟨n,_,wz,0,fun _ _ => alt⟩
  unfold lap
  rw [K.freeze lx lz xz bx (.inl ⟨nb,rfl⟩) vis]

end Scene.Policy
end Paths
