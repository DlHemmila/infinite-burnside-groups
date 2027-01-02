import InfiniteBurnside.Odd.Frame.Endpoint

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}

namespace Line
variable {a b : G} {U V : List A} {k : Nat}

/-- Even the uncorrected price lies in the phase interval. Otherwise
the preferred path from the point to itself would read a mark. -/
theorem self_bound
    (u : ℓ.IsRay a e U) (v : ℓ.rev.IsRay a r V) :
    ℓ.up e ≤ ℓ.up (-r) + O.d := by
  rw [up_iff,Int.add_mul]
  apply Int.le_of_not_gt; intro far
  obtain ⟨P,T,h,_⟩ := (block_iff v u (ℓ.phase_up (-r))).mpr
    ⟨(ℓ.up_spec (-r)).1, by omega⟩
  rw [show a⁻¹ * a = 1 by group,O.pref_one] at h
  have t := congrArg List.length h
  rw [List.length_nil,List.length_append,List.length_append,length_wpow,ℓ.length_V] at t
  have := ℓ.p_pos
  have := O.two_le ℓ.p
  omega

/-- Splice the first and last marks. The display has arbitrary length
and only the two departures on the facing sides enter. -/
theorem bridge (u : ℓ.rev.IsRay a r U) (v : ℓ.IsRay b f V)
    (ph : ℓ.Phase q) (lo : -r ≤ q) (hi : q + k*ℓ.p ≤ f) (hk : O.d ≤ k) :
    ℓ.Block a b q k := by
  let w := q + k*(ℓ.p:Int)
  let p := w - O.d*(ℓ.p:Int)
  have phase : ℓ.Phase p := by
    have m := ph.add ((k:Int)-O.d)
    rw [Int.sub_mul] at m
    unfold p w; rw [Int.add_sub_assoc]; exact m
  have size := Int.mul_le_mul_of_nonneg_right (show (O.d:Int) ≤ k by omega)
    (show (0:Int) ≤ ℓ.p by omega)
  have nn : (0:Int) ≤ O.d*(ℓ.p:Int) := Int.mul_nonneg (by omega) (by omega)
  have pq : q ≤ p := by unfold p w;omega
  have pw : p + O.d*(ℓ.p:Int) = w := by unfold p;omega
  have qw : q + O.d*(ℓ.p:Int) ≤ w := by omega
  obtain ⟨i,si,_,read⟩ := v.at (-q).toNat
  obtain ⟨j,sj,_,rev⟩ := u.rev_reads w.toNat
  have pi := ℓ.pos_le i
  have pj := ℓ.pos_le j
  have left := (ℓ.rev.far_pref j a).inv
  rw [rev, sg_split ℓ.lab lo (by omega : q ≤ -ℓ.pos j),
    sg_split ℓ.lab (by omega : q ≤ q + O.d * (ℓ.p : Int))
      (by omega : q + O.d * (ℓ.p : Int) ≤ -ℓ.pos j), ℓ.sg_mark ph,
    ← List.append_assoc (S.winv U), ← List.append_assoc (S.winv U ++ _),
    List.append_assoc (S.winv U ++ _ ++ wpow ℓ.V O.d)] at left
  have right := ℓ.far_pref i b
  rw [read, sg_split ℓ.lab (by omega : ℓ.pos i ≤ p) (by omega : p ≤ f),
    sg_split ℓ.lab (by omega : p ≤ p + O.d * (ℓ.p : Int)) (by omega : p + O.d * (ℓ.p : Int) ≤ f),
    ℓ.sg_mark phase, ← List.append_assoc ℓ.W, ← List.append_assoc (ℓ.W ++ _),
    List.append_assoc (ℓ.W ++ _ ++ wpow ℓ.V O.d),pw] at right
  have pref := Old.Pref.splice ℓ.lapV left right hk
  refine ⟨S.winv U ++ sg ℓ.lab (-r) q, sg ℓ.lab w f ++ V, ?_, ?_⟩
  · refine (O.pref_pref _).unique pref ?_
    rw [O.ev_pref, ← ℓ.sg_phase (hi:=w) ph k rfl]
    simp only [S.ev_append, ℓ.ev_sg lo, ℓ.ev_sg (by omega : q ≤ w),
      ℓ.ev_sg (show w ≤ f from hi), S.ev_winv, u.ev_rest, v.ev_rest, ℓ.rev_vtx]
    group
  · rw [S.ev_append, ← mul_assoc, ← ℓ.vtx_sg (show w ≤ f from hi)]
    exact v.ev
end Line

end Paths
