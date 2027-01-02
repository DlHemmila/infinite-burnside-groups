import InfiniteBurnside.Odd.Frame.ClearProjection

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace Paths
namespace Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {ℓ n m : Line O}

theorem Run.reverse_source (ρ : Run ℓ n) : Dep n.rev ℓ.back (-ρ.s) := by
  have aux (u : Line O) (r : Run ℓ u.rev) : Dep u.rev.rev ℓ.back (-r.s) := by
    rw [rev_rev]
    exact ⟨r.i₁,fun i hi => ⟨_,r.flip i hi⟩⟩
  have h := aux n.rev
  rw [rev_rev] at h
  exact h ρ

/-- Read the last mark of a common prefix on a path towards the positive
end of m. The corresponding departure on n is after its end. -/
theorem Run.read_last9 (ρ : Run ℓ n) {a : Int} (ha : (O.d : Int) ≤ a)
    (h : Agree ℓ n.rev.back m.rev.back (ρ.at (ρ.q+(a+(O.e+4))*n.p)))
    {v : Int} (dv : Dep n m.rev.back v) :
    ρ.q + (a+(O.e+4))*n.p ≤ v := by
  have hs := ρ.q_ge
  have pos := Int.mul_le_mul_of_nonneg_right ha (show (0:Int) ≤ n.p by omega)
  have dm := O.d_mul (n.p:Int)
  have en : (0:Int) ≤ O.e*(n.p:Int) := Int.mul_nonneg (by omega) (by omega)
  have start : ρ.s ≤ ρ.q + (a+3)*n.p := by rw [Int.add_mul];omega
  have top : ρ.q+(a+3)*(n.p:Int)+O.d*n.p=ρ.q+(a+(O.e+4))*n.p := by rw [dm,Int.add_mul,Int.add_mul,Int.add_mul];omega
  have nn : (0:Int) ≤ O.d*(n.p:Int) := Int.mul_nonneg (by omega) (by omega)
  obtain ⟨j,f⟩ := ρ.read (x:=ρ.q+(a+3)*n.p+O.d*n.p) (by omega) h.symm (by rw [top];omega)
  obtain ⟨k,g⟩ := dv
  obtain ⟨U,hb⟩ := g (j+k) (by omega)
  obtain ⟨i₀,F⟩ := f (j+k) (by omega)
  let i := i₀+ρ.i₁
  obtain ⟨W,w⟩ := F i (by unfold i;omega)
  have ph := ρ.q_phase.add (a+3)
  rw [ρ.split_mark ph start] at w
  have pref := ℓ.far_pref i (m.rev.back (j+k))
  rw [w] at pref
  have tar : n.vtx (ρ.q+(a+3)*n.p+O.d*n.p) * S.ev W = m.rev.back (j+k) := by
    rw [← ρ.src_at (i:=i) (by unfold i;omega) (by omega),mul_assoc,← S.ev_append,
      ρ.split_mark ph start,← w]
    unfold far;rw [O.ev_pref,mul_inv_left]
  exact top ▸ (hb.of_mark pref ph tar).1

/-- Following a second line for `d + 3` more laps already puts its other
end beyond the original cut. Otherwise it would contain a mark. Here the two ends are at most three laps
apart, by the rule of three laps. -/
theorem Run.across9 [gapped : Scene.Ungapped O] (ρ : Run ℓ n)
    {a : Int} (ha : (O.d : Int) ≤ a) (dm : n.Differ m) (avoid : ∀ q, n.Phase q → ∀ c, ¬ Runs m n c q (O.d*n.p))
    (h : Agree ℓ n.rev.back m.rev.back (ρ.at (ρ.q+(a+(O.e+4))*n.p))) :
    Agree ℓ n.rev.back m.back (ρ.at (ρ.q+a*n.p)) := by
  obtain ⟨v,_,l,_,hl⟩ := dm.rev_right.ray_end
  obtain ⟨r,_,k,_,hk⟩ := dm.rev_left.ray_end
  obtain ⟨e,_,j,_,hj⟩ := dm.ray_end
  have dv : Dep n m.rev.back v := ⟨l,fun i a => ⟨_,hl i a⟩⟩
  have dr : Dep n.rev m.back r := ⟨k,fun i a => ⟨_,hk i a⟩⟩
  have de : Dep n m.back e := ⟨j,fun i a => ⟨_,hj i a⟩⟩
  have dmul := O.d_mul (n.p:Int)
  have cap : ρ.q+a*n.p ≤ e := by
    apply Int.le_of_not_gt
    intro early
    have hi := ρ.read_last9 ha h dv
    have lo : -r ≤ ρ.q + (a+3)*n.p := by
      have g := gapped.three n m.back e r de dr
      have u := n.up_le_phase (ρ.q_phase.add a) (Int.le_of_lt early)
      unfold nextPhase at g
      rw [Int.add_mul]; omega
    have b := no_bracket dm avoid dr dv (ρ.q_phase.add (a+3)) lo
    rw [Int.add_mul] at b
    rw [Int.add_mul,Int.add_mul] at hi; omega
  obtain ⟨i,src⟩ := ρ.reverse_source
  have pos := Int.mul_le_mul_of_nonneg_right ha (show (0:Int) ≤ n.p by omega)
  have ph := ρ.q_phase.add (a-O.d)
  have showM : ∃ u, ∀ t, u ≤ t → Shows ℓ.back n (ρ.q+(a-O.d)*n.p) O.d (m.back t) := by
    refine ⟨j,fun t ht => ⟨ph,i,fun z hz => ?_⟩⟩
    obtain ⟨_,ar⟩ := src z hz
    exact (block_iff ar (hj t ht) ph).mpr
      ⟨by have := ρ.q_ge;rw [Int.sub_mul];omega,by rw [Int.sub_mul];omega⟩
  have ans := (ρ.of_shows (Nat.le_refl _) showM).2.symm
  apply ans.mono
  unfold Run.at
  rw [Int.sub_mul]; omega

end Line

namespace Scene
open Tight Clock
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} [Ungapped O]

/-- **The waiting time is `d + 3`**, by the rule of three laps (`Ungapped.three`). -/
theorem synchronized9 (C : Scene R α) (X : α) (lx : C.line X) (n m : C.Dir X) (a : Int) (ne : n ≠ m) (ha : (O.d : Int) ≤ a)
    (ag : Line.Agree (C.ln X) n.e.1 m.e.1 ((n.run lx).at (n.run lx).q + (a + (O.e + 4)) * n.val.p)) :
    (n.run lx).at (n.run lx).q + a * n.val.p ≤ m.b lx := by
  let ρ := n.run lx
  have en : (0:Int) ≤ O.e*(n.val.p:Int) := Int.mul_nonneg (by omega) (by omega)
  have bound : (ρ.at ρ.q) + a*n.val.p ≤ ρ.at ρ.q + (a+(O.e+4))*n.val.p := by
    rw [Int.add_mul,Int.add_mul]; omega
  by_cases same : n = m.rev
  · subst n
    exfalso
    have bad := (m.rev.b_spec lx _).mp (by rw [Dir.rev_rev];exact ag)
    have early := (tree lx).early m.rev
    change m.rev.b lx < (m.rev.run lx).at (m.rev.run lx).q + (O.d:Int)*m.rev.val.p at early
    have pos := Int.mul_le_mul_of_nonneg_right ha (show (0:Int) ≤ m.rev.val.p by omega)
    have en' : (0:Int) ≤ O.e*(m.rev.val.p:Int) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.add_mul,Int.add_mul] at bad
    omega
  have diff : n.val.Differ m.val := ⟨Dir.not_shift ne, Dir.not_shift same⟩
  have both := ρ.across9 ha diff
    (fun q h c x => R.no_mark_on n.cur m.cur diff.1 h x.symm)
    (by apply ag.mono; unfold Line.Run.at ρ; omega)
  apply (m.b_spec lx _).mp
  rw [m.e_rev]
  exact Line.Agree.trans (Line.Agree.symm (Line.Agree.mono ag bound))
    (by apply both.mono; unfold Line.Run.at ρ; omega)

end Scene
end Paths
