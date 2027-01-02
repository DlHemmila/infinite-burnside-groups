import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.FiveGrid
import InfiniteBurnside.Odd.Frame.ArmLost
import InfiniteBurnside.Odd.Frame.Burnside.Induction.Quotient
import InfiniteBurnside.Odd.Frame.Pair157
import InfiniteBurnside.Odd.Frame.Jump

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e f r j q : Int} {ℓ n : Line O}

namespace Line

/-- Switching ends of the observing line costs at most `d + 3` periods
of the observed line. This is a raw path assertion. -/
theorem Run.switch [gapped : Scene.Ungapped O]
    (ρ : Run ℓ n) (τ : Run ℓ.rev n) (diff : ℓ.Differ n)
    (avoid : ∀ q, n.rev.Phase q → ∀ c, ¬ Runs ℓ.rev n.rev c q (O.d*n.rev.p)) :
    τ.s ≤ ρ.q + (O.e+4)*n.p := by
  have dn := O.d_mul (n.p:Int)
  rw [Int.add_mul]
  obtain ⟨w,_,i,_,h⟩ := diff.symm.rev_right.ray_end
  have hw : Dep n ℓ.rev.back w := ⟨i,fun j hj => ⟨_,h j hj⟩⟩
  have early : w < ρ.q+O.d*n.p := by
    apply Int.lt_of_not_ge
    intro late
    have m : Dep n.rev.rev ℓ.rev.back w := by rw [rev_rev]; exact hw
    have b := no_bracket diff.symm.rev_left.rev_right (m:=ℓ.rev)
      avoid m
      (by rw [rev_rev];exact ρ.reverse_source : Dep n.rev ℓ.rev.rev.back (-ρ.s))
      (n.rev_phase (ρ.q_phase.add O.d)) (by omega)
    rw [n.rev_p] at b
    have := ρ.q_ge
    omega
  have g := gapped.three n ℓ.rev.back w (-τ.s) hw τ.reverse_source
  have u := n.up_le_phase (ρ.q_phase.add O.d) (Int.le_of_lt early)
  unfold nextPhase at g
  omega

/-- Once the paths agree to the cut `2 d + 3`, the *other* observer also sees
exactly the same departure. The last `d` laps are a common mark. -/
theorem Run.mirror [Scene.Ungapped O] (ρ : Run ℓ n)
    (diff : ℓ.Differ n)
    (avoid : ∀ q, n.rev.Phase q → ∀ c, ¬ Runs ℓ.rev n.rev c q (O.d*n.rev.p))
    (off : ∀ c q, n.Phase q → ¬ Runs ℓ.rev n c q (O.d*n.p))
    (seen : Agree ℓ s n.rev.back (ρ.at (ρ.q + (O.d+(O.e+4))*n.p)))
    (hs : Dep ℓ.rev s r) : Dep ℓ.rev n.rev.back r := by
  let τ : Run ℓ.rev n := Classical.choice (exists_run diff.rev_left)
  have lead := ρ.switch τ diff avoid
  have ph := ρ.q_phase.add (O.e+4)
  have endq : ρ.q+(O.e+4)*(n.p:Int)+O.d*n.p = ρ.q+(O.d+(O.e+4))*n.p := by rw [Int.add_mul (O.d:Int)]; omega
  have pos : (0:Int) ≤ (O.e+4)*(n.p:Int) := Int.mul_nonneg (by omega) (by omega)
  have posd : (0:Int) ≤ O.d*(n.p:Int) := Int.mul_nonneg (by omega) (by omega)
  obtain ⟨i,h⟩ := ρ.read (x:=ρ.q+(O.e+4)*n.p+O.d*n.p) (by have := ρ.q_ge;rw [endq];omega)
    seen (by rw [endq]; exact Int.le_refl _)
  obtain ⟨k,b⟩ := τ.reverse_source
  have good : ∃ i, ∀ j, i ≤ j → Shows ℓ.rev.back n (ρ.q+(O.e+4)*n.p) O.d (s j) := by
    refine ⟨i,fun j hj => ?_⟩
    obtain ⟨y,W,rw⟩ := n.exists_ray (s j)
    obtain ⟨u,h'⟩ := h j hj
    obtain ⟨D,hd⟩ := h' (u+ρ.i₁) (by omega)
    have fwd := ℓ.far_pref (u+ρ.i₁) (s j)
    have tgt : n.vtx (ρ.q+(O.e+4)*n.p+O.d*n.p) * S.ev D = s j := by
      rw [← ρ.src_at (i:=u+ρ.i₁) (by omega) (by have := ρ.q_ge;rw [endq];omega),
        mul_assoc,← S.ev_append,← hd]
      unfold far; rw [O.ev_pref,mul_inv_left]
    rw [hd,ρ.split_mark ph (by have := ρ.q_ge;omega)] at fwd
    have stop := (rw.of_mark fwd ph tgt).1
    refine ⟨ph,k,fun a ha => ?_⟩
    obtain ⟨_,back⟩ := b a ha
    exact (block_iff back rw ph).mpr ⟨by omega,stop⟩
  have agree := (τ.of_shows (Nat.le_refl _) good).2
  obtain ⟨t,_,i₀,_,ht⟩ := diff.rev_left.rev_right.ray_end
  have dep : Dep ℓ.rev n.rev.back t := ⟨i₀,fun j hj => ⟨_,ht j hj⟩⟩
  have lo := n.up_le_phase ph lead
  have cut := τ.off dep off
  change τ.q ≤ _ at lo
  have eq := agree.symm.dep dep hs (by unfold Run.at at *;omega)
  exact eq.symm ▸ dep
end Line
end Paths
