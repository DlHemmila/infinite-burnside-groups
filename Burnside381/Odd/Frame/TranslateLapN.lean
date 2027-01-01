import Burnside381.Odd.Frame.TranslateLap
import Burnside381.Odd.Frame.TurnOrder
import Burnside381.Odd.Frame.Crossing
import Burnside381.Odd.Frame.CyclicLiftN

/-! # A pair that is not short after a small motion

Let `t` move no line by half a turn or more. If `a` and `b` are not short for each other on `X`,
the path from `a` to `t a` or the one from `b` to `t b` shows a lap of `X` or of `t X`
(`exceptional`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable [model121 : Paths.Scene.ReadingModel]
namespace Paths.Scene.Measure.SpinN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1)
local notation "π" => coord r₀ d n hn
local notation "K" => Policy.safePolicy (allScene r₀) d
variable {X : Obj R} {a b t : G}
local notation "C" => allScene r₀
open Tight (dst)

/-- The short transverse paths must see at least one lap of X or
its translate if the endpoint projection fails to be tight. -/
theorem exceptional (h : Framed O) (s : SmallAt r₀ d n hn t) (l : IsLine X)
    (nt : X ≠ act t X) (far : (π).H ≤ (π).d X (.point a) (.point b)) :
    OneOn (C) X a (t*a) ∨ OneOn (C) X b (t*b) ∨
    OneOn (C) (act t X) a (t*a) ∨ OneOn (C) (act t X) b (t*b) := by
  have neg : X ≠ act t⁻¹ X := by
    intro e
    have f := congrArg (act t) e
    rw [act_mul,mul_inv,act_one] at f
    exact nt f.symm
  have pos : (π).H = 10050*n := rfl
  obtain ⟨ℓ,p,i,j,wx,v⟩ := showN (K) ⟨X,l⟩ ⟨.point a,fun h => h⟩ ⟨.point b,fun h => h⟩
    (show 20100 * ((K).top + 2 * O.e + O.d + 6 : Int) < (π).d X (.point a) (.point b) by
      have := hn.lift
      have de : O.d = O.e+1 := rfl
      rw [Policy.safe_top]; omega)
  change Track ℓ p (O.e+(O.e+(K).top)) a b i j at v
  obtain ⟨m,r,wz,f⟩ := moved_way t l wx
  by_cases xa : OneOn (C) X a (t*a)
  · exact .inl xa
  by_cases xb : OneOn (C) X b (t*b)
  · exact .inr (.inl xb)
  by_cases za : OneOn (C) (act t X) a (t*a)
  · exact .inr (.inr (.inl za))
  by_cases zb : OneOn (C) (act t X) b (t*b)
  · exact .inr (.inr (.inr zb))
  have nz := (act_line_iff t X).mpr l
  have m' := track_compare (K) h (X:=X) (Z:=act t X) (A₀:=.point a) (B₀:=.point b)
    (E₀:=.point (t*a)) (F₀:=.point (t*b)) l nz nt wx wz f.p.symm
    (fun h => h) (fun h => h) (fun h => h) (fun h => h) v
    (v.translated f) xa xb (fun e => za e.rev) (fun e => zb e.rev)
  have pull (u : G) (e : (K).grid (act t X) X = (K).grid (act t X) (.point (t*u))) :
      (π).p X (act t⁻¹ X) = (π).p X (.point u) := by
    obtain ⟨k,hk⟩ := (act_moves r₀ t).ln X l
    have g := coord_move r₀ d n hn l hk (Ne.symm neg)
    have v := coord_move r₀ d n hn l hk (z:=.point u) (fun f => by rw [←f] at l;exact l)
    rw [act_mul,mul_inv,act_one] at g
    change (π).p (act t X) X = (π).p (act t X) (act t (.point u)) at e
    omega
  have c := s X l neg
  rcases m' with ⟨i,e⟩|⟨e,i⟩
  · change (π).p X (act t X) = (π).p X (.point b) at i
    unfold Sharp.Proj.d at c far
    rw [i,pull a e] at c
    omega
  change (π).p X (act t X) = (π).p X (.point a) at i
  unfold Sharp.Proj.d at c far
  rw [i,pull b e] at c
  unfold dst at c far;omega

end Paths.Scene.Measure.SpinN
