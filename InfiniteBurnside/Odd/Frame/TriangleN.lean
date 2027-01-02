import InfiniteBurnside.Odd.Frame.LiftRowN

/-! # A triangle of the next group, lifted

The third point of a triangle has two lifts, one that is short for each end of the base
(`triangle`). Short pairs can be read in both directions and moved by the group. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n}
    {odd : n % 2 = 1}
local notation "π" => coord r₀ d n hn
local notation "τ" => turns r₀ d n hn odd

local notation "sel" => chosenPath r₀ d n hn odd
variable {w : Int → A} {v : Nat} {U V P D L N : List A} {a b c u z : G}

theorem close_swap (h : Close r₀ d n hn a b) : Close r₀ d n hn b a := by
  intro X lX _
  have na : X ≠ Obj.point a := fun e => by subst e; exact lX
  have nb : X ≠ Obj.point b := fun e => by subst e; exact lX
  have hi := h X lX nb
  unfold Sharp.Proj.d Tight.dst at hi ⊢
  omega

theorem close_inv (h : Close r₀ d n hn 1 a) : Close r₀ d n hn 1 a⁻¹ := by
  simpa only [inv_mul,mul_one] using close_swap (close_move a⁻¹ h)

theorem path_inv (x : New R n) : (sel) x⁻¹ = S.winv ((sel) x) := by
  obtain ⟨b,e,q,f⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) x
  rw [f,←e,←toNew_inv,path_of_close odd (close_inv q),O.pref_inv]

theorem path_one : (sel) 1 = [] := by
  have c : Close r₀ d n hn 1 1 := by
    intro X _ _
    show (((π).p X (.point 1) - (π).p X (.point 1)).natAbs : Int) < 10050 * n
    have := hn.size
    omega
  rw [←toNew_one,path_of_close odd c,O.pref_one]

theorem path_old (x : New R n) : O.Pref ((sel) x) := by
  obtain ⟨b,_,_,e⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) x
  rw [e]; exact O.pref_pref _

/-- Lifting a preferred triangle. The two lifts of the third vertex
differ by an arbitrary kernel relation. -/
theorem triangle (g h : New R n) :
    ∃ b u z : G, Close r₀ d n hn 1 b ∧ Close r₀ d n hn 1 u ∧ Close r₀ d n hn b z ∧
      (τ).Orbit (.point u) (.point z) ∧
      (sel) (g*h) = O.pref ((1:G)⁻¹*b) ∧
      (sel) g = O.pref ((1:G)⁻¹*u) ∧ (sel) h = O.pref (z⁻¹*b) := by
  obtain ⟨b,eb,tb,hb⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) (g*h)
  obtain ⟨u,eu,tu,hu⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) g
  obtain ⟨c,ec,tc,hc⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) h
  have eq : toNew R n u = toNew R n (b*c⁻¹) := by
    rw [toNew_mul,toNew_inv,eb,ec,eu,mul_assoc,mul_inv,mul_one]
  obtain ⟨k,hk,eq⟩ := toNew_eq.mp eq
  refine ⟨b,u,b*c⁻¹,tb,tu,?_,pointOrbit.mpr ⟨k,hk,congrArg Obj.point eq⟩,?_,?_,?_⟩
  · simpa only [mul_one] using close_move b (close_inv tc)
  · simpa only [inv_one,one_mul] using hb
  · simpa only [inv_one,one_mul] using hu
  · rw [show (b*c⁻¹)⁻¹*b = c by group,hc]

end Paths.Scene.Measure.RealN
