import InfiniteBurnside.Odd.Frame.Coin

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}
    {ℓ Y : Line O} {a b x : Point C} {X : Observer C} {w : Int → A} {l r o t : Int} {v : Nat}
variable {s e q : Int} {U J P D H F Y : List A} {A₀ B₀ Z : G}
local notation "M" => wpow U O.d

theorem Slot.period (f : Slot R w v s e U J) :
    seg w s v = M ++ J := by
  rw [←f.len,seg_add,f.power,←f.stop,f.gap]

theorem Slot.turns (f : Slot R w v s e U J) (k : Nat) :
    sg w s (s+k*(v:Int)) = wpow (M ++ J) k := by
  rw [←Int.natCast_mul, sg_eq_seg,seg_pow f.late.per,f.period]

end Paths.Scene.Measure
