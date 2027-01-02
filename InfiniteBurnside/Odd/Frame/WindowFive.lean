import InfiniteBurnside.Odd.Frame.Remote
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.UnitCorridor
import InfiniteBurnside.Odd.Frame.SceneReadings

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {w : Int → A} {v : Nat} {s e : Int} {U J P T : List A}
    {a b u z x : G} {α : Type} {C : Scene R α}

/-- One selected mark M inside one period, with its entire cyclic
complement J. The direction assumptions are kept separate. -/
structure Slot (R : Ranks O) (w : Int → A) (v : Nat) (s e : Int) (U J : List A) : Prop where
  late : Late R w v
  cur : R.Cur U
  power : seg w s (O.d * U.length) = wpow U O.d
  stop : e = s + ↑(O.d * U.length)
  start : 0 ≤ s
  fit : e ≤ v
  len : O.d * U.length + J.length = v
  gap : seg w e J.length = J

variable (f : Slot R w v s e U J)

local notation "M" => wpow U O.d

include f in
theorem Slot.right_barrier : ¬ OnLine R (M ++ J ++ U) := by
  intro onLine
  apply (end_lap f.late f.cur f.power f.stop f.start f.fit).1
  apply onLine.straight
  · rw [List.length_append,List.length_append,length_wpow,f.len]
    omega
  rw [List.length_append,List.length_append,length_wpow,seg_add,seg_add,f.power,← f.stop,
    f.gap,f.len]
  have next := seg_per f.late.per s 1 U.length
  rw [Int.one_mul] at next
  have h := f.power
  unfold Old.d at h
  rw [Nat.succ_mul,Nat.add_comm,seg_add,wpow_succ] at h
  rw [next,(List.append_inj h (length_seg _ _ _)).1]

end Paths.Scene.Measure
