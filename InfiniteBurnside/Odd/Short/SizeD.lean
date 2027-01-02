import InfiniteBurnside.Odd.Short.ThirdD

/-! The two laps separated by J force a strict increase in period.
In particular no complete new lap fits into either neighboring mark. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin SixWindow
attribute [local instance] LapD.leastModel
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b c : G} {w : Int → A} {s e r o t : Int} {v : Nat}
    {U J P D : List A} {z u : C.Dest X}
namespace ShortD
variable {B X₀ Q F H : List A} {q E : Int}
local notation "M" => wpow U O.d

variable {n : C.Dir X}

/-- If L carried the last lap, the gap and the next first lap with
period at most |U|, the latter would extend to a whole mark on L. -/
theorem wider (f : Slot R w v s e U J) (cur : R.Cur ℓ.V)
    (part : ∀ i, e-U.length ≤ i → i < s+v+U.length → ℓ.lab (q+i) = w i) :
    U.length < ℓ.p := by
  apply Nat.lt_of_not_ge
  intro le
  have h := f.power
  unfold Old.d at h
  rw [Nat.succ_mul,Nat.add_comm,seg_add,wpow_succ] at h
  have first := (List.append_inj h (length_seg _ _ _)).1
  have copy : seg w (s+v) U.length = U := by
    simpa only [Int.one_mul,first] using seg_per f.late.per s 1 U.length
  have fit := f.fit
  have st := f.start
  have lap : seg ℓ.lab (q+(s+v)) U.length = U := by
    rw [←copy,length_seg]
    apply seg_congr
    intro i hi
    rw [Int.add_assoc]
    exact part _ (by omega) (by omega)
  have per : Words.Per ℓ.lab (U.length:Int) := by
    rw [←lap_eq f.cur le lap];exact ℓ.per
  have allM : seg ℓ.lab (q+(s+v)) (O.d*U.length) = seg w (s+v) (O.d*U.length) := by
    have mv : seg w (s+v) (O.d*U.length) = M := by
      simpa only [Int.one_mul,f.power] using seg_per f.late.per s 1 (O.d*U.length)
    rw [seg_pow per,lap,mv]
  apply (end_lap f.late f.cur f.power f.stop f.start f.fit).2
  refine ⟨ℓ,q,cur,fun i lo hi => ?_⟩
  by_cases pos : i < s+v
  · exact part i lo (by omega)
  have := f.stop
  have letter := seg_get allM (x:=i-(s+v)) (by omega) (by omega)
  rwa [show q+(s+v)+(i-(s+v)) = q+i by omega,show s+v+(i-(s+v)) = i by omega] at letter

theorem Trace.dimensions (f : Slot R w v s e U J)
    (room : s+5*v+U.length ≤ r)
    (tr : Trace hX a b c z u w o s r (o+(s+2*v)+U.length)
        (o+s+v+U.length) (e+v-U.length) n) :
    U.length < n.val.p ∧ o+s+v < (tree hX).a n := by
  let ρ := n.run hX
  have fit := f.fit
  have st := f.start
  have sz := O.two_le U.length
  have := f.stop
  constructor
  · apply wider f n.cur (q:=ρ.s+o+v-ρ.σ)
    intro i lo hi
    let j := ρ.s+o+v-ρ.σ+i
    have early : ρ.σ < o+(e+v-U.length) := tr.early
    have eq := tr.read.letters ρ tr.added.front (u:=j) (k:=1)
      (by unfold j;omega) (by unfold Line.Run.at j;omega)
      (by unfold Line.Run.at j;omega) (by unfold Line.Run.at j;omega)
    rw [show ρ.at j-o = i+1*v by unfold Line.Run.at j;omega,
        seg_per f.late.per,seg_succ,seg_succ] at eq
    exact (List.cons.inj eq).1
  · apply Int.lt_of_not_ge
    intro bad
    have lo : ρ.σ ≤ o+s+v := Int.le_trans ((tree hX).start n) bad
    apply (end_lap f.late f.cur f.power f.stop f.start f.fit).1
    apply Straight.shift (c:=(v:Int)) _ (fun i => by simpa only [Int.one_mul] using f.late.per.add_mul i 1)
    exact tr.read.carrier ρ n.cur tr.added.front (by omega) (by omega) (by omega) (by omega)

/-- A genuinely longer unbordered lap cannot be a subword of U⁶. -/
theorem no_fit {V : List A} (lap : R.Cur V) (cu : R.Cur U) (lt : U.length < V.length)
    (k : Nat) : wpow U k ≠ P ++ V ++ D := by
  intro eq
  obtain ⟨w,per,u⟩ := exists_seq (O.lap_ne _ (R.cur_lap _ cu))
  have w0 : seg w 0 (k*U.length) = P ++ V ++ D := by rw [seg_pow per,u,eq]
  have sz := congrArg List.length w0
  rw [length_seg,List.length_append,List.length_append] at sz
  rw [sz,seg_add,seg_add] at w0
  have mid := (List.append_inj (List.append_inj w0 (by rw [List.length_append,List.length_append,length_seg,length_seg])).1 (length_seg _ _ _)).2
  let r := V.length-U.length
  let p := (0:Int)+P.length
  have a0 : V = seg w p r ++ seg w (p+r) U.length := by
    rw [←seg_add,show r+U.length=V.length by unfold r;omega];exact mid.symm
  have b0 : V = seg w p U.length ++ seg w p r := by
    have shift := seg_per per p 1 r
    rw [Int.one_mul] at shift
    rw [←shift,←seg_add,show U.length+r=V.length by unfold r;omega];exact mid.symm
  have ul : 0 < U.length := Nat.pos_of_ne_zero fun e => O.lap_ne _ (R.cur_lap _ cu) (List.length_eq_zero_iff.mp e)
  exact R.unbordered _ (R.cur_lap _ lap) _ _ _ (seg_ne_nil _ _ (by unfold r;omega))
    (seg_ne_nil _ _ ul) a0 b0

end ShortD
end Paths.Scene.Measure
