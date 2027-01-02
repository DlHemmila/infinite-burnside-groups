import InfiniteBurnside.Odd.Frame.ShortTrace
import InfiniteBurnside.Odd.Frame.HighTrace

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

open NoClock
variable {s e : Int} {U J : List A} {z u : C.Dest X}
local notation "T" => tree hX
variable {g H : Nat}

/-- A line born by the first lap of the second marked position cannot
carry readings past that lap. To escape the displayed interval it
would have to carry the third mark through a lap of the fourth.
Otherwise all `g` laps must already start before the display. -/
theorem Slot.cap (f : Slot R w v s e U J) (short : Short R w g)
    (fw : Deep O.pref O.d U)
    (read : Strip (C.ln X) z.val w o l r) (entry : l ≤ s)
    (room : s+3*v+U.length ≤ r)
    {n : C.Dir X} (born : (T).b n ≤ o+s+v+U.length)
    (low : (T).cut n g ≤ t) (hit : (T).agree z n.e t) :
    t < o+s+v+U.length := by
  apply Int.lt_of_not_ge
  intro late
  have endlap := (end_lap f.late f.cur f.power f.stop f.start f.fit).1
  by_cases far : o+s+3*v+U.length ≤ t
  · have pow : seg w (s+v) (O.d*U.length) = wpow U O.d := by
      simpa only [Int.one_mul,f.power] using seg_per f.late.per s 1 (O.d*U.length)
    have := f.stop
    have := f.fit
    have := f.start
    have σ := read.born fw pow n hit (by omega) (by omega) (by omega) (by omega)
    apply endlap
    apply Straight.shift (c:=2*v) _ (fun i => f.late.per.add_mul i 2)
    exact read.carrier (n.run hX) n.cur hit (by omega) (by omega) (by omega) (by omega)
  · have σ := short.enter read n low (by omega) hit
    apply endlap
    exact read.carrier (n.run hX) n.cur hit (by omega) (by omega) entry (by omega)

/-- If the last `g` laps are in the strip, the highest gate
is impossible, even if the first `d + 3` laps were hidden. -/
theorem Short.high (short : Short R w g)
    (read : Strip (C.ln X) z.val w o l r)
    (n : C.Dir X) (gH : g + (O.e + 4) ≤ H) (hit : (T).agree z n.e ((T).cut n H))
    (start : o+l ≤ (T).cut n (O.e + 4)) (stop : (T).cut n H ≤ o+r) : False := by
  let ρ := n.run hX
  let i := ρ.q + (O.e+4)*(n.val.p : Int)
  change o+l ≤ ρ.at ρ.q + (O.e+4)*n.val.p at start
  have start' : o+l ≤ ρ.at i := by unfold i Line.Run.at at *;omega
  have hs : ρ.at (i+↑(g*n.val.p:Nat)) ≤ (T).cut n H := by
    have le := (T).cut_mono n (by omega : (O.e:Int)+4+g ≤ H)
    change ρ.at ρ.q + ((O.e:Int)+4+g)*n.val.p ≤ _ at le
    rw [Int.add_mul] at le
    unfold i Line.Run.at at *
    omega
  have shown := read.letters ρ hit (u:=i) (k:=g*n.val.p)
    (by have := ρ.q_ge; have := O.e_two n.val.p; unfold i;rw [Int.add_mul];omega)
    hs start' (by omega)
  apply short _ n.cur (ρ.at i-o)
  rw [n.val.length_V, ← shown, ← sg_eq_seg]
  exact n.val.sg_phase (ρ.q_phase.add (O.e+4)) _ (by omega)

end Paths.Scene.Measure
