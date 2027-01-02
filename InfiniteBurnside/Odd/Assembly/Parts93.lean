import InfiniteBurnside.Odd.Step.InsideLoss
import InfiniteBurnside.Odd.Gates.FrameD

/-!
# The frame from 93, with the remaining parts as named hypotheses

Six laps and the gates 15, 20, 25 (`model93`). For one odd `n ≥ 93` five statements are left. Each of them is about one stage `u` of the tower. The stage has the
rule of six laps (`Framed`), the rule of three laps (`Lost3`), no whole later lap in an overlap (`Separated`), and the rule for covered paths (`Covered`).

* `Short93`: the rule of six laps for a later lap without a run of 15 laps.
* `Medium93`: the same, if there is a run of 15 laps but none of 25.
* `Long93`: the same, if there is a run of 25 laps.
* `Inside93`: the rule of three laps for a later lap with a run of 25 laps, if only lines from inside are turned.
* `Cover93`: the rule for covered paths holds at the next stage. Proved in `Cover93`.

`Separated` follows from the frame and is not among them. Everything about the size of `n` in the frame is used in `room93`.
-/

set_option autoImplicit false

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated Covered)

section
noncomputable local instance gates93 : ReadingModel := model93

/-- **Short runs:** the periodic word has no run of 15 laps. -/
def Short93 (n : Nat) : Prop :=
  ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ShortWork r (clocked six_laps u) n

/-- **Medium runs:** a run of 15 laps, but none of 25. -/
def Medium93 (n : Nat) : Prop :=
  ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    MediumWork r (clocked six_laps u) n

/-- **Long runs:** a run of 25 laps, for the rule of six laps. -/
def Long93 (n : Nat) : Prop :=
  ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    LongWork r (clocked six_laps u) n

/-- **Long runs for the rule of three laps**, with lines from inside only. -/
def Inside93 (n : Nat) : Prop :=
  ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    InsideLoss r (clocked six_laps u) n

/-- **Covered paths:** the rule holds at the next stage, `advance s`. -/
def Cover93 (n : Nat) : Prop :=
  ∀ (hn : Room sixTurns.d n) (od : (n : Int) % 2 = 1) {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O)
    (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ∀ s : FrameStep r (clocked six_laps u) n (roomed hn u) od, Covered (advance s)

/-- **The frame.** For an odd `n ≥ 93` with the five statements the Thue-Morse words are different in `B(2, n)`, so this group is infinite. -/
theorem frame93 {n : Nat} (big : 93 ≤ n) (odd : n % 2 = 1)
    (short : Short93 n) (medium : Medium93 n) (long : Long93 n) (inside : Inside93 n) (cover : Cover93 n) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) :=
  infinite six_laps (room93 big) (by omega) (steps_of (pieces_of (by decide)
    { short := short, medium := medium, long := long, inside := inside, cover := cover (room93 big) (by omega) }))

end
end Paths.TowerD
