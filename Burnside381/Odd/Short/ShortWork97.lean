import Burnside381.Odd.Short.StripD
import Burnside381.Odd.Step.Parts97

/-! Section 5 of docs/odd.md, assembled at the interface of `Step/Pieces`.
The proof uses the prior stage's rules and (O). No other strip,
phase, price, or tower induction hypothesis is added. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
namespace Paths.Scene.Measure.ShortD
open RealN
attribute [local instance] LapD.leastModel
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} [Ungapped O] [Narrow O]
    {a b u z : Point C} {w : Int → A} {v : Nat} {P D : List A} {h : Int}

/-- Both sides present, both kinds of missing side, and a turn
between two observers. In the last case use (5.4), Fork.short. -/
theorem fork97 (d : O.d = 6) (big : 48 ≤ h)
    (fr : Framed O) (three : Lost3 O) (apart : NoReturn.Separated O)
    (fail : Fails R C a b u z P w v D) (short : Short R w 16)
    (q : (views111 (Policy.safePolicy C (by omega : 6 ≤ O.d))).Fork h 19
      (LeftLine 16 a b P) (RightLine 16 a b D) a b u z) : False := by
  let K := Policy.safePolicy C (by omega : 6 ≤ O.d)
  have top : K.top = 26 := by change 3*O.d-2+2*O.e=26; have : O.d=O.e+1 := rfl; omega
  have fit : Reading.Fit (O.d+3) (K.top+4) h := by rw [d,top];constructor <;> omega
  have room : 2*((K.top:Int)+4) + 2*((O.d:Int)+3) + 19 ≤ 2*h+2 := by omega
  apply q.short fit room
  · intro X Z c xl zr xs zs
    obtain ⟨s,e,U,J,f⟩ := from_late fail.late
    obtain ⟨H,Q,six,pre,post⟩ := extract d f fail.base
    exact pair f d fr apart three short (faces d xl xs pre)
      (faces d zr zs (by rw [S.length_winv,S.length_winv];exact post)) six
  · intro Z zr zs
    exact left_out d big fr apart three fail short zr zs (.inl rfl)
  · intro Y Z c zr turn zs
    exact left_out d big fr apart three fail short zr zs (.inr ⟨Y,turn⟩)
  · intro X xl xs
    have y : RightLine 16 b a (S.winv P) X := by unfold RightLine; rwa [S.winv_winv]
    exact left_out d big fr apart three fail.flip short.flip y xs (.inl rfl)
  · intro X Y c xl xs turn
    have y : RightLine 16 b a (S.winv P) X := by unfold RightLine; rwa [S.winv_winv]
    exact left_out d big fr apart three fail.flip short.flip y xs (.inr ⟨Y,turn.flip⟩)

theorem short_work (r₀ : Raw R) (six : 6 ≤ O.d) (d : O.d = 6)
    {n : Int} (big : 97 ≤ n) (fr : Framed O) (three : Lost3 O)
    (apart : NoReturn.Separated O) :
    ShortWork r₀ six n := by
  intro a b u z w v P D fail short q
  have lo : (Policy.safePolicy (allScene r₀) six).low = 16 := by
    change 3*O.d-2=16
    omega
  rw [lo] at short q
  exact fork97 d (by omega : 48 ≤ n/2) fr three apart fail short q

end Paths.Scene.Measure.ShortD

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN

/-- This is the short field of both Parts and Pieces. -/
theorem short97 {n : Nat} (big : 97 ≤ n) {i : Nat} (u : Level n i)
    (fr : Framed u.O) (l3 : Lost3 u.O) (sep : NoReturn.Separated u.O) (r : Raw u.plan.ranks) :
    letI := model 0
    letI : Ungapped u.O := fr.ungapped
    letI : Narrow u.O := l3.narrow
    ShortWork r (clocked six_laps u) n := by
  letI := model 0
  letI : Ungapped u.O := fr.ungapped
  letI : Narrow u.O := l3.narrow
  intro a b p q w v P D fail sh f
  exact ShortD.short_work r (clocked six_laps u) (by rw [u.clock];rfl) (by omega : 97 ≤ (n:Int)) fr l3 sep fail sh f

end Paths.TowerD
