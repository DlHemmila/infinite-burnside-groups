import InfiniteBurnside.Odd.Medium.Return93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

/-- The exact 15/10 boundary in (6.3). All objects, including the two
observers' chains, are obtained from the stage and the misreadings. -/
theorem edge [Ungapped O] (fr : Framed O) (cov : NoReturn.Covered O)
    (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) : Edge93 C d := by
  intro a b c X Z w v P D U x s y r T sp x2 y4 left right ir ac
  have sep : NoReturn.Separated O := cov.separated
  have xs := sp.xs; have yl := sp.yl;have f := sp.fits;have p := sp.pos
  have uq := unique fr cov d full mv T sp x2 y4 left right ir ac
  have hit := (goes sp (by omega) (k:=10) (by omega : (r:Int)=_) (by decide)).mpr ac
  have miss : ¬ enters O (C.pt a.1) (C.pt c.1) P w s U 11 := by
    obtain ⟨_,_,_,way,st,low,ne⟩ := left
    intro h
    exact one_side_left fr d full mv T sp x2 y4 way st low ne (m:=r+U.length) (by omega)
      ((goes sp (by omega) (k:=11) (by omega) (by decide)).mp h)
  have early := (goes (prev_spot T.late.per sp) (by omega) (k:=10)
    (by omega : ((r-v:Nat):Int)=_) (by decide)).mpr (ac.mono (Nat.sub_le r v))
  obtain ⟨W⟩ := prepare fr sep d full mv T sp x2 y4 left uq early
  obtain ⟨gp,l⟩ := W.high d sep full T sp x2 y4 hit miss
  obtain ⟨n,pn,high⟩ := id l
  obtain ⟨j,H,st,dep⟩ := pn.2
  have bar := barrier_of_high d cov T sp x2 y4 hit miss n.cur st dep high
  have g := right_gate fr sep d full mv T sp x2 y4 right uq miss gp bar
  exact contact_after d cov T sp x2 y4 hit miss l g
end Paths.Scene.Measure.Lap15
