import InfiniteBurnside.Odd.Medium.Assemble93
import InfiniteBurnside.Odd.Medium.Split93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

open Gates.L15
local notation "𝕋" => tree X.property
local notation "Λ" => Gates.law97.law
variable {g : G} {o : Int} {β : Nat} {π η ι : C.Dir X.1}

namespace Window
variable (W : Window X a b c P D U w s v)
include W
theorem through (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (l : s-v ≤ r) (h : r ≤ 6*v)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) r) :
    (𝕋).agree (address X b) (address X c) (W.o+r) := by
  have fit := W.row.fit;have vis := W.visible
  obtain ⟨L,eq⟩ := ac
  exact Sees.agree (by omega)
    ⟨0,fun _ _ => ⟨_,_,h,W.seen _ _ _ T.base (by omega)⟩⟩
    ⟨0,fun _ _ => ⟨_,_,Nat.le_refl _,W.seen _ _ _ eq l⟩⟩

theorem fail (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (m : C.Dir X.1)
    (l : s-v ≤ r) (h : r ≤ 6*v)
    (off : ¬ (𝕋).agree ((𝕋).e ((𝕋).rev m)) (address X b) (W.o+r)) :
    ¬ ∃ j₀, ∀ j, j₀≤j → Rch O (C.pt a.1) P w (m.1.back j) r := by
  rintro ⟨j₀,all⟩
  have fit := W.row.fit;have vis := W.visible
  apply off
  show Line.Agree (C.ln X.1) m.rev.e.1 (address X b).1 (W.o+r)
  rw [m.e_rev]
  refine Sees.agree (by omega) ⟨j₀,fun j hj => ?_⟩
    ⟨0,fun _ _ => ⟨_,_,h,W.seen _ _ _ T.base (by omega)⟩⟩
  obtain ⟨L,e⟩ := all j hj
  exact ⟨_,_,Nat.le_refl _,W.seen _ _ _ e l⟩

theorem misses (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y<4*v) (m : C.Dir X.1)
    (off : ¬ (𝕋).agree ((𝕋).e ((𝕋).rev m)) ((𝕋).e W.π) ((𝕋).cut W.π 15)) :
    Often m.1 (fun t => ¬ enters O (C.pt a.1) t P w (s-v) U 15) := by
  have xs := sp.xs;have yl := sp.yl;have fit := sp.fits
  let r := (s-v+15*U.length).toNat
  have hr : (r:Int)=s-v+15*U.length := by unfold r;omega
  have at15 : (𝕋).cut W.π 15=W.o+r := by unfold Clock.Tree.cut;rw [W.Pline.loc,W.Pline.per];omega
  have no := W.fail T m (r:=r) (by omega) (by omega) (fun g => off
    ((𝕋).trans _ _ _ _ (by rw [at15];exact g) W.Pline.on))
  have z := sp.shift T.late.per (-1)
  rw [show s+ -1*(v:Int)=s-v by omega] at z
  intro i
  apply Classical.byContradiction; intro bad
  exact no ⟨i,fun j hj => (goes z (by omega) (k:=15) (by omega) (by decide)).mp
    (Classical.byContradiction fun h => bad ⟨j,hj,h⟩)⟩

theorem copy (m : C.Dir X.1) (l : s-v ≤ r)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) r) (start : W.o+W.β' ≤ (𝕋).σ m)
    (on : (𝕋).agree (address X c) ((𝕋).e m) ((𝕋).cut m k)) :
    ∃ H, Str O (C.pt a.1) (C.pt c.1) m.1 (m.run X.2).q k H ∧
      (H.length:Int) = P.length+((𝕋).a m-W.o) := by
  obtain ⟨L,eq⟩ := ac
  have fit := W.row.fit;have vis := W.visible
  have g := W.seen _ _ _ eq l
  exact g.run (by omega) eq m (m.run X.2).q_phase (m.run X.2).q_ge start
    (Line.Agree.mono (show Line.Agree _ _ _ _ from on)
      (by change _ ≤ (m.run X.2).at (m.run X.2).q+(k:Int)*m.1.p; unfold Line.Run.at;omega))

theorem record [Ungapped O] (d : O.d=6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (l : s-v ≤ r) (h : r ≤ 6*v)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) r)
    (m : C.Dir X.1) (start : W.o+W.β'≤ (𝕋).σ m)
    (on : counted 𝕋 (address X c) m) {i : Nat} (ge : 6 ≤ i)
    (miss : ¬ (𝕋).agree (address X b) ((𝕋).e m) ((𝕋).cut m i)) :
    ∃ q H, Str O (C.pt a.1) (C.pt c.1) m.1 q 15 H ∧ ¬ H ++ wpow m.1.V i <+: O.pref ((C.pt a.1)⁻¹*C.pt b.1) := by
  obtain ⟨H,st,len⟩ := W.copy m l ac start (k:=15) on
  refine ⟨_,_,st,?_⟩
  rintro ⟨L,e⟩
  have st' : Str O (C.pt a.1) (C.pt b.1) m.1 (m.run X.2).q i H :=
    ⟨(m.run X.2).q_phase,⟨L,by rw [←e,List.append_assoc]⟩,st.src⟩
  have r' := (W.seen _ _ _ T.base (by omega)).laps
    (by have := W.visible;have := W.row.fit;omega) T.base m (by omega) st'
    (by have := (𝕋).start m;omega)
  apply miss
  exact Line.Agree.mono r' (by
    change (m.run X.2).at (m.run X.2).q+(i:Int)*m.1.p ≤ _;unfold Line.Run.at;omega)

theorem parts [Ungapped O] (d : O.d=6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (m : C.Dir X.1)
    (lo : s-v ≤ t) (hi : t+11*U.length ≤ 6*v)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) (t.toNat+10*U.length))
    (sp : EarlySplit 𝕋 (address X b) (address X c) (W.o+t) U.length m)
    (t0 : 0≤t) (far : s-v ≤ t+U.length) :
    Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) (t.toNat+U.length) m.1 ∧
    ¬ Rch O (C.pt a.1) P w (C.pt c.1) (t.toNat+11*U.length) := by
  have fit := W.row.fit;have vis := W.visible;have v0 := W.row.pos
  refine ⟨⟨W.fail T m (by omega) (by omega) ?_,
    W.record d T (by omega) (by omega) ac m (by have := sp.visible;omega) sp.on (i:=6) (by decide) sp.miss⟩,?_⟩
  · intro ag
    have := ((𝕋).birth m _).mp ((𝕋).symm _ _ _ ((𝕋).trans _ _ _ _ ag (Gates.down sp.common (by omega))))
    have := sp.born;omega
  · intro rch
    have hh : t+11*U.length ≤ 6*v := by have := W.row.room;have := W.row.fit;omega
    exact sp.off (Gates.down (W.through T (by omega) (by omega) rch) (by omega))
end Window
end Paths.Scene.Measure.Lap15
