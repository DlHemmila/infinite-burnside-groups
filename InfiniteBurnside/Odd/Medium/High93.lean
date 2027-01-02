import InfiniteBurnside.Odd.Medium.FarLap93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

variable {n : Line O} {a₀ c₀ t₀ : G} {q : Int}

/-- The two uses of the triangle rule force an overlap
in opposite orientations. The long initial stem has to be removed
before comparing the two periodic words. -/
theorem no_low [Ungapped O] (d : O.d = 6) (sep : NoReturn.Separated O)
    (cur : R.Cur n.V) (ph : n.Phase q) (src : n.vtx q = a₀ * S.ev L)
    (ac : O.pref (a₀⁻¹*c₀) = L ++ wpow n.V 10 ++ N)
    (miss : ¬ wpow n.V 6 ++ N <:+ O.pref (t₀⁻¹*c₀))
    (low : ¬ H ++ wpow n.V 15 <+: O.pref (a₀⁻¹*t₀))
    (high : Often n (fun e => H ++ wpow n.V 20 <+: O.pref (a₀⁻¹*e))) : False := by
  have lap := R.cur_lap _ cur
  obtain ⟨i₀,far⟩ := far_laps (k:=4) d ph src ac 5
  obtain ⟨i₁,size⟩ := far_length n a₀ (H.length + 20*n.p)
  obtain ⟨i,le,D,g⟩ := high (i₀+i₁)
  obtain ⟨lt,h⟩ := far i (by omega)
  let e := q + -(5:Int)*n.p
  let B := n.W ++ sg n.lab (n.pos i) e
  change O.pref ((n.back i)⁻¹*c₀) = B ++ wpow n.V 15 ++ N at h
  have keep := (clip15 R d cur t₀ h).resolve_right miss
  have cut : O.pref (a₀⁻¹*n.back i) = (H ++ wpow n.V 14) ++ wpow n.V 6 ++ D := by
    rw [List.append_assoc H,←wpow_add];exact g.symm
  obtain ⟨Y,ey⟩ := sixth d lap cut (t:=t₀)
    (by rw [List.append_assoc,←wpow_succ'];exact low)
  rw [wpow_succ' _ 5,←List.append_assoc (H ++ _)] at cut
  have ya : S.winv D ++ S.winv n.V <+: O.pref ((n.back i)⁻¹*a₀) := by
    rw [reflect O a₀ _,cut,S.winv_append,S.winv_append,←List.append_assoc]
    exact List.prefix_append ..
  have ye : S.winv D ++ S.winv n.V <+: O.pref ((n.back i)⁻¹*t₀) := by
    rw [reflect O t₀ _,ey,S.winv_append,S.winv_append,←List.append_assoc]
    exact List.prefix_append ..
  rcases List.prefix_or_prefix_of_prefix keep ye with u|u
  · obtain ⟨W,hw⟩ := u.trans ya
    rw [wpow_succ' _ 5,←List.append_assoc B] at hw
    rw [show (15:Nat)=5+10 from rfl, wpow_add _ 5, ←List.append_assoc B] at h
    rw [List.append_assoc _ (wpow _ 10)] at ac h
    have ad := cut_address ac h
    rw [wpow_succ _ 9, List.append_assoc n.V, ← List.append_assoc _ n.V] at ac
    exact sep lap ac hw.symm ad
  · have len := size i (by omega)
    rw [reflect O a₀ _,←g,S.length_winv,List.length_append,List.length_append,length_wpow,n.length_V] at len
    have join : B ++ wpow n.V 6 = n.W ++ sg n.lab (n.pos i) (q+n.p) := by
      change n.pos i ≤ q + -(5:Int)*n.p at lt
      rw [sg_split _ lt (by omega : q + -(5:Int)*n.p ≤ q+n.p),n.sg_phase (ph.add (-5)) 6 (by omega),←List.append_assoc]
    rw [join] at u
    obtain ⟨Y',eq⟩ := u
    obtain ⟨l,m,eq'⟩ := in_middle (N:=[]) (by rw [List.append_nil];exact eq : S.winv D ++ S.winv n.V ++ Y' = n.W ++ sg n.lab (n.pos i) (q+n.p) ++ [])
      (by rw [S.length_winv];omega) (by simp)
    exact no_reversed_lap R n (by omega) eq'

theorem Window.start (W : Window X a b c P D U w s v) :
    W.ι.1.vtx (W.ι.run X.2).q = C.pt a.1 * S.ev (lead P w s) := by
  rw [W.Cline.start,lead,S.ev_append,mul_assoc]

theorem Window.high (W : Window X a b c P D U w s v) [Ungapped O] (d : O.d=6)
    (sep : NoReturn.Separated O) (full : C.Full) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y<4*v)
    (hit : enters O (C.pt a.1) (C.pt c.1) P w s U 10)
    (miss : ¬ enters O (C.pt a.1) (C.pt c.1) P w s U 11) :
    Gap R w v s U.length ∧ LeftGate X (C.pt a.1) (C.pt b.1) (C.pt c.1) P w v s U := by
  have xs := sp.xs; have yl := sp.yl;have p := sp.pos;have f := sp.fits
  have reach := (goes sp (by omega) (k:=10) (by omega : ((s.toNat+10*U.length:Nat):Int)=_) (by decide)).mp hit
  obtain ⟨gp,m,pm,h⟩ := W.left d full T sp x2 y4 reach
  refine ⟨gp,m,pm,h.resolve_right ?_⟩
  rintro ⟨bad,t⟩
  obtain ⟨j,H,st,dep⟩ := pm.2
  obtain ⟨N,ac⟩ := hit
  obtain ⟨l,u⟩ := back_misses d sp.cur m.cur sp.seven ac.symm ((goes sp (by omega) (k:=10) (by omega : ((s.toNat+10*U.length:Nat):Int)=_) (by decide)).mpr (T.reach.mono (by omega))) miss st dep
  obtain ⟨i,hi,poor⟩ := bad l
  exact no_low (H:=lead P w (s-v)) (c₀:=C.pt c.1) (t₀:=m.1.back i) (N:=N)
    d sep W.ι.cur (W.ι.run X.2).q_phase W.start (by rw [W.Cline.word];exact ac.symm)
    (by rw [W.Cline.word];exact u i hi) (by rw [W.Cline.word];exact poor) (by rw [W.Cline.word];exact t)
end Paths.Scene.Measure.Lap15
