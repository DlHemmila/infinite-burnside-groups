import InfiniteBurnside.Odd.Medium.High93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

/-- The back of the reversed central copy continues the central word
from the left for arbitrarily many laps. -/
theorem past_center (d : O.d = 6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y<4*v)
    (W : Window Z b a c (S.winv D) (S.winv P) (S.winv U) (rv S.bar w) (revCut s v U) v)
    (k : Nat) : ∃ i₀, ∀ i, i₀ ≤ i → enters O (C.pt a.1) (W.ι.1.back i) P w s U k := by
  let r := revCut s v U
  obtain ⟨tail,base,revTail⟩ := central_factor T sp x2 y4
  have rev : O.pref ((C.pt b.1)⁻¹*C.pt a.1) = lead (S.winv D) (rv S.bar w) r ++ wpow W.ι.1.V 15 ++ S.winv (lead P w s) := by
    rw [reflect O _ (C.pt b.1),base,S.winv_append,S.winv_append,S.winv_wpow,W.Cline.word,revTail,List.append_assoc]
  obtain ⟨i₀,far⟩ := far_laps (k:=9) d (W.ι.run Z.2).q_phase W.start rev k
  refine ⟨i₀,fun i hi => ?_⟩
  have h := (far i hi).2
  rw [W.Cline.word,show k+6+9 = 15+k by omega,wpow_add _ 15,←List.append_assoc _ (wpow _ 15),
      List.append_assoc _ (wpow _ k)] at h
  unfold enters
  rw [reflect O (W.ι.1.back i) _,h,S.winv_append,S.winv_append,S.winv_wpow,S.winv_winv,S.winv_winv]
  exact List.prefix_append ..

theorem right_gate [Ungapped O] (fr : Framed O) (sep : NoReturn.Separated O)
    (d : O.d=6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y<4*v)
    (right : Misled C d Z b a c (S.winv D)) (uq : Unique R w v U s)
    (miss : ¬ enters O (C.pt a.1) (C.pt c.1) P w s U 11) (gp : Gap R w v s U.length)
    (bar : Barrier O (C.pt a.1) (C.pt b.1) P D w v s U) :
    RightGate Z (C.pt a.1) (C.pt b.1) (C.pt c.1) P D w v s U := by
  have xs := sp.xs; have yl := sp.yl;have f := sp.fits;have p := sp.pos
  let r := revCut s v U
  let q := r-v
  have hr : r = -(s+15*(U.length:Int))+6*v := rfl
  have hq : q = -(s+15*(U.length:Int))+5*v := by unfold q;omega
  have lw := S.length_winv U
  have spr := sp.reverse.shift (reversed_late T.late).per 6
  rw [show -(s + ((15*U.length:Nat):Int)) + 6*v = r by omega] at spr
  have sq := prev_spot T.flip.late.per spr
  have block := spot_block T (sp.shift T.late.per 1) (by omega) (by omega) (sn:=s.toNat+v) (by omega) 0 (by decide)
  have out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) (s.toNat+11*U.length) :=
    fun h => miss ((goes sp (by omega) (k:=11) (by omega) (by decide)).mpr h)
  have reach := (T.either fr d block (C.pt c.1)).resolve_left (fun e => out (e.mono (by omega)))
  have read : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) (q.toNat+10*(S.winv U).length) :=
    reach.mono (by omega)
  have enter := (goes sq (by omega) (k:=10) (by omega) (by decide)).mpr read
  obtain ⟨W⟩ := prepare fr sep d full mv T.flip spr (by omega) (by omega) right (unique_rev uq) enter
  have stop : ¬ Often W.ι.1 (fun t => enters O (C.pt b.1) t (S.winv D) (rv S.bar w) q (S.winv U) 20) := by
    intro seen
    obtain ⟨l,f⟩ := past_center d T sp x2 y4 W 25
    obtain ⟨i,h,g⟩ := seen l
    rw [hq] at g
    exact (bar _ g).2 (f i h)
  have limit : ¬ enters O (C.pt b.1) (C.pt c.1) (S.winv D) (rv S.bar w) q (S.winv U) 20 := by
    rw [hq];exact fun h => miss (bar _ h).1
  rcases W.right d T.flip spr (by omega) (by omega) read (right_clean T.late.per gp) stop limit with
    early | ⟨m,j,H,st,dep,h,high,low⟩
  · exact .inl early
  · refine .inr ⟨m,j,H,st,dep,h,high,?_⟩
    intro k
    obtain ⟨i₀,f⟩ := past_center d T sp x2 y4 W k
    obtain ⟨i,hi,here⟩ := low i₀
    exact ⟨_,f i hi,here⟩
end Paths.Scene.Measure.Lap15
