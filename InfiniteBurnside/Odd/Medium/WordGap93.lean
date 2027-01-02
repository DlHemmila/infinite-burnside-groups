import InfiniteBurnside.Odd.Medium.FirstStep93
import InfiniteBurnside.Odd.Medium.Hidden93
import InfiniteBurnside.Odd.Medium.Finish93

/-! A gap in the set of positions of powers in the word. It applies to
the other observer without identifying the two trees. -/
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

def Gap (R : Ranks O) (w : Int → A) (v : Nat) (s : Int) (p : Nat) : Prop :=
  ∀ W t, R.Cur W → W.length < p → seg w t (15*W.length) = wpow W 15 →
    s-v+9*p < t → s-v+15*p < t+15*W.length → t+15*W.length ≤ s+10*p → False

theorem display (d : O.d=6) (V : ClockSight X.2 (address X b) w v o β g)
    (m : C.Dir X.1) (on : counted 𝕋 (address X b) m) (hi : low 𝕋 m ≤ o+5*v)
    (lo : o+β ≤ (𝕋).a m) :
    seg w ((𝕋).a m-o) (15*m.1.V.length) = wpow m.1.V 15 := by
  have r := (window_word V m on d hi lo).1
  rw [m.1.length_V, ← m.1.sg_phase (m.run X.2).q_phase 15 rfl]
  have e : (m.run X.2).q + ((15 : Nat) : Int) * m.1.p = (m.run X.2).q + ((15 * m.1.p : Nat) : Int) := by omega
  rw [e, sg_eq_seg]
  apply seg_congr
  intro i hi'
  rw [r ((m.run X.2).q + i) (by omega) (by omega)]
  congr 1
  show (m.run X.2).at (m.run X.2).q - o + i = _
  unfold Line.Run.at; omega

theorem place_between [Ungapped O] (d : O.d = 6) (full : C.Full)
    (V : ClockSight X.2 (address X b) w v o β g)
    (sp : Spot R w v U 15 x s y) (vis : β ≤ x-1)
    (cv : R.Cur L) (lt : L.length < U.length)
    (pw : seg w t (15*L.length) = wpow L 15) (beg : s+9*U.length < t)
    (fin : t+15*L.length ≤ 5*v) :
    ∃ m : C.Dir X.1, (𝕋).p m = L.length ∧ low 𝕋 m ≤ o+t+15*L.length ∧
      (𝕋).agree (address X b) ((𝕋).e m) (o+t+15*L.length) := by
  have sz := sp.pos;have xs := sp.xs;have vp := V.lo
  obtain ⟨n₀,q₀,hq₀,hV₀⟩ : ∃ (n₀ : Line O) (q₀ : Int), n₀.Phase q₀ ∧ n₀.V = L := by
    obtain ⟨j₀, hr⟩ := V.pin
    obtain ⟨i₀, hr⟩ := hr j₀ (Nat.le_refl _)
    obtain ⟨Q', T', f', _, _⟩ := hr i₀ (Nat.le_refl _)
    have hp := (C.ln X.1).far_pref i₀ ((address X b).1 j₀)
    rw [f', sg_split w (by omega : β ≤ t) (by omega : t ≤ 5 * (v : Int)),
      sg_split w (by omega : t ≤ t + ((15 * L.length : Nat) : Int)) (by omega), sg_eq_seg w t, pw] at hp
    rw [show 15=6+9 by rfl,wpow_add] at hp
    obtain ⟨Y, n, q, lY, way, hq, hV, hvtx⟩ := full L (Q' ++ sg w β t)
      (wpow L 9 ++ (sg w (t + (((6 + 9) * L.length : Nat) : Int)) (5 * v) ++ T')) cv
      (by rw [d]; simpa only [List.append_assoc] using hp) 1
    exact ⟨n, q, hq, hV⟩
  have hp₀ : n₀.p = L.length := by rw [← hV₀, n₀.length_V]
  let good := fun i : Nat => w (t-1-i) = n₀.lab (q₀-(t-(t-1-i)))
  obtain ⟨m,hm,miss,earlier⟩ := first_fail good (t-s).toNat (by
    intro all
    have eq := same_len d sp.cur (L:=n₀) (by rw [hV₀];exact cv) sp.seven (δ:=q₀-t)
      (fun j l r => by
        have := all (t-1-j).toNat (by omega)
        unfold good at this
        rw [show t-1-↑(t-1-j).toNat=j by omega] at this
        rw [this];congr 1;omega)
    omega)
  have br : Break w n₀ q₀ t (t-1-m) := by
    refine ⟨by omega,miss,?_⟩
    intro i h1 h2
    have := earlier (t-1-i).toNat (by omega)
    unfold good at this
    rwa [show t-1-↑(t-1-i).toNat=i by omega] at this
  obtain ⟨n,q,hV,ph,bq,atq,_,on,_,_⟩ := V.place full (by rw [hV₀];exact cv) hq₀ (k:=15)
    (by omega) (by rw [hp₀];omega) (by rw [hp₀,hV₀];exact pw) br (by omega)
  have pp : n.1.p = L.length := by rw [←n.1.length_V,hV,hV₀]
  have r : (n.run X.2).q ≤ q := n.1.up_le_phase ph bq
  refine ⟨n,by change (n.1.p:Int) = _;rw [pp],?_,?_⟩
  · change (n.run X.2).at (n.run X.2).q + 15*(n.1.p:Int) ≤ _
    unfold Line.Run.at at *;omega
  · rw [show o+t+15*L.length=(n.run X.2).at (q+(15:Nat)*n.1.p) by unfold Line.Run.at at *;omega]
    exact on

theorem gap [Ungapped O] (d : O.d=6) (full : C.Full)
    (V : ClockSight X.2 (address X b) w v o β g)
    (sp : Spot R w v U 15 x s y) (y4 : y < 4*v) (vis : β ≤ x-v-1)
    (row : Row 𝕋 (address X b) (o+s-v) U.length v (o+β) (o+5*v)
            (move (lapStep S w v g)) η π)
    {φ : Int → Int} (ag : (𝕋).agree (address X b) (address X c) (o+s+10*U.length))
    (ne : Gates.value 𝕋 Λ φ (address X b) ≠ Gates.value 𝕋 Λ φ (address X c)) :
    Gap R w v s U.length := by
  haveI := Gates.good97 (T:=𝕋) row.six
  intro L t cv lt pw beg aft fin
  have vl := sp.yl
  obtain ⟨m,pm,le,on⟩ := place_between d full V (sp.shift V.late.per (-1)) (by omega)
    cv lt pw (by omega) (by omega)
  have hyp : counted 𝕋 (address X b) m := Gates.down on le
  have off : π ≠ m := by intro e;rw [←e,row.pp] at pm;omega
  have p0 := row.pos
  have b1 := row.gp.2.1
  have st : o+s-v+9*U.length < (𝕋).σ m := by
    apply Int.lt_of_not_ge;intro h
    exact (𝕋).only π m (low 𝕋 π) 9 off (Gates.swap b1 (Gates.down on (by rw [row.lp];omega)))
      (by decide) (by rw [row.pa,row.pp];omega) (by rw [low_eq,row.six];omega)
  apply row.empty (φ:=φ) (by rw [show o+s-v+(v:Int)+10*U.length=o+s+10*U.length by omega];exact ag)
    ne m hyp _ (by omega)
  apply Int.lt_of_not_ge;intro h
  exact (𝕋).only m π (low 𝕋 m) 0 (Ne.symm off)
    (Gates.swap hyp (Gates.down b1 (show low 𝕋 m ≤ low 𝕋 π by rw [row.lp];omega))) (by decide)
    (by have := (𝕋).start π;have := (𝕋).start m;have := row.pa;omega)
    (by rw [low_eq,row.six]; have := (𝕋).p_pos m;omega)
end Paths.Scene.Measure.Lap15
