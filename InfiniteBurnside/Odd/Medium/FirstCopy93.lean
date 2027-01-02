import InfiniteBurnside.Odd.Medium.Positions93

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

open Clock

structure Early (X : Observer C) (b : Point C) (o : Int) (β v : Nat) (s : Int)
    (w : Int → A) (g : G) (U : List A) (η : C.Dir X.1) : Prop where
  per : (tree X.2).p η = U.length
  front : ∃ i : Int, 0 ≤ i ∧ (tree X.2).cut η i = o+s-v-v+9*U.length
  on : (tree X.2).agree (address X b) ((tree X.2).e η) (o+s-v-v+15*U.length)
  first : o+s-v-v-5*U.length ≤ (tree X.2).a η
  low : (tree X.2).D (address X b) ≤ o+s-v-v+10*U.length
  transfer : ∀ m, Fixed X b o U (s-v) g w m →
    (Gates.Good (tree X.2) Λ (address X b) (o+β) (o+5*v) v η ∧ move (lapStep S w v g) η = m) ∨
    (Gates.Veiled (tree X.2) Gates.law97 (address X b) (o+β) (o+5*v) v (move (lapStep S w v g)) η m ∧
      o+s-v-v-5*U.length ≤ (tree X.2).a η)

theorem show_first [Ungapped O] (d : O.d=6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (V : ClockSight X.2 (address X b) w v o β g)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y < 4*v)
    (vis : (β:Int)≤x-2*v-1) :
    ∃ η, Early X b o β v s w g U η := by
  have p0 := sp.pos;have xs := sp.xs;have yl := sp.yl
  obtain ⟨m,F,st⟩ := fixed_on V d full (sp.shift V.late.per (-2)) (by omega) (by omega)
  have ll : low 𝕋 m = o+s-v-v+15*U.length := by rw [low_eq,F.loc,F.per];omega
  have on := F.on
  refine ⟨m,F.per,⟨9,by decide,by unfold Tree.cut;rw [F.loc,F.per];omega⟩,Gates.down on (by rw [ll];omega),by rw [F.loc];omega,?_,?_⟩
  · have off : (𝕋).D ((𝕋).e m) < (𝕋).cut m (𝕋).d := (𝕋).off m
    rw [d97 d X.2] at off;unfold Tree.cut at off;rw [F.loc,F.per] at off
    have eq := (𝕋).dep _ _ _ ((𝕋).symm _ _ _ on) (show _ < low 𝕋 m by omega)
    omega
  · intro n Fn
    refine .inl ⟨⟨by omega,on,?_⟩,?_⟩
    · change low 𝕋 m+v ≤ _;omega
    · exact F.moves mv V.late.per (by omega) (by rw [show s+ -2*(v:Int)+v=s-v by omega];exact Fn)

theorem veil_first [Ungapped O] (fr : Framed O) (sep : NoReturn.Separated O)
    (d : O.d=6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y < 4*v)
    {l : Line O} {q : Int} (rl : l.rev = C.ln X.1) (st : Str O (C.pt a.1) (C.pt b.1) l q 34 H)
    (hb : (β:Int) = s-2*v+9*U.length)
    (V : ClockSight X.2 (address X b) w v o β (C.pt a.1*S.ev P))
    (near : View (C.ln X.1).rev (C.pt a.1*S.ev P) w 0 (6*v) D (C.pt b.1))
    (vw : View (C.ln X.1) (C.pt a.1*S.ev P) w β (6*v) D (C.pt b.1))
    (hid : ∀ r : Nat, (r:Int) = x-2*v-1 → ¬ View (C.ln X.1) (C.pt a.1*S.ev P) w r (6*v) D (C.pt b.1))
    (n₂ : C.Dir X.1) (hV₂ : n₂.1.V = U) {q₂ : Int} (ph₂ : n₂.1.Phase q₂)
    (vt₂ : n₂.1.vtx q₂ = C.pt a.1*S.ev P * S.ev (sg w 0 (s - 2 * v)))
    (out : (𝕋).D (address X b) ≤ o+s-2*v+10*U.length)
    (ag : (𝕋).agree (address X b) (address X c) (o+s-2*v+15*U.length))
    (ne : Gates.value 𝕋 Λ ((C.ln X.1).kap 200) (address X b) ≠ Gates.value 𝕋 Λ ((C.ln X.1).kap 200) (address X c)) :
    Early X b o β v s w (C.pt a.1*S.ev P) U n₂ := by
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p:Int) = _;rw [← n₂.1.length_V,hV₂]
  obtain ⟨i₀,at₀,on₀,only⟩ := hidden_only fr d full mv sp x2 y4 (by omega) V near vw hid n₂ hV₂ ph₂ vt₂
  have bound := price_five (i:=i₀) d sep T sp x2 y4 rl st hb V vw hid n₂ p₂
    (by rw [at₀];omega) (Gates.down on₀ (by omega)) only ag ne
  have first : o+s-v-v-5*U.length ≤ (𝕋).a n₂ := by
    have := Int.mul_le_mul_of_nonneg_right (show (i₀:Int) ≤ 14 by omega) (show (0:Int) ≤ U.length by omega)
    unfold Tree.cut at at₀; rw [p₂] at at₀;omega
  refine ⟨p₂,⟨i₀,by omega,by rw [at₀];omega⟩,Gates.down on₀ (by omega),first,by omega,?_⟩
  intro n₁ F
  right; refine ⟨?_,first⟩
  let g := C.pt a.1*S.ev P
  let k : Nat := 15
  have sp : Spot R w v U k x s y := sp
  have hβ : (β:Int) = s-2*v+((9*U.length:Nat):Int) := by omega
  have sz : 15 ≤ k := Nat.le_refl 15
  have per := T.late.per
  have u0 := sp.pos; have xs := sp.xs;have yl := sp.yl;have yu := sp.yu;have xl := sp.xl
  have fits := sp.fits
  have p₁ := F.per
  have ha₁ : (𝕋).a n₁ = o + s - v := by rw [F.loc];omega
  let q₁ := (n₁.run X.2).q
  have hq₁ : (n₁.run X.2).q = q₁ := rfl
  have hs₁ : (n₁.run X.2).s ≤ q₁ := (n₁.run X.2).q_ge
  have hV₁ := F.word
  have ph₁ : n₁.1.Phase q₁ := (n₁.run X.2).q_phase
  have vt₁ : n₁.1.vtx q₁ = g * S.ev (sg w 0 (s-v)) := F.start
  have sp2 := sp.shift per (-2)
  have np₁ : n₁.1.p = U.length := by rw [← n₁.1.length_V, hV₁]
  have sp1 := sp.shift per (-1)
  have np₂ : n₂.1.p = U.length := by rw [← n₂.1.length_V, hV₂]
  have p₂ : (𝕋).p n₂ = U.length := by show (n₂.1.p : Int) = _; rw [np₂]
  have d7 : (𝕋).d = 6 := by change (O.d : Int) = 6; omega
  have vt₂' : n₂.1.vtx q₂ = g * S.ev (sg w 0 (s + -2 * v)) := by
    rw [vt₂, show s - 2 * (v : Int) = s + -2 * v by omega]
  have ph12 : n₂.1.Phase (q₂ + ((9 * U.length : Nat) : Int)) := by
    have := ph₂.add 9
    rwa [np₂, show (9 : Int) * (U.length : Int) = ((9 * U.length : Nat) : Int) by omega] at this
  have vt12 : n₂.1.vtx (q₂ + ((9 * U.length : Nat) : Int)) = g * S.ev (sg w 0 β) := by
    have := sp2.vertices hV₂ ph₂ (by omega) vt₂' (j := β) (by omega) (by omega)
    rw [← this]; congr 1; omega
  have hk12 : ((((k - 9) * U.length : Nat)) : Int) = ((k * U.length : Nat) : Int) - ((9 * U.length : Nat) : Int) := by
    have := Nat.add_mul 9 (k - 9) U.length
    rw [show 9 + (k - 9) = k by omega] at this
    omega
  have k127 := Nat.mul_le_mul_right U.length (show 6 ≤ k - 9 by omega)
  obtain ⟨hs₂, at₂, on₂⟩ := ClockSight.sit V n₂ ph12 vt12 (j := k - 9) (by
      rw [np₂, hV₂]
      have := sp2.part (i := 9) (j := k - 9) (by omega)
      rw [← this]; congr 1) (by omega) (Int.le_refl _) (by rw [np₂]; omega)
  have on₂ : (𝕋).agree (address X b) ((𝕋).e n₂) (o + (s - 2 * v) + ((k * U.length : Nat) : Int)) := by
    have e : (n₂.run X.2).at (q₂ + ((9 * U.length : Nat) : Int) + ((k - 9 : Nat) : Int) * n₂.1.p) =
        o + (s - 2 * v) + ((k * U.length : Nat) : Int) := by
      rw [np₂, ← Int.natCast_mul]; unfold Line.Run.at at *; omega
    show Line.Agree _ _ _ _
    rw [← e]; exact on₂
  let i := i₀
  have hi := at₀
  unfold Tree.cut at hi;rw [p₂] at hi
  have ip := Int.mul_nonneg (show (0:Int) ≤ i₀ by omega) (show (0:Int)≤U.length by omega)
  -- a translate of the hidden line
  obtain ⟨u₂, tr₂⟩ := (lap_moves mv per (hV₁.trans hV₂.symm) (y := s - 2 * v) (by omega) ph₂ ph₁ vt₂
    (by rw [show s - 2 * (v : Int) + v = s - v by omega]; exact vt₁)).2
  have im := Int.mul_le_mul_of_nonneg_right (show (i₀ : Int) ≤ 18 by omega) (show (0 : Int) ≤ U.length by omega)
  have H : Gates.Veiled 𝕋 Gates.law97 (address X b) (o + β) (o + 5 * v) v (move (lapStep S w v g)) n₂ n₁ := by
    refine ⟨fun e => ?_, by rw [p₂, p₁], ⟨9 - i₀, by show -(9 : Int) ≤ _; omega, by show _ ≤ (9 : Int); omega, ?_⟩, by omega, by rw [ha₁]; omega, ?_, ?_, ?_, ?_⟩
    · rw [e] at ha₁; omega
    · rw [ha₁, p₁, Int.sub_mul]; omega
    · show _ ≤ (𝕋).cut n₁ 9
      unfold Tree.cut; rw [ha₁, p₁]; omega
    · -- the hidden line is left where its translate is left
      intro j j19 h
      have jk : j ≤ k := by
        apply Int.le_of_not_gt
        intro gt
        have m := Int.mul_le_mul_of_nonneg_right (show (k : Int) + 1 ≤ j by omega) (show (0 : Int) ≤ U.length by omega)
        rw [Int.add_mul, Int.one_mul, ← Int.natCast_mul] at m
        have ea₁ : (𝕋).a n₁ = (n₁.run X.2).at (n₁.run X.2).q := rfl
        have hx : (n₁.run X.2).at (q₁ + (y - s) + 1) ≤ (𝕋).cut n₁ j := by
          unfold Tree.cut; rw [ea₁, p₁, hq₁]; unfold Line.Run.at; omega
        have aq : (n₁.run X.2).at q₁ = o + s - v := by rw [← ha₁, ea₁, hq₁]
        have r := (V.read n₁ (x := q₁ + (y - s) + 1) (by omega) (Line.Agree.mono h hx)
          (by unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)).2.1
        apply sp1.right
        have r1 := r (q₁ + (y - s)) (by omega) (by omega) (by unfold Line.Run.at at *; omega)
        have r2 := r (q₁ + (y - s) - U.length) (by omega) (by omega) (by unfold Line.Run.at at *; omega)
        have lp := n₁.1.per (q₁ + (y - s) - U.length)
        rw [np₁, show q₁ + (y - s) - (U.length : Int) + U.length = q₁ + (y - s) by omega] at lp
        rw [show y + -1 * (v : Int) - U.length = (n₁.run X.2).at (q₁ + (y - s) - U.length) - o by unfold Line.Run.at at *; omega,
          show y + -1 * (v : Int) = (n₁.run X.2).at (q₁ + (y - s)) - o by unfold Line.Run.at at *; omega, ← r1, ← r2, lp]
      have m := Int.mul_le_mul_of_nonneg_right jk (show (0 : Int) ≤ U.length by omega)
      rw [← Int.natCast_mul] at m
      refine Gates.down on₂ ?_
      unfold Tree.cut; rw [ha₁, p₁]; omega
    · exact only
    · -- the back end keeps its laps
      intro m gm h
      obtain ⟨um, trm⟩ := LapD.good_moves V (K := 15) (Γ := Gates.law97.law) (by omega) rfl full mv m gm
      have at12 : (n₁.run X.2).at (q₁ + ((9 * U.length : Nat) : Int)) =
          (n₂.run X.2).at (q₂ + ((9 * U.length : Nat) : Int)) + v := by
        have ea₁ : (𝕋).a n₁ = (n₁.run X.2).at (n₁.run X.2).q := rfl
        rw [at₂]; rw [ea₁, hq₁] at ha₁; unfold Line.Run.at at *; omega
      have vtm : n₁.1.vtx (q₁ + ((9 * U.length : Nat) : Int)) =
          lapStep S w v g * n₂.1.vtx (q₂ + ((9 * U.length : Nat) : Int)) := by
        rw [vt12, ← lapStep_vtx per g (by omega)]
        have := sp1.vertices hV₁ ph₁ (by omega) (by rw [vt₁]; congr 3; omega) (j := β + v) (by omega) (by omega)
        rw [← this]; congr 1; omega
      have ph1 : n₁.1.Phase (q₁ + ((9 * U.length : Nat) : Int)) := by
        have := ph₁.add 9
        rwa [np₁, show (9 : Int) * (U.length : Int) = ((9 * U.length : Nat) : Int) by omega] at this
      have le31 : (n₂.run X.2).at (q₂ + ((9 * U.length : Nat) : Int) + O.d * n₂.1.p) ≤ (𝕋).cut n₂ 25 := by
        unfold Tree.cut; rw [d, np₂, p₂]; unfold Line.Run.at at *; omega
      have h' : Line.Agree (C.ln X.1) m.rev.e.1 n₂.e.1 ((𝕋).cut n₂ 25) := h
      have r := (Line.splice_marks (ℓ := C.ln X.1) (n₂.run X.2) (n₁.run X.2) ph12 hs₂ ph1 (by omega)
        (hV₁.trans hV₂.symm) vtm at12 (Line.Agree.mono h' le31) (Line.Agree.refl _ _ _) le31).mp h'
      have s1 := (n₁.run X.2).stable tr₂ ((𝕋).cut n₂ 25 + v)
      have s2 := ((move (lapStep S w v g) m).rev.run X.2).stable trm.rev ((𝕋).cut n₂ 25 + v)
      change Line.Agree _ (move (lapStep S w v g) m).rev.e.1 (fun j => _ * m.rev.e.1 j) _ at s2
      change Line.Agree _ n₁.e.1 (fun j => _ * n₂.e.1 j) _ at s1
      exact (s2.trans r).trans s1.symm
  exact H
end Paths.Scene.Measure.Lap15
