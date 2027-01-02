import InfiniteBurnside.Odd.Medium.FirstCopy93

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

abbrev NotThird (X : Observer C) (b : Point C) (o s : Int) (U : List A) :=
  (∀ n : C.Dir X.1, n.1.V = U → (tree X.2).a n = o+s →
   (tree X.2).agree (address X b) ((tree X.2).e n) (o+s+((15*U.length:Nat):Int)) →
   ∃ k f, Gates.Chain (tree X.2) Λ (address X b) k f ∧ (f k).line=n) → False

/-- The window of translation and the window on which both targets are
visible can have different starting positions, but have the same offset. -/
structure Window (X : Observer C) (a b c : Point C) (P D U : List A) (w : Int → A) (s : Int) (v : Nat) where
  o : Int
  β : Nat
  β' : Nat
  η : C.Dir X.1
  π : C.Dir X.1
  ι : C.Dir X.1
  V : ClockSight X.2 (address X b) w v o β (C.pt a.1*S.ev P)
  row : Table X b o β s v w (C.pt a.1*S.ev P) U η π
  Pline : Fixed X b o U (s-v) (C.pt a.1*S.ev P) w π
  Cline : Fixed X b o U s (C.pt a.1*S.ev P) w ι
  moveP : move (lapStep S w v (C.pt a.1*S.ev P)) π = ι
  final : ∀ {k f}, Gates.Chain (tree X.2) Λ (address X b) k f → (f k).line=ι → False
  clear : (β:Int) ≤ s-2*v+9*U.length
  visible : (β':Int) ≤ s-2*v+9*U.length
  seen : ∀ y m T', O.pref ((C.pt a.1)⁻¹*y) = P ++ (seg w 0 m ++ T') → s-v ≤ m →
    Sees X a b P w v D β' o y m T'
  ne : Gates.value (tree X.2) Λ ((C.ln X.1).kap 200) (address X b) ≠
       Gates.value (tree X.2) Λ ((C.ln X.1).kap 200) (address X c)

theorem window_of [Ungapped O] (d : O.d=6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (V : ClockSight X.2 (address X b) w v o β (C.pt a.1*S.ev P))
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y < 4*v)
    (uq : Unique R w v U s)
    (e : Early X b o β v s w (C.pt a.1*S.ev P) U η)
    (vis : (β:Int) ≤ s-2*v+9*U.length) (no : NotThird X b o s U)
    {β' : Nat} (vis' : (β':Int) ≤ s-2*v+9*U.length)
    (seen : ∀ y m T', O.pref ((C.pt a.1)⁻¹*y) = P ++ (seg w 0 m ++ T') → s-v ≤ m →
      Sees X a b P w v D β' o y m T')
    (ne : Gates.value 𝕋 Λ ((C.ln X.1).kap 200) (address X b) ≠ Gates.value 𝕋 Λ ((C.ln X.1).kap 200) (address X c)) :
    Nonempty (Window X a b c P D U w s v) := by
  have xu := sp.xl;have xs := sp.xs;have yl := sp.yl;have p0 := sp.pos;have fit := sp.fits
  have s1 := sp.shift V.late.per (-1)
  rw [show s+ -1*(v:Int)=s-v by omega] at s1
  obtain ⟨π,fP,sp'⟩ := fixed_on V d full s1 (by omega) (by omega)
  obtain ⟨ι,fC,sc'⟩ := fixed_on V d full sp (by omega) (by omega)
  have moving := fP.moves (n:=ι) mv V.late.per (by omega) (by rw [Int.sub_add_cancel];exact fC)
  have d6 := d97 (C:=C) d X.2
  haveI := Gates.good97 (T:=𝕋) d6
  refine ⟨o,β,β',η,π,ι,V,?_,fP,fC,moving,?_,vis,vis',seen,ne⟩
  · obtain ⟨i,ip,iq⟩ := e.front
    have start : (𝕋).σ η ≤ o+s-v-v+9*U.length := by
      have := (𝕋).cut_mono η ip;rw [iq] at this;unfold Clock.Tree.cut at this;have := (𝕋).start η;omega
    refine ⟨d6,lag97 (C:=C) d X.2,sharp97 (C:=C) d X.2,
      LapD.shift V (K:=15) (Γ:=Λ) (by omega) rfl (by show (O.d:Int)≤25;omega) full mv,
      LapD.twin V (K:=15) (A₀:=Gates.law97) (by omega) rfl (by show (O.d:Int)≤25;omega) full mv,
      by omega,by omega,by omega,by rw [fP.loc];omega,fP.per,⟨by omega,fP.on,?_⟩,?_,e.per,?_,
      e.on,e.front,e.low,e.transfer π fP,between_small d V sp y4 vis uq e.per e.front e.on⟩
    · change low 𝕋 π + v ≤ _;rw [low_eq,fP.per,fP.loc];omega
    · intro h;exact stops V s1 (by omega) (by omega) π fP.per (by omega) (Gates.down h (by omega))
    · intro h
      exact stops V (sp.shift V.late.per (-2)) (by omega) (by omega) η e.per (by omega)
        (Gates.down h (by unfold Clock.Tree.cut;rw [e.per];have := e.first;omega))
  · intro k f ch he
    apply no
    intro n hv ha on
    have eq : n = ι := by
      have pn : (𝕋).p n=U.length := by show (n.1.p:Int)=_;rw [←n.1.length_V,hv]
      apply Classical.byContradiction;intro nn
      exact (𝕋).only n ι (low 𝕋 ι) 0 nn
        (Gates.swap (Gates.down on (by rw [low_eq,fC.loc,fC.per];omega)) fC.on)
        (by decide) (by rw [ha];omega) (by rw [low_eq,fC.per,fC.loc,d6,ha,pn];omega)
    exact ⟨k,f,ch,he.trans eq.symm⟩

theorem observes (d : O.d=6)
    (V : ClockSight X.2 (address X b) w v o β (C.pt a.1*S.ev P))
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y < 4*v)
    (hb : (β:Int)≤ s-2*v+9*U.length)
    (see : ∀ y m T', O.pref ((C.pt a.1)⁻¹*y) = P ++ (seg w 0 m ++ T') → s-2*v+15*U.length ≤ m →
      View (C.ln X.1) (C.pt a.1*S.ev P) w β m T' y) :
    ∀ y m T', O.pref ((C.pt a.1)⁻¹*y) = P ++ (seg w 0 m ++ T') → s-v ≤ m →
      Sees X a b P w v D β o y m T' := by
  have fit := sp.fits;have xs := sp.xs;have yl := sp.yl;have p := sp.pos
  have hp := (sp.shift T.late.per (-2)).part (i:=9) (j:=6) (by decide)
  rw [show s + -2*(v:Int)+((9*U.length:Nat):Int)=↑(s-2*v+9*U.length).toNat by omega] at hp
  intro y m T' e l
  exact (see _ _ _ T.base (by omega)).sees d T.late V (see _ _ _ e (by omega)) (by have := V.hi;omega)
    sp.cur hp (by omega) (by omega) (by omega)
end Paths.Scene.Measure.Lap15
