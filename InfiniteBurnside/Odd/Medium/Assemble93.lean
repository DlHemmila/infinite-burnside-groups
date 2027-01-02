import InfiniteBurnside.Odd.Medium.Window93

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

/-- The same construction works from both ends. The price is different,
and we need only ten laps on the second copy. -/
theorem prepare [Ungapped O] (fr : Framed O) (sep : NoReturn.Separated O) (d : O.d = 6)
    (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U 15 x s y)
    (x2 : 2*(v:Int)<x) (y4 : y<4*v) (mis : Misled C d X a b c P)
    (uq : Unique R w v U s) (hit : enters O (C.pt a.1) (C.pt c.1) P w (s-v) U 10) :
    Nonempty (Window X a b c P D U w s v) := by
  let M := (s-v+10*U.length).toNat
  have hM : (M:Int)=s-v+10*U.length := by unfold M;have := sp.xs;omega
  have one := (goes (sp.shift T.late.per (-1)) (m:=M) (k:=10) (by have := sp.xs;omega) (by omega) (by decide)
    (P:=P) (a:=C.pt a.1) (t:=C.pt c.1)).mp (by rw [show s+ -1*(v:Int)=s-v by omega];exact hit)
  obtain ⟨L₀, q, H, way, st, low, ne⟩ := mis
  have L := T.late
  have base := T.base
  have per := L.per
  have vp := L.v_pos
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k16 := Nat.mul_le_mul_right U.length sp.size
  have p0 := L₀.p_pos
  have ne := value_ne d ne
  have sp2 := sp.shift per (-2)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Nat, (s₀ : Int) = s + -2 * v := ⟨(s + -2 * v).toNat, by omega⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Nat, e₀ = s₀ + 15 * U.length := ⟨_, rfl⟩
  have reach_c : Rch O (C.pt a.1) P w (C.pt c.1) e₀ := one.mono (by omega)
  have stop : (H.length : Int) + ((34 * L₀.p : Nat) : Int) < P.length + (s + -2 * v) + ((6 * U.length : Nat) : Int) := by
    apply Int.lt_of_not_ge
    intro le
    exact sp2.clash d (way.cur X.2) fun i h1 h2 => onWord st (one.mono (show e₀ ≤ M by omega)) (by omega) (by omega) (by omega) (by omega)
  -- the run of the observer lies on every path that shows the first copy
  have mvst : ∀ {y : G} {m : Nat} {T' : List A}, O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T') → e₀ ≤ m → Str O (C.pt a.1) y L₀ q 34 H := by
    intro y m T' wy le
    exact st.move reach_c ((show Rch O (C.pt a.1) P w y m from ⟨T', wy⟩).mono le) (by omega)
  have stb := mvst base (by omega)
  have near_b := view_near d stb low base
  rcases way with way | way
  · -- the deciding end lies on the side of a
    subst way
    obtain ⟨o, V⟩ := near_b.sight L (by omega)
    obtain ⟨η,e⟩ := show_first d full mv V sp x2 y4 (by omega)
    exact window_of d full mv V sp x2 y4 uq e (by omega)
      (fun hin => third_visible fr d full mv sp x2 y4 V (by omega) hin) (β':=0) (by omega)
      (observes d V T sp x2 y4 (by omega) (fun y m T' wy le => view_near d (mvst wy (by omega)) low wy)) ne
  · have rl : L₀.rev = C.ln X.1 := by rw [way, Line.rev_rev]
    have cl : R.Cur L₀.V := by
      have := (show C.Way X.1 L₀ from .inr way).cur X.2; exact this
    have sees : ∀ y m T', O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T') → s - 2 * v + ((15 * U.length : Nat) : Int) ≤ m →
        View (C.ln X.1) (C.pt a.1 * S.ev P) w (s₀ + 9 * U.length) m T' y := by
      intro y m T' wy le
      have := view_far fr d full cl sp2 (by omega) hs₀ (mvst wy (by omega)) low wy (by omega)
      rwa [rl] at this
    have far_b := sees (C.pt b.1) (6 * v) D base (by omega)
    have near := near_b
    rw [way] at near
    have hb : s₀ + 9 * U.length ≤ 2 * v := by omega
    obtain ⟨o, V⟩ := far_b.sight L hb
    have obs := observes d V T sp x2 y4 (by omega) (fun y m T' h h' => sees y m T' h (by omega))
    by_cases hid : ∃ r : Nat, (r : Int) = x - 2 * v - 1 ∧ View (C.ln X.1) (C.pt a.1 * S.ev P) w r (6 * v) D (C.pt b.1)
    · obtain ⟨r, hr, vr⟩ := hid
      obtain ⟨o', V'⟩ := vr.sight L (by omega)
      have := same_place L V V' far_b vr hb (by omega)
      rw [← this] at V'
      obtain ⟨η,e⟩ := show_first d full mv V' sp x2 y4 (by omega)
      exact window_of d full mv V' sp x2 y4 uq e (by omega)
        (fun hin => third_visible fr d full mv sp x2 y4 V' (by omega) hin) (by omega) obs ne
    · obtain ⟨f, fV, fk, fP, _⟩ := sp2.tile d full base hs₀ (by omega)
      have nx := away d (.inr way) sp2 (by omega) hs₀ stb low (by omega) f fV fk fP
      let n₂ : C.Dir X.1 := ⟨f.B.L, f.X.1, f.X.2, distinct nx, f.way⟩
      have vt : f.B.L.vtx f.B.q = C.pt a.1 * S.ev P * S.ev (sg w 0 (s - 2 * v)) := by
        rw [f.B.src, fP, S.ev_append, ← mul_assoc, ← sg_eq_seg, Int.zero_add, hs₀]
        congr 3
      have hid' : ∀ r : Nat, (r : Int) = x - 2 * v - 1 → ¬ View (C.ln X.1) (C.pt a.1 * S.ev P) w r (6 * v) D (C.pt b.1) := fun r hr vr => hid ⟨r, hr, vr⟩
      have lapU : seg w ((s₀ + 9 * U.length : Nat) : Int) U.length = U := by
        have := sp2.part (i := 9) (j := 1) (by omega)
        rw [Nat.one_mul, show wpow U 1 = U by simp [wpow]] at this
        rw [show ((s₀ + 9 * U.length : Nat) : Int) = s + -2 * v + ((9 * U.length : Nat) : Int) by omega]; exact this
      have out_b := exit_low (X := X) (a := a) (b := b) sep L (L := L₀) (k := 34) (by omega) rl stb base V far_b hb sp.cur lapU (by omega)
      obtain ⟨Tc,wc⟩ := one
      have agree : (𝕋).agree (address X b) (address X c) (o+M) :=
        Sees.agree (by omega)
          ⟨0,fun _ _ => ⟨_,_,by omega,obs _ _ _ base (by omega)⟩⟩
          ⟨0,fun _ _ => ⟨_,_,Nat.le_refl _,obs _ _ _ wc (by omega)⟩⟩
      have e := veil_first fr sep d full mv T sp x2 y4 rl stb (by omega) V near far_b hid'
        n₂ fV (q₂:=f.B.q) f.B.phase vt (by omega) (Gates.down agree (by omega)) ne
      exact window_of d full mv V sp x2 y4 uq e (by omega)
        (fun hin => third_hidden fr d full mv sp x2 y4 (by omega) V near far_b hid' n₂ fV (q₂:=f.B.q) f.B.phase vt hin)
        (by omega) obs ne
end Paths.Scene.Measure.Lap15
