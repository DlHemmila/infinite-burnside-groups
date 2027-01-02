import InfiniteBurnside.Odd.Medium.Read93

/-! The two gates used in the one-copy case. -/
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

theorem prev_spot (per : Per w v) (sp : Spot R w v U 15 x s y) :
    Spot R w v U 15 (x-v) (s-v) (y-v) := by
  have := sp.shift per (-1)
  simpa only [Int.neg_mul,Int.one_mul,Int.sub_eq_add_neg] using this

namespace Window
variable (W : Window X a b c P D U w s v)
include W

theorem exact_on (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) ((s-v).toNat+10*U.length))
    (on : (𝕋).agree (address X c) ((𝕋).e W.π) ((𝕋).cut W.π k)) :
    enters O (C.pt a.1) (C.pt c.1) P w (s-v) U k := by
  have p := sp.pos;have fit := sp.fits;have xs := sp.xs
  have vis : W.o+W.β' ≤ (𝕋).σ W.π := by
    have sh : (𝕋).a W.π < (𝕋).σ W.π + (𝕋).p W.π := by
      change (W.π.run X.2).at (W.π.run X.2).q < (W.π.run X.2).σ + (W.π.1.p:Int)
      have : (W.π.run X.2).q < (W.π.run X.2).s + W.π.1.p := (W.π.1.up_spec _).2
      unfold Line.Run.at;omega
    rw [W.Pline.loc,W.Pline.per] at sh;have := W.visible;omega
  obtain ⟨H,st,len⟩ := W.copy W.π (by omega) ac vis on
  rw [W.Pline.loc] at len
  have front : H = lead P w (s-v) := by
    have fst : H <+: O.pref ((C.pt a.1)⁻¹*C.pt c.1) := by
      obtain ⟨D,e⟩ := st.word;rw [e];exact List.prefix_append ..
    have h := (goes (prev_spot T.late.per sp) (by omega) (k:=10) (by omega) (by decide)).mpr ac
    have hit := (List.prefix_append _ _).trans h
    have sz := length_sg w (by omega : 0≤s-v)
    have el : H.length=(lead P w (s-v)).length := by unfold lead;rw [List.length_append];omega
    exact (List.append_inj (fst.choose_spec.trans hit.choose_spec.symm) el).1
  obtain ⟨D,e⟩ := st.word
  rw [front,W.Pline.word,←List.append_assoc] at e
  exact ⟨_, e.symm⟩

theorem excluded : ¬ Hit 𝕋 (address X b) (move (lapStep S w v (C.pt a.1*S.ev P)) W.π) := by
  rw [W.moveP];rintro ⟨k,f,c,e⟩;exact W.final c e

theorem prev_base (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y<4*v) :
    enters O (C.pt a.1) (C.pt b.1) P w (s-v) U 6 := by
  have xs := sp.xs;have yl := sp.yl
  exact (goes (prev_spot T.late.per sp) (by omega) (m:=(s-v).toNat+6*U.length) (k:=6)
    (by omega) (by decide)).mpr (T.reach.mono (by omega))

/-- A high exit of the first copy or a low exit of its translate. -/
theorem left [Ungapped O] (d : O.d=6) (full : C.Full)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U 15 x s y)
    (x2 : 2*(v:Int)<x) (y4 : y<4*v)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) (s.toNat+10*U.length)) :
    Gap R w v s U.length ∧
    ∃ m : C.Dir X.1, Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) (s.toNat+U.length) m.1 ∧
      (Often m.1 (fun e => enters O (C.pt a.1) e P w (s-v) U 20) ∨
       (Often m.1 (fun e => ¬ enters O (C.pt a.1) e P w (s-v) U 15) ∧
        Often W.ι.1 (fun t => enters O (C.pt a.1) t P w (s-v) U 20))) := by
  have xs := sp.xs;have yl := sp.yl;have xl := sp.xl;have p := sp.pos;have fit := sp.fits
  have vis := W.clear
  haveI := Gates.good97 (T:=𝕋) W.row.six
  have ag := W.through T (by omega) (by omega) ac
  have gp := gap d full W.V sp y4 (by omega) W.row (Gates.down ag (by omega)) W.ne
  have cl := clear_row d W.V W.row (left_clean T.late.per gp)
  have on : counted 𝕋 (address X b) W.π := W.Pline.on
  obtain ⟨k,f,C₀,ek⟩ := Gates.in_chain W.row.lag
    (Gates.down ag (show low 𝕋 W.π ≤ _ by rw [W.row.lp];omega)) on W.ne
  obtain ⟨m,early,dir⟩ := W.row.left C₀ ek W.excluded (Gates.down ag (by omega)) W.ne
  rw [show W.o+s-v+(v:Int)=W.o+s by omega] at early
  have base := W.prev_base T sp x2 y4
  refine ⟨gp,m,(W.parts d T m (by omega) (by omega) ac early (by omega) (by omega)).1,?_⟩
  rcases dir with ⟨_,high⟩|⟨lo,miss⟩
  · exact .inl (W.Pline.shows (ι:=m) d base (k:=20) (by decide) high)
  · have h := (W.row.last _ W.moveP cl C₀ ek).resolve_left (fun x => by have := x.1;omega)
    exact .inr ⟨W.misses T sp x2 y4 m miss,W.Pline.shows (ι:=W.ι) d base (k:=20) (by decide) h⟩

end Window
end Paths.Scene.Measure.Lap15
