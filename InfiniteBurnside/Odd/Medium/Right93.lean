import InfiniteBurnside.Odd.Medium.Gates93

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

/-- Read in the direction of this observer. In the second case the
opposite end of the third copy misses lap 15 of the second. -/
def Outcomes (X : Observer C) (a b c : G) (P : List A) (w : Int → A)
    (s : Int) (v : Nat) (U : List A) (n : C.Dir X.1) : Prop :=
  (∃ m : C.Dir X.1, Parts O w v P a b c ((s-v).toNat+U.length) m.1 ∧
    ¬ enters O a c P w (s-v) U 11) ∨
  (∃ (m : C.Dir X.1) (j : Int) (H : List A),
    Str O a c m.1 j 15 H ∧ ¬ H ++ wpow m.1.V 15 <+: O.pref (a⁻¹*b) ∧
    enters O a c P w (s-v) U 15 ∧ Often m.1 (fun f => enters O a f P w (s-v) U 20) ∧
    Often n.1 (fun t => ¬ enters O a t P w (s-v) U 15))

namespace Window
variable (W : Window X a b c P D U w s v)
include W
theorem right [Ungapped O] (d : O.d=6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U 15 x s y)
    (x2 : 2*(v:Int)<x) (y4 : y<4*v)
    (ac : Rch O (C.pt a.1) P w (C.pt c.1) ((s-v).toNat+10*U.length))
    (clean : Clean R w v s U.length)
    (blocked : ¬ Often W.ι.1 (fun t => enters O (C.pt a.1) t P w (s-v) U 20))
    (limit : ¬ enters O (C.pt a.1) (C.pt c.1) P w (s-v) U 20) :
    Outcomes X (C.pt a.1) (C.pt b.1) (C.pt c.1) P w s v U W.ι := by
  have xs := sp.xs;have yl := sp.yl;have xl := sp.xl;have p := sp.pos;have fit := sp.fits
  have vis := W.clear
  haveI := Gates.good97 (T:=𝕋) W.row.six
  have ag := W.through T (by omega) (by omega) ac
  have cl := clear_row d W.V W.row clean
  have stop : ¬ (𝕋).agree (address X b) ((𝕋).e W.η) (W.o+s-v-v+16*U.length) := by
    obtain ⟨i,ip,ic⟩ := W.row.start
    have h := (𝕋).cut_mono W.η ip;rw [ic] at h;unfold Clock.Tree.cut at h
    have := (𝕋).start W.η
    intro u
    exact stops W.V (sp.shift T.late.per (-2)) (by omega) (by omega) W.η W.row.hp (by omega) (Gates.down u (by omega))
  have a10 : (𝕋).agree (address X b) (address X c) (W.o+s-v+10*U.length) := Gates.down ag (by omega)
  have early : (∃ n, EarlySplit 𝕋 (address X b) (address X c) (W.o+s-v) U.length n) →
      Outcomes X (C.pt a.1) (C.pt b.1) (C.pt c.1) P w s v U W.ι := by
    rintro ⟨n,split⟩
    rw [show W.o+s-v=W.o+(s-v) by omega] at split
    obtain ⟨parts,off⟩ := W.parts d T n (by omega) (by omega) ac split (by omega) (by omega)
    exact .inl ⟨n,parts,fun h => off ((goes (prev_spot T.late.per sp) (by omega) (k:=11) (by omega) (by decide)).mp h)⟩
  by_cases has : Hit 𝕋 (address X b) W.π
  · obtain ⟨k,f,C₀,ek⟩ := has
    have base := W.prev_base T sp x2 y4
    obtain ⟨hi,out⟩ := (W.row.last _ W.moveP cl C₀ ek).resolve_right
      (fun high => blocked (W.Pline.shows (ι:=W.ι) d base (k:=20) (by decide) high))
    by_cases on : counted 𝕋 (address X c) W.π
    · have ax : (𝕋).agree (address X b) (address X c) (W.o+s-v+15*U.length) := by
        rw [←W.row.lp]
        exact (𝕋).trans _ _ _ _ W.Pline.on ((𝕋).symm _ _ _ on)
      have low' : ¬ (𝕋).agree (address X c) ((𝕋).e W.π) ((𝕋).cut W.π 20) :=
        fun h => limit (W.exact_on T sp x2 ac (k:=20) h)
      obtain ⟨m,cnt,off,vis,back⟩ := W.row.continued C₀ ek W.excluded ax low' W.ne hi
      obtain ⟨q,H,st,dep⟩ := W.record d T (by omega) (by omega) ac m (by have := W.visible;omega)
        cnt (i:=15) (by decide) off
      exact .inr ⟨m,q,H,st,dep,W.exact_on T sp x2 ac (k:=15) on,
        W.Pline.shows (ι:=m) d base (k:=20) (by decide) back,W.misses T sp x2 y4 W.ι out⟩
    · exact early (W.row.skip stop a10 W.ne C₀ ek W.excluded cl hi on)
  · exact early (W.row.without stop a10 W.ne has)
end Window
end Paths.Scene.Measure.Lap15
