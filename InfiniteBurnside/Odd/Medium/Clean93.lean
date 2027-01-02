import InfiniteBurnside.Odd.Medium.WordGap93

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

/-- A smaller run between the first two peaks cannot overlap either by a lap. -/
def Clean (R : Ranks O) (w : Int → A) (v : Nat) (s : Int) (p : Nat) : Prop :=
  ∀ W t, R.Cur W → W.length < p → seg w t (15*W.length) = wpow W 15 →
    s-2*v+9*p < t → s-2*v+15*p < t+15*W.length →
    t < s-v → t+15*W.length < s-v+p → False

theorem left_clean {p : Nat} (per : Per w v) (gp : Gap R w v s p) : Clean R w v s p := by
  intro W t h l eq lo longer _ hi
  apply gp W (t+1*v) h l (by rw [seg_per per];exact eq) <;> omega

theorem right_clean (per : Per w v) (gp : Gap R w v s U.length) :
    Clean R (rv S.bar w) v (revCut s v U) (S.winv U).length := by
  intro W t h l eq lo longer mid hi
  rw [seg_rv] at eq
  have inv := congrArg S.winv eq
  rw [S.winv_winv,S.winv_wpow] at inv
  have lw := S.length_winv W
  have lu := S.length_winv U
  unfold revCut at lo longer mid hi
  exact gp (S.winv W) (-t-↑(15*W.length)+4*v) (R.cur_inv _ h) (by omega)
    (by rw [lw,seg_per per];exact inv) (by omega) (by omega) (by omega)

theorem unique_rev (uq : Unique R w v U s) :
    Unique R (rv S.bar w) v (S.winv U) (revCut s v U) := by
  intro W t cv eq h
  rw [seg_rv] at h
  have inv := congrArg S.winv h
  rw [S.winv_winv,S.winv_wpow] at inv
  rw [S.length_winv] at eq
  obtain ⟨i,e⟩ := uq _ _ (R.cur_inv _ cv) (by rwa [S.length_winv])
    (by rw [S.length_winv];exact inv)
  refine ⟨-i-6,?_⟩
  unfold revCut;rw [Int.sub_mul,Int.neg_mul];omega

abbrev Table (X : Observer C) (b : Point C) (o β : Int) (s : Int) (v : Nat)
    (w : Int → A) (g : G) (U : List A) (η π : C.Dir X.1) :=
  Row (tree X.2) (address X b) (o+s-v) U.length v (o+β) (o+5*v)
            (move (lapStep S w v g)) η π

theorem clear_row [Ungapped O] (d : O.d=6)
    (V : ClockSight X.2 (address X b) w v o β g)
    (row : Table X b o β s v w g U η π)
    (cl : Clean R w v s U.length)
    (m : C.Dir X.1) (on : counted 𝕋 (address X b) m)
    (l : o+s-v-v+15*U.length < low 𝕋 m)
    (r : low 𝕋 m < o+s-v+15*U.length) : False := by
  have small := row.small _ on l r
  have ne : η ≠ m := by intro e; rw [←e,row.hp] at small;omega
  have p := row.pos
  have vis := (row.visible_after _ on l).resolve_right ne
  have sm := (𝕋).start m
  have a0 : o+β ≤ (𝕋).a m := by have := row.clear;omega
  have pn : π ≠ m := by intro e;rw [←e,row.pp] at small;omega
  have shared := Gates.swap (Gates.down row.gp.2.1 (show low 𝕋 m ≤ low 𝕋 π by rw [row.lp];omega)) on
  have upper : (𝕋).a m < o+s-v := by
    apply Int.lt_of_not_ge;intro ht
    exact (𝕋).only m π (low 𝕋 m) 0 (Ne.symm pn) ((𝕋).symm _ _ _ shared) (by decide)
      (by have := (𝕋).start π;have := row.pa;omega)
      (by rw [low_eq,row.six];have := (𝕋).p_pos m;omega)
  have upper' : low 𝕋 m < o+s-v+U.length := by
    apply Int.lt_of_not_ge;intro ht
    exact (𝕋).one π m _ 0 pn (by rw [row.pp];omega) shared (by decide)
      (by rw [row.pa];omega) (by rw [row.pa,row.pp];omega)
  have pp : (𝕋).p m = m.1.V.length := by rw [m.1.length_V];rfl
  have step := display d V m on (by have := row.room;omega) a0
  rw [low_eq,pp] at l upper'
  exact cl _ _ m.cur (by omega) step (by omega) (by omega) (by omega) (by omega)
end Paths.Scene.Measure.Lap15
