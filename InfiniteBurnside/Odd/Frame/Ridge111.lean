import InfiniteBurnside.Odd.Frame.Symmetric
import InfiniteBurnside.Odd.Frame.CrossMarks
import InfiniteBurnside.Odd.Frame.RidgeLast
import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.Bend

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# The space of prices for the choice of a lift, for every `Bend`

`gap X Y Z` is the distance of the prices of `Y` and `Z` on `X` in laps, and zero if `X` is one of them. The space of `Ridge` uses `f (gap X Y Z)` for a `Bend`
`f`. Only the triangle inequality and the cuts of `f` are used. All facts about prices are stated in laps.
-/

namespace Paths.Scene.Policy
open Clock NoClock Tight
open Paths.Scene.Measure (Narrow)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} (K : Policy C) [Ungapped O] [W : Narrow O] {X Y Z U V F : α}
    {s t : Nat → G} {e k h f : Int}

/-- The price in laps. -/
theorem grid_dst : dst (K.grid X Y) (K.grid X Z) = 20100 * dst (K.lap X Y) (K.lap X Z) := by unfold grid dst; omega

/-- More than `d + 6 + k` laps in price show `k` laps. -/
theorem shows14 (ly : C.line Y) (lx : C.line X) (xy : X ≠ Y) (zy : Z ≠ Y) (tz : C.At Z s) {k : Nat} (hk : O.d ≤ k)
    (far : 20100 * (O.d + 6 + k : Int) < dst (K.grid Y X) (K.grid Y Z)) : C.Displays X Y k s := by
  obtain ⟨e, he⟩ := C.dep_exists ly xy (Coord.back_at lx)
  obtain ⟨r, hr⟩ := C.dep_exists ly zy tz
  have a := K.cost_any ly xy (Coord.back_at lx) he
  have b := K.cost_any ly zy tz hr
  exact display3 ly xy lx zy tz he hr hk (by unfold grid dst at far; omega)

theorem corridor10 (lx : C.line X) (ly : C.line Y)
    (xy : X ≠ Y) (zx : Z ≠ X) (tz : C.At Z s) (vis : C.Displays X Y (O.d + (O.e + 4)) s)
    (da : Dep (C.ln X) (C.ln Y).back e) (db : Dep (C.ln X) (C.ln Y).rev.back k) :
    let l := min ((C.ln X).kap 200 e) ((C.ln X).kap 200 k)
    l ≤ K.cash X Z ∧ K.cash X Z < l + (200 * (O.e * (C.ln X).p) + 801 * (C.ln X).p) := by
  have a := K.gain10 lx xy.symm (Coord.back_at ly) da
  have b := K.gain10 lx xy.symm (.inr ⟨ly,.inr rfl⟩) db
  obtain ⟨n,q,w,j,r⟩ := vis
  let m : C.Dir X := ⟨n,Y,ly,xy.symm,w⟩
  have seen := shown_cut (s:=s) lx m (a:=O.d + (O.e + 4)) (q:=q) (by omega) ⟨j,r⟩
  let z : C.Dest X := ⟨s,Z,zx,tz⟩
  let u := (tree lx).D m.e
  let v := (tree lx).D m.rev.e
  have de : Dep (C.ln X) m.val.rev.back u := (m.e.dep lx).choose_spec
  have df : Dep (C.ln X) m.val.back v := by
    rw [←m.e_rev];exact (m.rev.e.dep lx).choose_spec
  have dz : (tree lx).D z = u := by
    have off := (tree lx).off m
    have path : (tree lx).agree z m.e ((tree lx).cut m (O.d + (O.e + 4))) := seen
    exact (tree lx).dep _ _ _ ((tree lx).symm _ _ _ path)
      (Int.lt_of_lt_of_le off ((tree lx).cut_mono m (by change (O.d:Int) ≤ _; omega)))
  have ds : Dep (C.ln X) s u := by rw [← dz];exact (z.dep lx).choose_spec
  have cases : (u = e ∧ v = k) ∨ (u = k ∧ v = e) := by
    change Dep _ n.rev.back u at de
    change Dep _ n.back v at df
    rcases w with rfl|rfl
    · exact .inr ⟨Dep.unique de db,Dep.unique df da⟩
    · rw [Line.rev_rev] at de
      exact .inl ⟨Dep.unique de da,Dep.unique df db⟩
  have c := K.gain10 lx zx tz ds
  dsimp only
  by_cases ne : u = v
  · have eq : e = k := by omega
    have ue : u = e := by omega
    rw [ue] at c; rw [eq] at c ⊢; omega
  have top := K.split_price lx zx tz ds m (h:=v) rfl rfl ne seen
  rcases cases with ⟨j,k⟩|⟨j,k⟩ <;> rw [j,k] at top <;> omega

theorem arms10 {U V : α} (lx : C.line X) (ly : C.line Y)
    (xy : X ≠ Y) (ux : U ≠ X) (uy : U ≠ Y) (vx : V ≠ X) (vy : V ≠ Y)
    (far : 3 * O.d + 10 ≤ dst (K.lap Y X) (K.lap Y U))
    (far' : 3 * O.d + 10 ≤ dst (K.lap Y X) (K.lap Y V)) :
    dst (K.lap X U) (K.lap X V) ≤ O.d + 3 := by
  have de : O.d = O.e + 1 := rfl
  obtain ⟨i,da⟩ := C.dep_exists lx xy.symm (Coord.back_at ly)
  obtain ⟨j,db⟩ := C.dep_exists lx xy.symm (.inr ⟨ly,.inr rfl⟩)
  let l := min ((C.ln X).kap 200 i) ((C.ln X).kap 200 j)
  have go {Z} (zx : Z ≠ X) (zy : Z ≠ Y) (h : 3 * O.d + 10 ≤ dst (K.lap Y X) (K.lap Y Z)) :
      l ≤ K.cash X Z ∧ K.cash X Z < l + (200 * (O.e * (C.ln X).p) + 801 * (C.ln X).p) := by
    obtain ⟨s,tz⟩ := C.at_exists Z
    exact K.corridor10 lx ly xy zx tz (K.shows14 ly lx xy zy tz (k := O.d + (O.e + 4)) (by omega) (by rw [K.grid_dst]; omega)) da db
  have c := go ux uy far
  have c' := go vx vy far'
  apply Int.le_of_not_gt
  intro bad
  have := K.spread lx ux vx (k:=O.d+4) (by rw [K.grid_dst]; omega)
  rw [Int.sub_mul, Int.mul_assoc, Int.add_mul, O.d_mul] at this
  omega

theorem full_view10 (d : 6 ≤ O.d) (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) (z : C.Dest X) (tz : C.At Z z.1) (zY : Z ≠ Y)
    (far : 3 * O.d + 10 ≤ dst (K.lap Y X) (K.lap Y Z)) :
    ∃ m : C.Dir X, C.At Y m.e.val ∧ (tree lx).agree z m.e (lo (tree lx) (fun _ => (O.e : Int) + 4) m) := by
  have de : O.d = O.e + 1 := rfl
  obtain ⟨n, q, w, j, h⟩ := K.shows14 ly lx xy zY tz (k := O.d + (O.e + 4)) (by omega) (by rw [K.grid_dst]; omega)
  let m : C.Dir X := ⟨n, Y, ly, xy.symm, w⟩
  refine ⟨m, w.at_end C ly, ?_⟩
  exact shown_cut (s := z.1) lx m (a := O.d + (O.e + 4)) (q := q) (by omega) ⟨j, h⟩

theorem price_trail10 (d : 6 ≤ O.d) (lx : C.line X) (ly : C.line Y) (lz : C.line Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (fx : F ≠ X) (fy : F ≠ Y) (yz : Y ≠ Z)
    (a : 3 * O.d + 10 ≤ dst (K.lap Y X) (K.lap Y F))
    (b : 3 * O.d + 10 ≤ dst (K.lap Z X) (K.lap Z Y)) :
    K.lap X F = K.lap X Y ∨ K.lap X Y = K.lap X Z ∨ K.lap X F = K.lap X Z := by
  obtain ⟨s,t⟩ := C.at_exists F
  let p : C.Dest X := ⟨s,F,fx,t⟩
  obtain ⟨m,u,l⟩ := K.full_view10 d lx ly xy p t fy a
  let q : C.Dest X := ⟨m.e.1,Y,xy.symm,u⟩
  obtain ⟨n,v,r⟩ := K.full_view10 d lx lz xz q u yz b
  have e : q = m.e := Subtype.ext rfl
  rw [e] at r
  have h : Follows (tree lx) (fun _ => (O.e : Int) + 4) m.e n.e := .step r (.refl _)
  have j : Follows (tree lx) (fun _ => (O.e : Int) + 4) p n.e := .step l h
  obtain ⟨i,k⟩ := (K.good lx).two (wait9 lx) (by intro n; change (O.d : Int) + (O.e + 4) ≤ K.low; have := K.low_ge; omega) n.e
  have g : K.val lx p = K.val lx m.e ∨ K.val lx m.e = K.val lx n.e ∨ K.val lx p = K.val lx n.e := by
    have := k _ j
    have := k _ h
    have := k _ (.refl _)
    omega
  have ye : K.cash X Y = K.val lx m.e := (K.eval lx xy.symm u).trans (congrArg _ e)
  have ze : K.cash X Z = K.val lx n.e :=
    (K.eval lx xz.symm v).trans (congrArg _ (show (⟨n.e.1,Z,xz.symm,v⟩ : C.Dest X) = n.e from Subtype.ext rfl))
  have fe : K.cash X F = K.val lx p := K.eval lx fx t
  unfold lap
  rw [ye,ze,fe]
  rcases g with eq|eq|eq
  · left;rw [eq]
  · right;left;rw [eq]
  right;right;rw [eq]

theorem grid_cross10 (d : 6 ≤ O.d) (lx : C.line X) (lz : C.line Z) (lu : C.line U) (lv : C.line V)
    (xz : X ≠ Z) (ux : U ≠ X) (vx : V ≠ X) (uz : U ≠ Z) (vz : V ≠ Z)
    (far : 2 * O.d + 7 ≤ dst (K.lap X U) (K.lap X V)) (wide : K.top + O.d + 7 ≤ dst (K.lap Z U) (K.lap Z V)) :
    K.lap U X = K.lap U Z ∨ K.lap V X = K.lap V Z := by
  have := K.low_ge; have := K.top_ge
  have m : C.Displays U X O.d (C.ln V).back := K.shows14 lx lu ux vx (Coord.back_at lv) (Nat.le_refl _) (by rw [K.grid_dst]; omega)
  have q : C.Displays U Z K.top (C.ln V).back := K.shows14 lz lu uz vz (Coord.back_at lv) (by omega) (by rw [K.grid_dst]; omega)
  rcases across_marks lx lz xz m q with ⟨t, h, w⟩ | ⟨t, h, w⟩
  · left; unfold lap; rw [K.freeze lu lz uz ux.symm h w]
  right; unfold lap; rw [K.freeze lv lz vz vx.symm h w]

end Paths.Scene.Policy

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} (K : Policy C) {X Y Z U V : Observer C}

open Classical in
/-- The distance of two prices in laps, and zero if the observer is one of the two lines. -/
noncomputable def gap (X Y Z : Observer C) : Int := if X = Y ∨ X = Z then 0 else dst (K.lap X.val Y.val) (K.lap X.val Z.val)

theorem gap_eq (l : X ≠ Y) (r : X ≠ Z) : gap K X Y Z = dst (K.lap X.val Y.val) (K.lap X.val Z.val) := by
  rw [gap, if_neg (by simp [l, r])]

theorem gap_nonneg (X Y Z : Observer C) : 0 ≤ gap K X Y Z := by unfold gap dst; split <;> omega

theorem gap_zero (h : K.lap X.val Y.val = K.lap X.val Z.val) : gap K X Y Z = 0 := by unfold gap dst; split <;> omega

theorem gap_self (X Y : Observer C) : gap K X X Y = 0 := by unfold gap; simp

theorem gap_dist (e : 0 < gap K X Y Z) : X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z ∧ gap K X Y Z = dst (K.lap X.val Y.val) (K.lap X.val Z.val) := by
  have a : X ≠ Y := by rintro rfl; rw [gap_self] at e; omega
  have b : X ≠ Z := by rintro rfl; unfold gap at e; simp at e
  refine ⟨a, b, ?_, gap_eq K a b⟩
  rintro rfl; rw [gap_zero K rfl] at e; omega

theorem gap_sym (X Y Z : Observer C) : gap K X Y Z = gap K X Z Y := by
  by_cases a : X = Y
  · subst Y; rw [gap_self]; unfold gap; simp
  by_cases b : X = Z
  · subst Z; rw [gap_self]; unfold gap; simp
  rw [gap_eq K a b, gap_eq K b a]; unfold dst; omega

theorem gap_tri (X Y Z V : Observer C) (h : X ≠ Z) : gap K X Y V ≤ gap K X Y Z + gap K X Z V := by
  have := gap_nonneg K X Y Z; have := gap_nonneg K X Z V
  by_cases a : X = Y
  · subst Y; rw [gap_self]; omega
  by_cases b : X = V
  · subst V; rw [gap_sym, gap_self]; omega
  rw [gap_eq K a b, gap_eq K a h, gap_eq K h b]; unfold dst; omega

variable [Ungapped O] [W : Narrow O] (d : 6 ≤ O.d) (n : Int) (hn : 12 * (O.d : Int) + 1 ≤ n) (B : Ridge.Bend O.d K.top n)

include d hn in
theorem gap_fin (U V : Observer C) : ∃ xs : List (Observer C), ∀ X, B.H < B.f (gap K X U V) → X ∈ xs := by
  classical
  obtain ⟨xs, h⟩ := K.support54 U.val V.val
  let emb (a : α) : Option (Observer C) := if l : C.line a then some ⟨a, l⟩ else none
  refine ⟨xs.filterMap emb, fun X p => ?_⟩
  have big := (B.half _ (gap_nonneg K X U V)).mp p
  obtain ⟨xu, xv, _, e⟩ := gap_dist K (X := X) (Y := U) (Z := V) (by omega)
  refine List.mem_filterMap.mpr ⟨X.val, h _ X.property (distinct xu) (distinct xv) ?_, by simp [emb, X.property]⟩
  have de : O.d = O.e + 1 := rfl
  rw [K.grid_dst, ← e]; omega

/-- The space of prices. -/
noncomputable def ridge111 : Ridge.Space (Observer C) where
  D X Y Z := B.f (gap K X Y Z)
  u := B.u
  H := B.H
  pos := B.pos
  room := B.room
  sym X Y Z := by rw [gap_sym]
  diag X Y := by rw [gap_zero K rfl, B.zero]
  self X Y := by rw [gap_self, B.zero]
  tri X Y Z V h := Int.le_trans (B.mono _ _ (gap_nonneg K _ _ _) (gap_tri K X Y Z V h)) (B.sub _ _ (gap_nonneg K _ _ _) (gap_nonneg K _ _ _))
  weak := by
    intro X Y Z e
    have far := B.two _ (gap_nonneg K _ _ _) e
    obtain ⟨xy, xz, yz, k⟩ := gap_dist K (X := X) (Y := Y) (Z := Z) (by omega)
    refine B.one _ (gap_nonneg K _ _ _) ?_
    rw [gap_eq K xy.symm yz]
    exact K.W21 Y.property X.property (distinct xy.symm) (distinct yz.symm) (distinct xz.symm) (by omega)
  pin := by
    intro X Y Z e
    have far := B.four _ (gap_nonneg K _ _ _) e
    obtain ⟨xy, xz, yz, k⟩ := gap_dist K (X := X) (Y := Y) (Z := Z) (by omega)
    rw [gap_zero K (K.lock45 Y.property X.property (distinct xy.symm) (distinct yz.symm) (distinct xz.symm) (by omega)), B.zero]
  finite := gap_fin K d n hn B

local notation "P" => ridge111 K d n hn B

theorem extra111 : Ridge.Extra (P) where
  untied X Y Z := B.tie _ (gap_nonneg K X Y Z)
  symmetric := by
    intro X Y Z h
    have far := B.sym _ (gap_nonneg K X Y Z) h
    obtain ⟨xy, xz, yz, k⟩ := gap_dist K (X := X) (Y := Y) (Z := Z) (by omega)
    have de : O.d = O.e + 1 := rfl
    have small := B.one _ (gap_nonneg K Y X Z) (by
      rw [gap_eq K xy.symm yz]
      exact K.lap_symmetric X.2 Y.2 (distinct xy) (distinct xz.symm) (distinct yz.symm) (by omega))
    have := B.pos
    show 2 * B.f (gap K Y X Z) ≤ 3 * B.u
    omega
  arms := by
    intro Y X U V h l
    have h := B.three _ (gap_nonneg K Y X U) h
    have l := B.three _ (gap_nonneg K Y X V) l
    obtain ⟨yx, yu, xu, f⟩ := gap_dist K (X := Y) (Y := X) (Z := U) (by omega)
    obtain ⟨_, yv, xv, g⟩ := gap_dist K (X := Y) (Y := X) (Z := V) (by omega)
    refine B.one _ (gap_nonneg K X U V) ?_
    rw [gap_eq K xu xv]
    exact K.arms10 X.2 Y.2 (distinct yx.symm) (distinct xu.symm) (distinct yu.symm) (distinct xv.symm) (distinct yv.symm)
      (by omega) (by omega)
  cross := by
    intro X Z U V ne h l
    have h := B.two _ (gap_nonneg K X U V) h
    have l := B.four _ (gap_nonneg K Z U V) l
    obtain ⟨xu, xv, _, f⟩ := gap_dist K (X := X) (Y := U) (Z := V) (by omega)
    obtain ⟨zu, zv, _, g⟩ := gap_dist K (X := Z) (Y := U) (Z := V) (by omega)
    have zero {x y z : Observer C} (e : K.lap x.val y.val = K.lap x.val z.val) : (P).D x y z = 0 := by
      show B.f _ = 0
      rw [gap_zero K e, B.zero]
    exact (K.grid_cross10 d X.2 Z.2 U.2 V.2 (distinct ne) (distinct xu.symm) (distinct xv.symm)
      (distinct zu.symm) (distinct zv.symm) (by omega) (by omega)).imp zero zero

theorem trail111 : Ridge.Trail (P) := by
  intro X F Y Z xf xy xz fy yz e b
  have e := B.three _ (gap_nonneg K Y X F) e
  have b := B.three _ (gap_nonneg K Z X Y) b
  rw [gap_eq K xy.symm fy.symm] at e
  rw [gap_eq K xz.symm yz.symm] at b
  have zero {x y z : Observer C} (e : K.lap x.val y.val = K.lap x.val z.val) : (P).D x y z = 0 := by
    show B.f _ = 0
    rw [gap_zero K e, B.zero]
  exact (K.price_trail10 d X.2 Y.2 Z.2 (distinct xy) (distinct xz) (distinct xf.symm)
    (distinct fy) (distinct yz) (by omega) (by omega)).imp zero (Or.imp zero zero)

end Paths.Scene.Measure
