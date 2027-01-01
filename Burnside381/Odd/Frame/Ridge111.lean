import Burnside381.Odd.Frame.Sym16
import Burnside381.Odd.Frame.PriceSpace

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # The space of prices, with a unit of a quarter of `top + d + 6` laps: five units have to be less than half a turn -/

namespace Paths.Scene.Policy
open Clock NoClock Tight
open Paths.Scene.Measure (Narrow)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} (K : Policy C) [Ungapped O] [W : Narrow O] {X Y Z U V F : α}
    {s t : Nat → G} {e k h f : Int}

/-- The unit of the space of prices: a quarter of `top + d + 6` laps. -/
def unit : Int := 5025 * (O.d + 6 + K.top)

omit [Ungapped O] W in
/-- The sizes of its multiples. They need six laps. -/
theorem unit_spec (d : 6 ≤ O.d) : 20100 * (O.d + 3 : Int) < K.unit ∧ 20100 * (O.d + 6 + O.d : Int) ≤ 2 * K.unit ∧
    20100 * (O.d + 6 + (O.d + 2 * O.e) : Int) ≤ 3 * K.unit ∧ 20100 * (O.d + 6 + K.top : Int) = 4 * K.unit ∧
    20100 * (2 * (2 * O.e + 4) : Int) ≤ 3 * K.unit ∧ 20100 * (2 * O.d + 6 : Int) ≤ 2 * K.unit := by
  have := K.low_ge; have := K.top_ge; have : O.d = O.e+1 := rfl
  unfold unit
  omega

/-- More than `d + 6 + k` laps in price show `k` laps. -/
theorem shows14 (ly : C.line Y) (lx : C.line X) (xy : X ≠ Y) (zy : Z ≠ Y) (tz : C.At Z s) {k : Nat} (hk : O.d ≤ k)
    (far : 20100 * (O.d + 6 + k : Int) < dst (K.grid Y X) (K.grid Y Z)) : C.Displays X Y k s := by
  obtain ⟨e, he⟩ := C.dep_exists ly xy (Coord.back_at lx)
  obtain ⟨r, hr⟩ := C.dep_exists ly zy tz
  have a := K.cost_any ly xy (Coord.back_at lx) he
  have b := K.cost_any ly zy tz hr
  exact display3 ly xy lx zy tz he hr hk (by unfold grid dst at far; omega)

theorem corridor10 (lx : C.line X) (ly : C.line Y)
    (xy : X ≠ Y) (zx : Z ≠ X) (tz : C.At Z s) (vis : C.Displays X Y (O.d + 2 * O.e) s)
    (da : Dep (C.ln X) (C.ln Y).back e) (db : Dep (C.ln X) (C.ln Y).rev.back k) :
    let l := min ((C.ln X).kap 200 e) ((C.ln X).kap 200 k)
    l ≤ K.cash X Z ∧ K.cash X Z < l + (200 * (O.e * (C.ln X).p) + 801 * (C.ln X).p) := by
  have a := K.gain10 lx xy.symm (Coord.back_at ly) da
  have b := K.gain10 lx xy.symm (.inr ⟨ly,.inr rfl⟩) db
  obtain ⟨n,q,w,j,r⟩ := vis
  let m : C.Dir X := ⟨n,Y,ly,xy.symm,w⟩
  have seen := shown_cut (s:=s) lx m (a:=O.d + 2 * O.e) (q:=q) (by omega) ⟨j,r⟩
  let z : C.Dest X := ⟨s,Z,zx,tz⟩
  let u := (tree lx).D m.e
  let v := (tree lx).D m.rev.e
  have de : Dep (C.ln X) m.val.rev.back u := (m.e.dep lx).choose_spec
  have df : Dep (C.ln X) m.val.back v := by
    rw [←m.e_rev];exact (m.rev.e.dep lx).choose_spec
  have dz : (tree lx).D z = u := by
    have off := (tree lx).off m
    have path : (tree lx).agree z m.e ((tree lx).cut m (O.d + 2 * O.e)) := seen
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

theorem arms10 {U V : α} (d : 6 ≤ O.d) (lx : C.line X) (ly : C.line Y)
    (xy : X ≠ Y) (ux : U ≠ X) (uy : U ≠ Y) (vx : V ≠ X) (vy : V ≠ Y)
    (far : 3 * K.unit < dst (K.grid Y X) (K.grid Y U))
    (far' : 3 * K.unit < dst (K.grid Y X) (K.grid Y V)) :
    dst (K.grid X U) (K.grid X V) < K.unit := by
  have us := K.unit_spec d
  obtain ⟨i,da⟩ := C.dep_exists lx xy.symm (Coord.back_at ly)
  obtain ⟨j,db⟩ := C.dep_exists lx xy.symm (.inr ⟨ly,.inr rfl⟩)
  let l := min ((C.ln X).kap 200 i) ((C.ln X).kap 200 j)
  have go {Z} (zx : Z ≠ X) (zy : Z ≠ Y) (h : 3 * K.unit < dst (K.grid Y X) (K.grid Y Z)) :
      l ≤ K.cash X Z ∧ K.cash X Z < l + (200 * (O.e * (C.ln X).p) + 801 * (C.ln X).p) := by
    obtain ⟨s,tz⟩ := C.at_exists Z
    exact K.corridor10 lx ly xy zx tz (K.shows14 ly lx xy zy tz (k := O.d + 2 * O.e) (by omega) (by omega)) da db
  have c := go ux uy far
  have c' := go vx vy far'
  apply Int.lt_of_not_ge
  intro bad
  have := K.spread lx ux vx (k:=O.d+4) (by omega)
  rw [Int.sub_mul, Int.mul_assoc, Int.add_mul, O.d_mul] at this
  omega

theorem full_view10 (d : 6 ≤ O.d) (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) (z : C.Dest X) (tz : C.At Z z.1) (zY : Z ≠ Y)
    (far : 3 * K.unit < dst (K.grid Y X) (K.grid Y Z)) :
    ∃ m : C.Dir X, C.At Y m.e.val ∧ (tree lx).agree z m.e (lo (tree lx) (fun _ => 2 * (O.e : Int)) m) := by
  have us := K.unit_spec d
  obtain ⟨n, q, w, j, h⟩ := K.shows14 ly lx xy zY tz (k := O.d + 2 * O.e) (by omega) (by omega)
  let m : C.Dir X := ⟨n, Y, ly, xy.symm, w⟩
  refine ⟨m, w.at_end C ly, ?_⟩
  exact shown_cut (s := z.1) lx m (a := O.d + 2 * O.e) (q := q) (by omega) ⟨j, h⟩

theorem price_trail10 (d : 6 ≤ O.d) (lx : C.line X) (ly : C.line Y) (lz : C.line Z)
    (xy : X ≠ Y) (xz : X ≠ Z) (fx : F ≠ X) (fy : F ≠ Y) (yz : Y ≠ Z)
    (a : 3 * K.unit < dst (K.grid Y X) (K.grid Y F))
    (b : 3 * K.unit < dst (K.grid Z X) (K.grid Z Y)) :
    K.grid X F = K.grid X Y ∨ K.grid X Y = K.grid X Z ∨ K.grid X F = K.grid X Z := by
  obtain ⟨s,t⟩ := C.at_exists F
  let p : C.Dest X := ⟨s,F,fx,t⟩
  obtain ⟨m,u,l⟩ := K.full_view10 d lx ly xy p t fy a
  let q : C.Dest X := ⟨m.e.1,Y,xy.symm,u⟩
  obtain ⟨n,v,r⟩ := K.full_view10 d lx lz xz q u yz b
  have e : q = m.e := Subtype.ext rfl
  rw [e] at r
  have h : Follows (tree lx) (fun _ => 2 * (O.e : Int)) m.e n.e := .step r (.refl _)
  have j : Follows (tree lx) (fun _ => 2 * (O.e : Int)) p n.e := .step l h
  obtain ⟨i,k⟩ := (K.good lx).two (wait lx) (by intro n; change (O.d : Int) + 2 * O.e ≤ K.low; have := K.low_ge; omega) n.e
  have g : K.val lx p = K.val lx m.e ∨ K.val lx m.e = K.val lx n.e ∨ K.val lx p = K.val lx n.e := by
    have := k _ j
    have := k _ h
    have := k _ (.refl _)
    omega
  have ye : K.cash X Y = K.val lx m.e := (K.eval lx xy.symm u).trans (congrArg _ e)
  have ze : K.cash X Z = K.val lx n.e :=
    (K.eval lx xz.symm v).trans (congrArg _ (show (⟨n.e.1,Z,xz.symm,v⟩ : C.Dest X) = n.e from Subtype.ext rfl))
  have fe : K.cash X F = K.val lx p := K.eval lx fx t
  unfold grid lap
  rw [ye,ze,fe]
  rcases g with eq|eq|eq
  · left;rw [eq]
  · right;left;rw [eq]
  right;right;rw [eq]

theorem grid_cross10 (d : 6 ≤ O.d) (lx : C.line X) (lz : C.line Z) (lu : C.line U) (lv : C.line V)
    (xz : X ≠ Z) (ux : U ≠ X) (vx : V ≠ X) (uz : U ≠ Z) (vz : V ≠ Z)
    (far : 2 * K.unit < dst (K.grid X U) (K.grid X V)) (wide : 4 * K.unit < dst (K.grid Z U) (K.grid Z V)) :
    K.grid U X = K.grid U Z ∨ K.grid V X = K.grid V Z := by
  have us := K.unit_spec d
  have m : C.Displays U X O.d (C.ln V).back := K.shows14 lx lu ux vx (Coord.back_at lv) (Nat.le_refl _) (by omega)
  have q : C.Displays U Z K.top (C.ln V).back := K.shows14 lz lu uz vz (Coord.back_at lv) (by omega) (by omega)
  rcases across_marks lx lz xz m q with ⟨t, h, w⟩ | ⟨t, h, w⟩
  · left; unfold grid lap; rw [K.freeze lu lz uz ux.symm h w]
  right; unfold grid lap; rw [K.freeze lv lz vz vx.symm h w]

end Paths.Scene.Policy

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} (K : Policy C) {X Y Z U V : Observer C}
variable [Ungapped O] [W : Narrow O] (d : 6 ≤ O.d) (n : Int) (hn : 5 * (O.d + 6 + K.top : Int) < 2 * n)

include d hn in
theorem side_fin111 (U V : Observer C) : ∃ xs : List (Observer C), ∀ X, 10050*n < side K X U V → X ∈ xs := by
  classical
  obtain ⟨xs, h⟩ := K.support54 U.val V.val
  let emb (a : α) : Option (Observer C) := if l : C.line a then some ⟨a, l⟩ else none
  refine ⟨xs.filterMap emb, fun X p => ?_⟩
  obtain ⟨xu, xv, _, e⟩ := side_dist K p (by omega)
  exact List.mem_filterMap.mpr ⟨X.val, h _ X.property (distinct xu) (distinct xv) (by have := K.low_ge; have := K.top_ge; have : O.d = O.e+1 := rfl; omega), by simp [emb, X.property]⟩

noncomputable def ridge111 : Ridge.Space (Observer C) where
  D := side K
  u := K.unit
  H := 10050*n
  pos := by have := K.unit_spec d; omega
  room := by unfold Policy.unit; omega
  sym := side_sym K
  diag := fun _ _ => side_zero K rfl
  self := by intro x y; unfold side; simp
  tri := side_tri K
  weak := by
    intro X Y Z e
    obtain ⟨xy, xz, yz, k⟩ := side_dist K e (by have := K.unit_spec d; omega)
    rw [side_eq K xy.symm yz]
    have := K.W21 Y.property X.property (distinct xy.symm) (distinct yz.symm) (distinct xz.symm)
      (by have := K.unit_spec d; unfold Policy.grid dst at *; omega)
    have := K.unit_spec d
    unfold Policy.grid dst at *; omega
  pin := by
    intro X Y Z e
    obtain ⟨xy, xz, yz, k⟩ := side_dist K e (by have := K.unit_spec d; omega)
    refine side_zero K ?_
    have := K.lock45 Y.property X.property (distinct xy.symm) (distinct yz.symm) (distinct xz.symm)
      (by have := K.unit_spec d; unfold Policy.grid dst at *; omega)
    unfold Policy.grid; rw [this]
  finite := side_fin111 K d n hn

local notation "P" => ridge111 K d n hn

theorem extra111 (odd : n%2 = 1) : Ridge.Extra (P) where
  untied := by
    intro X Y Z
    change side K X Y Z ≠ 10050*n
    have := hn
    unfold side Policy.grid dst
    split <;> omega
  symmetric := by
    intro X Y Z h
    change 3*K.unit < 2 * side K X Y Z at h
    change 2 * side K Y X Z ≤ 3*K.unit
    obtain ⟨xy, xz, yz, k⟩ := side_dist K (show 20100 * (2 * O.e + 4 : Int) < side K X Y Z by have := K.unit_spec d; omega) (by omega)
    rw [side_eq K xy.symm yz]
    have us := K.unit_spec d
    have := K.grid_symm16 X.2 Y.2 (distinct xy) (distinct xz.symm) (distinct yz.symm) k
    omega
  arms := by
    intro Y X U V h l
    change 3*K.unit < side K Y X U at h
    change 3*K.unit < side K Y X V at l
    obtain ⟨yx, yu, xu, f⟩ := side_dist K h (by have := K.unit_spec d; omega)
    obtain ⟨_, yv, xv, g⟩ := side_dist K l (by have := K.unit_spec d; omega)
    change side K X U V < K.unit
    rw [side_eq K xu xv]
    exact K.arms10 d X.2 Y.2 (distinct yx.symm) (distinct xu.symm) (distinct yu.symm) (distinct xv.symm) (distinct yv.symm)
      (by omega) (by omega)
  cross := by
    intro X Z U V ne h l
    change 2*K.unit < side K X U V at h
    change 4*K.unit < side K Z U V at l
    obtain ⟨xu, xv, _, f⟩ := side_dist K h (by have := K.unit_spec d; omega)
    obtain ⟨zu, zv, _, g⟩ := side_dist K l (by have := K.unit_spec d; omega)
    exact (K.grid_cross10 d X.2 Z.2 U.2 V.2 (distinct ne) (distinct xu.symm) (distinct xv.symm)
      (distinct zu.symm) (distinct zv.symm) (by omega) (by omega)).imp (side_zero K) (side_zero K)

theorem trail111 : Ridge.Trail (P) := by
  intro X F Y Z xf xy xz fy yz e b
  change 3*K.unit < side K Y X F at e
  change 3*K.unit < side K Z X Y at b
  rw [side_eq K xy.symm fy.symm] at e
  rw [side_eq K xz.symm yz.symm] at b
  exact (K.price_trail10 d X.2 Y.2 Z.2 (distinct xy) (distinct xz) (distinct xf.symm)
    (distinct fy) (distinct yz) (by omega) (by omega)).imp (side_zero K) (Or.imp (side_zero K) (side_zero K))

end Paths.Scene.Measure
