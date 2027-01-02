import InfiniteBurnside.Odd.Frame.Error10
import InfiniteBurnside.Odd.Frame.Trim
import InfiniteBurnside.Odd.Frame.BothEnds

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # The projection layer: `λ` is `d + 3` laps, `A` is `top + d + 6` laps, `H` is `n / 2` laps -/

namespace Paths.Scene.Policy
open Tight
open Paths.Scene.Measure (Narrow)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} [Ungapped O] [W : Narrow O] {X Y Z : α} {s : Nat → G} {e f : Int} {k : Nat}

/-- Any target, a point or an end of a line: `4 + k` laps between the departures show `k` laps. -/
theorem display3 (ly : C.line Y) (xy : X ≠ Y) (lx : C.line X) (zy : Z ≠ Y) (tz : C.At Z s)
    (dx : Dep (C.ln Y) (C.ln X).back e) (dz : Dep (C.ln Y) s f) (hk : O.d ≤ k)
    (far : (C.ln Y).up e + 4 + k ≤ (C.ln Y).up f ∨ (C.ln Y).up f + 4 + k ≤ (C.ln Y).up e) :
    C.Displays X Y k s := by
  let L := C.ln Y
  obtain ⟨r, hr⟩ := opposite_dep ly xy (Coord.back_at lx)
  obtain ⟨t, ht⟩ := opposite_dep ly zy tz
  have w := W.three _ _ _ _ dx hr
  have w' := W.three _ _ _ _ dz ht
  unfold Line.width at w w'
  have a1 := L.up_iff (i := -r) (y := L.up e + 3)
  have a2 := L.up_iff (i := f) (y := L.up e + 3 + k)
  have b1 := L.up_iff (i := -t) (y := L.up f + 3)
  have b2 := L.up_iff (i := e) (y := L.up f + 3 + k)
  rw [Int.add_mul (L.up e + 3)] at a2
  rw [Int.add_mul (L.up f + 3)] at b2
  rcases far with h | h
  · obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := dz
    have ph : L.Phase ((L.up e + 3) * L.p) := ⟨_, rfl⟩
    exact ⟨_, _, .inl rfl, j, fun m hm => ⟨ph, i, fun n hn =>
      Line.bridge (hi n hn).choose_spec (hj m hm).choose_spec ph (a1.mp (by unfold L at *; omega)) (by unfold L at *; omega) hk⟩⟩
  · obtain ⟨i, hi⟩ := dx
    obtain ⟨j, hj⟩ := ht
    have ph : L.Phase ((L.up f + 3) * L.p) := ⟨_, rfl⟩
    exact ⟨_, _, .inr rfl, j, fun m hm => ⟨L.rev_phase (ph.add k), i, fun n hn =>
      (Line.bridge (hj m hm).choose_spec (hi n hn).choose_spec ph (b1.mp (by unfold L at *; omega)) (by unfold L at *; omega) hk).flip ph⟩⟩

theorem cost_any (K : Policy C) (lx : C.line X) (zx : Z ≠ X) (st : C.At Z s) (de : Dep (C.ln X) s e) :
    (C.ln X).up e ≤ K.lap X Z ∧ K.lap X Z ≤ (C.ln X).up e + (O.d + 3) := by
  obtain ⟨r, hr⟩ := opposite_dep lx zx st
  have h := K.fullRange lx zx st de hr
  have w := W.three _ _ _ _ de hr
  unfold Line.width at h w
  omega

/-- `2 L + 1` laps apart in price on `Y`, with `L = d + 3`: at most `L` apart on `X`. -/
theorem W21 (K : Policy C) (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) (zx : Z ≠ X) (zy : Z ≠ Y)
    (far : 2 * O.d + 7 ≤ dst (K.lap Y X) (K.lap Y Z)) : dst (K.lap X Y) (K.lap X Z) ≤ O.d + 3 := by
  obtain ⟨s, tz⟩ := C.at_exists Z
  obtain ⟨e, he⟩ := C.dep_exists ly xy (Coord.back_at lx)
  obtain ⟨r, hr⟩ := C.dep_exists ly zy tz
  have a := K.cost_any ly xy (Coord.back_at lx) he
  have b := K.cost_any ly zy tz hr
  have vis := display3 (k := O.d) ly xy lx zy tz he hr (Nat.le_refl _) (by unfold dst at far; omega)
  obtain ⟨i, hi⟩ := C.dep_exists lx zx tz
  obtain ⟨t, ty, ht⟩ := vis.dep C (Nat.le_refl _) lx ly xy hi
  have a := K.cost_any lx zx tz hi
  have b := K.cost_any lx xy.symm ty ht
  unfold dst; omega

/-- `top + d + 7` laps apart in price on `Y`: the same price on `X`. -/
theorem lock45 (K : Policy C) (lx : C.line X) (ly : C.line Y) (xy : X ≠ Y) (zx : Z ≠ X) (zy : Z ≠ Y)
    (far : K.top + O.d + 7 ≤ dst (K.lap Y X) (K.lap Y Z)) : K.lap X Y = K.lap X Z := by
  obtain ⟨s, tz⟩ := C.at_exists Z
  obtain ⟨e, he⟩ := C.dep_exists ly xy (Coord.back_at lx)
  obtain ⟨r, hr⟩ := C.dep_exists ly zy tz
  have a := K.cost_any ly xy (Coord.back_at lx) he
  have b := K.cost_any ly zy tz hr
  have vis := display3 (k := K.top) ly xy lx zy tz he hr (by have := K.low_ge; have := K.top_ge; omega) (by unfold dst at far; omega)
  have h := K.freeze lx ly xy zx tz vis
  unfold lap; rw [h]

omit W in
/-- Only finitely many lines read two targets `6 e + 7` laps apart. -/
theorem support54 (K : Policy C) (u v : α) :
    ∃ xs : List α, ∀ Y, C.line Y → Y ≠ u → Y ≠ v →
      20100 * (6 * (O.e : Int) + 6) < dst (K.grid Y u) (K.grid Y v) → Y ∈ xs := by
  obtain ⟨s, hs, bs⟩ := Coord.std_at C u
  obtain ⟨s', hs', bs'⟩ := Coord.std_at C v
  obtain ⟨xs, hx⟩ := C.finite_displays hs bs 1
  obtain ⟨ys, hy⟩ := C.finite_displays hs' bs' 1
  refine ⟨xs ++ ys, fun Y lY Yu Yv h => ?_⟩
  obtain ⟨eu, hu⟩ := C.dep_exists lY Yu.symm hs
  obtain ⟨ev, hv⟩ := C.dep_exists lY Yv.symm hs'
  obtain ⟨eo, Ro, ho⟩ := (C.ln Y).exists_ray 1
  have g1 := K.gain lY Yu.symm hs hu
  have g2 := K.gain lY Yv.symm hs' hv
  have far := K.spread lY Yu.symm Yv.symm (k:=6*O.e+7) (by omega)
  rw [Int.sub_mul, Int.mul_assoc, Int.add_mul, Int.mul_assoc 6] at far
  have dm := O.d_mul ((C.ln Y).p : Int)
  have em := O.e_two (C.ln Y).p
  let E := 400 * (O.e * ((C.ln Y).p : Int)) + 401 * (C.ln Y).p
  -- `d + 1` laps are shown on the way from an object to the element 1
  have shown : ∀ {t : Nat → G} {w : Int}, Dep (C.ln Y) t w →
      ((C.ln Y).kap 200 w + E ≤ (C.ln Y).kap 200 eo ∨
        (C.ln Y).kap 200 eo + E ≤ (C.ln Y).kap 200 w) →
      ∃ n q, C.Way Y n ∧ Line.Shows t n q (O.d + 1) 1 := by
    intro t w dw c
    have num : ((O.e : Int) + ((O.d + 1 : Nat) : Int)) * (((200 : Nat) : Int) * (C.ln Y).p) +
        (C.ln Y).p = E := by
      rw [Int.add_mul, Int.mul_left_comm, Int.mul_left_comm (((O.d + 1 : Nat) : Int)), Int.natCast_add, Int.add_mul]
      unfold E; omega
    rcases c with c | c
    · obtain ⟨q, hq, h1, h2⟩ := (C.ln Y).laps_of_cost (d := 200)
        (k := (O.e : Int) + ((O.d + 1 : Nat) : Int)) (lo := w) (hi := eo) (by omega) (by omega)
      rw [Int.add_mul] at h2
      exact ⟨_, _, .inl rfl, Line.shows_fwd (C.deep Y lY) dw ho hq h1 (by omega)⟩
    · obtain ⟨q, hq, h1, h2⟩ := (C.ln Y).laps_of_cost (d := 200)
        (k := (O.e : Int) + ((O.d + 1 : Nat) : Int)) (lo := eo) (hi := w) (by omega) (by omega)
      rw [Int.add_mul] at h2
      exact ⟨_, _, .inr rfl, Line.shows_bwd (C.deep Y lY) dw ho hq h1 (by omega)⟩
  by_cases c : (C.ln Y).kap 200 eu + E ≤ (C.ln Y).kap 200 eo ∨
      (C.ln Y).kap 200 eo + E ≤ (C.ln Y).kap 200 eu
  · exact List.mem_append_left _ (hx Y lY Yu (shown hu c))
  · exact List.mem_append_right _ (hy Y lY Yv (shown hv (by unfold E at *; omega)))

/-- **The projection layer accepts every `n ≥ 2 (2 d + 9 + top) + 1`.** -/
noncomputable def sharp109 (K : Policy C) (d : 6 ≤ O.d) (n : Int) (hn : 2 * (2 * O.d + 9 + K.top) + 1 ≤ n) : Sharp.Proj α where
  line := C.line
  p := K.grid
  lam := 20100 * (O.d + 3) + 1
  a := 20100 * (O.d + 6 + K.top)
  H := 10050 * n
  lam_pos := by omega
  wide := by
    have := K.low_ge; have := K.top_ge; have : O.d = O.e+1 := rfl
    omega
  half := by omega
  W := by
    intro X Y Z x y ne nx ny h
    have := K.W21 x y ne nx ny (by unfold grid dst at *; omega)
    unfold grid dst at *; omega
  S := by
    intro X Y Z x y ne nx ny h
    have := K.lock45 x y ne nx ny (by unfold grid dst at *; omega)
    unfold grid; rw [this]
  F := by
    intro u v
    obtain ⟨xs, h⟩ := K.support54 u v
    have := K.low_ge; have := K.top_ge; have : O.d = O.e+1 := rfl
    exact ⟨xs, fun Y l h₁ h₂ h' => h Y l h₁ h₂ (by omega)⟩

end Paths.Scene.Policy
