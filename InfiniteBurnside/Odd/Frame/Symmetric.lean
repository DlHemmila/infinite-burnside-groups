import InfiniteBurnside.Odd.Frame.Grid111
import InfiniteBurnside.Odd.Frame.CrossCuts
import InfiniteBurnside.Odd.Frame.LostThree

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Two lines and one target: not `d + 4` laps from both

`lap_symmetric`: for two lines `X ≠ Y` and a target `Z` the prices `P_X(Y), p_X(Z)` and the prices `P_Y(X), p_Y(Z)` are not both `d + 4` or more laps apart. A price
is at most `d + 3` laps above its departure, so nothing smaller can be expected.

Everything comes from two facts.
* `same_exit`: if `n` sees a mark between the end of `l` and a target, then this target leaves `l` where the other end of `n` does.
* `Run.both_marks`: let two targets leave `l` at different places, and let the one which leaves later follow `n` for `2 d + 3` laps. Then the path between the two
  targets contains a mark of `n`, too. This is the clip lemma (`Framed.clip`), from the rules of `d` laps and of three laps.
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}

namespace Line

/-- If `n` sees a mark between the end of `ℓ` and a target, the target leaves `ℓ` where the end of `n` does. -/
theorem same_exit (diff : ℓ.Differ n) (hno : ∀ c q, n.Phase q → ¬ Runs ℓ n c q (O.d * n.p)) {r v q : Int}
    (dr : Dep n.rev ℓ.back r) (dv : Dep n t v) (ph : n.Phase q) (lo : -r ≤ q) (hi : q + O.d * n.p ≤ v) (dt : Dep ℓ t e) :
    Dep ℓ n.rev.back e := by
  obtain ⟨i, hr⟩ := dr
  obtain ⟨j, hv⟩ := dv
  obtain ⟨j', ht⟩ := dt
  obtain ⟨e', _, j₂, _, h2⟩ := diff.rev_right.ray_end
  obtain ⟨_, a⟩ := hv (j + j') (by omega)
  obtain ⟨_, b⟩ := ht (j + j') (by omega)
  have shows : Shows ℓ.back n q O.d (t (j + j')) := ⟨ph, i, fun z hz => by
    obtain ⟨_, c⟩ := hr z hz
    exact (block_iff c a ph).mpr ⟨lo, hi⟩⟩
  have pos := n.pos_le (j₂ + (q + O.d * n.p).toNat)
  have eq := shows.redirect (Nat.le_refl _) (fun c => hno c q ph) b (j := j₂ + (q + O.d * n.p).toNat) (by omega) (h2 _ (by omega))
  exact ⟨j₂, fun i hi => ⟨_, by rw [eq]; exact h2 i hi⟩⟩

/-- **The last mark is on the way between the two targets, too.** -/
theorem Run.both_marks [model121 : Scene.ReadingModel] [Scene.Ungapped O] (ρ : Run ℓ n) (cur : R.Cur n.V) (ds : Dep ℓ s e) (dt : Dep ℓ t k) (lt : k < e)
    (off : e < ρ.at (ρ.q + O.d * n.p)) (ag : Agree ℓ s n.rev.back (ρ.at (ρ.q + (O.d + (O.e + 4)) * n.p))) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → Shows ℓ.back n (ρ.q + (O.e + 4) * n.p) O.d (s j) ∧ Shows t n (ρ.q + (O.e + 4) * n.p) O.d (s j) := by
  let q := ρ.q + ((O.e : Int) + 4) * n.p
  have ph : n.Phase q := ρ.q_phase.add (O.e + 4)
  have nn : (0 : Int) ≤ ((O.e : Int) + 4) * n.p := Int.mul_nonneg (by omega) (by omega)
  have nd : (0 : Int) ≤ (O.d : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have sum : q + O.d * n.p = ρ.q + ((O.e + 4 + O.d : Nat) : Int) * n.p := by
    unfold q; rw [Int.add_assoc, ← Int.add_mul]; congr 2
  have sum' : ρ.q + ((O.d : Int) + (O.e + 4)) * n.p = q + O.d * n.p := by
    unfold q; rw [Int.add_assoc, ← Int.add_mul, Int.add_comm (O.d : Int)]
  rw [sum'] at ag
  have q0 := ρ.q_ge
  have past : ρ.s ≤ q + O.d * n.p := by unfold q; omega
  obtain ⟨j₀, f⟩ := ρ.read past ag (Int.le_refl _)
  obtain ⟨j₁, hs⟩ := ds
  obtain ⟨l₁, ht⟩ := dt
  refine ⟨j₀ + j₁, fun j hj => ?_⟩
  obtain ⟨i₀, F⟩ := f j (by omega)
  constructor
  · refine ⟨ph, i₀ + ρ.i₁, fun l hl => ?_⟩
    obtain ⟨D, hd⟩ := F l (by omega)
    refine ⟨ρ.U l ++ sg n.lab ρ.s q, D, ?_, ?_⟩
    · change ℓ.far l (s j) = _
      rw [hd, sg_split n.lab (by unfold q; omega : ρ.s ≤ q) (by omega : q ≤ q + O.d * n.p), n.sg_phase ph O.d rfl]
      simp only [List.append_assoc]
    · change n.vtx (q + O.d * n.p) * S.ev D = s j
      rw [← ρ.src_at (i := l) (by omega) past, mul_assoc, ← S.ev_append, ← hd]
      unfold Line.far; rw [O.ev_pref, mul_inv_left]
  refine ⟨ph, l₁, fun l hl => ?_⟩
  let b := s j
  let a := t l
  obtain ⟨_, rb⟩ := hs j (by omega)
  obtain ⟨La, ra⟩ := ht l hl
  obtain ⟨i₁, fb⟩ := rb.reads
  obtain ⟨i₂, fa⟩ := ra.reads
  let i := i₀ + i₁ + i₂ + ρ.i₁
  obtain ⟨D, word⟩ := F i (by unfold i; omega)
  obtain ⟨_, wb⟩ := fb i (by unfold i; omega)
  obtain ⟨early, wa⟩ := fa i (by unfold i; omega)
  let P := ρ.U i ++ sg n.lab ρ.s ρ.q
  have psize : (P.length : Int) = ℓ.W.length + (ρ.at ρ.q - ℓ.pos i) := by
    have len := ρ.len i (by unfold i; omega)
    unfold P
    rw [List.length_append, Int.natCast_add, length_sg _ q0]
    unfold Run.at; omega
  have word' := word
  rw [sg_split n.lab q0 (by omega : ρ.q ≤ q + O.d * n.p), n.sg_phase ρ.q_phase (O.e + 4 + O.d) sum, ← List.append_assoc] at word
  change ℓ.far i b = P ++ wpow n.V (O.e + 4 + O.d) ++ D at word
  let N := O.pref (a⁻¹ * b)
  have base : O.Pref (P ++ wpow n.V (O.e + 4 + O.d) ++ D) := word ▸ ℓ.far_pref i b
  have eq : S.ev (P ++ wpow n.V (O.e + 4 + O.d) ++ D) = S.ev (ℓ.far i a) * S.ev N := by
    rw [← word]; unfold far N; rw [O.ev_pref, O.ev_pref, O.ev_pref]; group
  rcases Scene.Measure.clip_rule _ cur P D _ _ base (ℓ.far_pref i a) (O.pref_pref _) eq with ⟨Q, pre⟩ | ⟨Q, post⟩
  · exfalso
    have len : ℓ.W.length + (k - ℓ.pos i) < ((P ++ wpow n.V O.d).length : Int) := by
      rw [List.length_append, length_wpow, n.length_V, Int.natCast_add, Int.natCast_mul]
      unfold Run.at at off psize; omega
    have has : P ++ wpow n.V O.d <+: ℓ.far i b := by
      rw [word, Nat.add_comm (O.e + 4), wpow_add]
      exact ⟨wpow n.V (O.e + 4) ++ D, by simp only [List.append_assoc]⟩
    change ℓ.far i a = _ at wa
    cases La with
    | nil =>
      have g := congrArg List.length (pre.trans wa)
      have := length_sg ℓ.lab early
      simp only [List.length_append, List.length_nil] at g len
      omega
    | cons x La => exact Scene.Measure.missed_start i _ e k lt wb pre.symm wa (ra.stop x La rfl) early len has
  · refine ⟨Q, D, by rw [List.append_assoc]; exact post.symm, ?_⟩
    change n.vtx (q + O.d * n.p) * S.ev D = b
    rw [← ρ.src_at (i := i) (by unfold i; omega) past, mul_assoc, ← S.ev_append, ← word']
    unfold Line.far; rw [O.ev_pref, mul_inv_left]

end Line

namespace Scene
open Clock Tight
open Paths.Scene.Measure (Narrow)
namespace Policy
variable [model121 : Paths.Scene.ReadingModel]
variable (K : Policy C) [Ungapped O] [W : Narrow O]

/-- `gain` with error `d + 3`. -/
theorem gain10 (lx : C.line X) (nz : Z ≠ X) (st : C.At Z s) (ds : Dep (C.ln X) s e) :
    (C.ln X).kap 200 e ≤ K.cash X Z ∧ K.cash X Z < (C.ln X).kap 200 e + (200 * (O.e * (C.ln X).p) + 801 * (C.ln X).p) := by
  refine ⟨(K.gain lx nz st ds).1, ?_⟩
  have c := (K.cost_any lx nz st ds).2
  obtain ⟨i, g⟩ := K.attained lx nz
  have hi := (C.ln X).up_spec i
  have he := (C.ln X).up_spec e
  have p := (C.ln X).p_pos
  have b := K.band lx nz
  have le : (C.ln X).up i ≤ (C.ln X).up e + (O.d + 3) := by
    have f : K.lap X Z = (C.ln X).up i := by
      unfold lap
      rw [g]
      rw [Int.ediv_eq_iff_of_pos (by omega), Int.mul_left_comm ((C.ln X).up i) 200]
      unfold Line.kap; omega
    omega
  have mul := Int.mul_le_mul_of_nonneg_right le (show (0 : Int) ≤ (C.ln X).p by omega)
  rw [Int.add_mul, Int.add_mul, O.d_mul] at mul
  rw [g]
  unfold Line.kap; omega

/-- A price which is the one of the place `i` lies in the lap of `i`. -/
theorem lap_at (lx : C.line X) {i : Int} (e : (C.ln X).kap 200 i = K.cash X Z) : K.lap X Z = (C.ln X).up i := by
  have h := (C.ln X).up_spec i
  have p := (C.ln X).p_pos
  unfold lap
  rw [← e]
  unfold Line.kap
  rw [Int.ediv_eq_iff_of_pos (by omega), Int.mul_left_comm ((C.ln X).up i) 200]
  omega

/-- The same exit, in laps of the seeing line: `d + 4` laps between the two departures are enough. -/
theorem exit_laps (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y) {U : α} (hu : U ≠ Y) (tu : C.At U t)
    {ℓ : Line O} (wX : C.Way X ℓ) {g i : Int} (dg : Dep (C.ln Y) ℓ.back g) (di : Dep (C.ln Y) t i) (de : Dep ℓ t e) :
    ((C.ln Y).up g + 4 + O.d ≤ (C.ln Y).up i → Dep ℓ (C.ln Y).rev.back e) ∧
    ((C.ln Y).up i + 4 + O.d ≤ (C.ln Y).up g → Dep ℓ (C.ln Y).back e) := by
  let L := C.ln Y
  have tx : C.At X ℓ.back := by have := wX.rev.at_end C lX; rwa [Line.rev_rev] at this
  obtain ⟨r, hr⟩ := opposite_dep lY ne tx
  obtain ⟨v, hv⟩ := opposite_dep lY hu tu
  have w := W.three _ _ _ _ dg hr
  have w' := W.three _ _ _ _ di hv
  unfold Line.width at w w'
  have diff : ℓ.Differ L := by
    have h := C.differ X Y lX lY ne
    rcases wX with rfl | rfl
    · exact h
    · exact h.rev_left
  have cur : R.Cur ℓ.V := wX.cur lX
  have avoid : ∀ {u : Line O}, R.Cur u.V → ℓ.Differ u → ∀ c q, u.Phase q → ¬ Line.Runs ℓ u c q (O.d * u.p) :=
    fun cu du c q hq h => R.no_mark_on cu cur du.symm.1 hq h.symm
  have cl := C.cur Y lY
  constructor
  · intro far
    have a1 := L.up_iff (i := -r) (y := L.up g + 3)
    have a2 := L.up_iff (i := i) (y := L.up g + 3 + O.d)
    rw [Int.add_mul (L.up g + 3)] at a2
    exact Line.same_exit diff (avoid cl diff) hr di ⟨_, rfl⟩ (a1.mp (by unfold L at *; omega)) (by unfold L at *; omega) de
  · intro far
    have ph : L.Phase ((L.up i + 3) * L.p) := ⟨_, rfl⟩
    have b1 := L.up_iff (i := -v) (y := L.up i + 3)
    have b2 := L.up_iff (i := g) (y := L.up i + 3 + O.d)
    rw [Int.add_mul (L.up i + 3)] at b2
    have h := Line.same_exit (n := L.rev) diff.rev_right (avoid (by rw [L.rev_V]; exact R.cur_inv _ cl) diff.rev_right)
      (by rw [L.rev_rev]; exact dg) hv (L.rev_phase (ph.add O.d)) (by unfold L at *; omega)
      (by rw [Line.rev_p]; have := b1.mp (by unfold L at *; omega); omega) de
    rwa [L.rev_rev] at h

/-- Two targets which leave a line at the same place, seen from one of its ends, have prices at most `d + 3` laps apart. -/
theorem close_of_exit (lX : C.line X) {U V : α} (ux : U ≠ X) (vx : V ≠ X) (su : C.At U s) (tv : C.At V t) {ℓ : Line O} (w : C.Way X ℓ)
    (a : Dep ℓ s e) (b : Dep ℓ t e) : dst (K.lap X U) (K.lap X V) ≤ O.d + 3 := by
  have range : ∀ {U : α} {s : Nat → G}, U ≠ X → C.At U s → Dep ℓ s e →
      (ℓ = C.ln X → (C.ln X).up e ≤ K.lap X U ∧ K.lap X U ≤ (C.ln X).up e + (O.d + 3)) ∧
      (ℓ = (C.ln X).rev → (C.ln X).up (-e) - 3 ≤ K.lap X U ∧ K.lap X U ≤ (C.ln X).up (-e) + O.d) := by
    intro U s ux su a
    constructor
    · rintro rfl; exact K.cost_any lX ux su a
    · rintro rfl
      obtain ⟨i, hi⟩ := C.dep_exists lX ux su
      have h := K.fullRange lX ux su hi a
      have w := W.three _ _ _ _ hi a
      unfold Line.width at h w
      omega
  have p := range ux su a
  have q := range vx tv b
  unfold dst
  rcases w with w | w
  · have := p.1 w; have := q.1 w; omega
  · have := p.2 w; have := q.2 w; omega

/-- **The line is the upper one.** If `Y` reads `X` at least `d + 4` laps above `Z`, then `X` reads `Y` and `Z` at most `d + 3` laps apart. -/
theorem line_above (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y) (nx : Z ≠ X) (ny : Z ≠ Y)
    (high : K.lap Y Z + (O.d + 4) ≤ K.lap Y X) : dst (K.lap X Y) (K.lap X Z) ≤ O.d + 3 := by
  obtain ⟨s, st⟩ := C.at_exists Z
  obtain ⟨f, df⟩ := C.dep_exists lY ny st
  have cf := K.cost_any lY ny st df
  have tx : C.At X (C.ln X).back := Coord.back_at lX
  obtain ⟨h, dh⟩ := C.dep_exists lY ne tx
  have ch := K.cost_any lY ne tx dh
  -- if the price of `X` is the one of one of its ends
  have ends : ∀ {ℓ : Line O}, C.Way X ℓ → ∀ {g : Int}, Dep (C.ln Y) ℓ.back g → (C.ln Y).up g = K.lap Y X →
      dst (K.lap X Y) (K.lap X Z) ≤ O.d + 3 := by
    intro ℓ w g dg eg
    obtain ⟨e, de⟩ : ∃ e, Dep ℓ s e := by
      rcases w with rfl | rfl
      · exact C.dep_exists lX nx st
      · exact opposite_dep lX nx st
    have q := (exit_laps lX lY ne ny st w dg df de).2 (by omega)
    exact K.close_of_exit lX ne.symm nx (Coord.back_at lY) st w q de
  let z : C.Dest Y := ⟨_, X, ne, tx⟩
  have val : K.cash Y X = K.val lY z := K.eval lY ne tx
  have dz : (tree lY).D z = h := Dep.unique (z.dep lY).choose_spec dh
  by_cases same : (C.ln Y).kap 200 h = K.cash Y X
  · exact ends (.inl rfl) dh (K.lap_at lY same).symm
  have over : (C.ln Y).kap 200 ((tree lY).D z) < K.val lY z := by
    have := (K.gain lY ne tx dh).1
    rw [dz, ← val]; omega
  obtain ⟨m, low, top, ag⟩ := K.donor lY z over
  rw [← val] at top
  obtain ⟨U, lu, uy, way⟩ := m.2
  have dm : Dep (C.ln Y) m.val.back ((tree lY).D m.rev.e) := by
    rw [← m.e_rev]; exact (m.rev.e.dep lY).choose_spec
  by_cases ux : U = X
  · subst ux
    exact ends way dm (K.lap_at lY top).symm
  -- another line `U` raises the price of `X`
  have off := (tree lY).off m
  change (tree lY).D m.e < (m.run lY).at (m.run lY).q + O.d * m.val.p at off
  rw [low, dz] at off
  have lt : f < h := by
    apply Int.lt_of_not_ge
    intro ge
    have a := (C.ln Y).up_iff (i := h) (y := (C.ln Y).up f)
    have b := ((C.ln Y).up_spec f).1
    have := a.mpr (by omega)
    omega
  have uz : U ≠ Z := by
    rintro rfl
    have atM : C.At U m.val.back := by have := way.rev.at_end C lu; rwa [Line.rev_rev] at this
    have := (K.cost_any lY ny atM dm).1
    have := K.lap_at lY top
    omega
  let ρ := m.run lY
  obtain ⟨r, dr⟩ : ∃ r, Dep m.val.rev s r := by
    rcases way with w | w
    · show ∃ r, Dep m.val.rev s r; rw [w]; exact opposite_dep lu (Ne.symm uz) st
    · show ∃ r, Dep m.val.rev s r; rw [w, Line.rev_rev]; exact C.dep_exists lu (Ne.symm uz) st
  obtain ⟨v, dv⟩ : ∃ v, Dep m.val (C.ln X).back v := by
    rcases way with w | w
    · show ∃ r, Dep m.val _ r; rw [w]; exact C.dep_exists lu (Ne.symm ux) tx
    · show ∃ r, Dep m.val _ r; rw [w]; exact opposite_dep lu (Ne.symm ux) tx
  have ph : m.val.Phase (ρ.q + ((O.e : Int) + 4) * m.val.p) := ρ.q_phase.add (O.e + 4)
  obtain ⟨j₀, both⟩ := ρ.both_marks m.cur dh df lt (by unfold Line.Run.at at off ⊢; unfold ρ; omega)
    (by change Line.Agree _ _ m.val.rev.back ((m.run lY).at (m.run lY).q + (O.d + (O.e + 4)) * m.val.p) at ag
        apply ag.mono; unfold Line.Run.at ρ; omega)
  have rays := dr
  have rays' := dv
  obtain ⟨l₁, hr⟩ := rays
  obtain ⟨l₂, hv⟩ := rays'
  obtain ⟨_, l₀, hb⟩ := (both (j₀ + l₂) (by omega)).2
  obtain ⟨lo, hi⟩ := (Line.block_iff (hr (l₀ + l₁) (by omega)).choose_spec (hv (j₀ + l₂) (by omega)).choose_spec ph).mp (hb (l₀ + l₁) (by omega))
  have q0 := ρ.q_ge
  have nn : (0 : Int) ≤ ((O.e : Int) + 4) * m.val.p := Int.mul_nonneg (by omega) (by omega)
  have diff : (C.ln X).Differ m.val := by
    have h := C.differ X U lX lu (Ne.symm ux)
    rcases way with w | w
    · show (C.ln X).Differ m.val; rw [w]; exact h
    · show (C.ln X).Differ m.val; rw [w]; exact h.rev_right
  have leave : ∀ {u : Nat → G} {x y : Int}, Dep m.val.rev u x → -x ≤ ρ.q + ((O.e : Int) + 4) * m.val.p → Dep (C.ln X) u y → Dep (C.ln X) m.val.rev.rev.back y := by
    intro u x y dx le dy
    refine Line.same_exit (n := m.val.rev) diff.rev_right (fun c q hq h => R.no_mark_on (by rw [Line.rev_V]; exact R.cur_inv _ m.cur) (C.cur X lX)
      diff.rev_right.symm.1 hq h.symm) (by rw [Line.rev_rev]; exact dv) dx (m.val.rev_phase (ph.add O.d)) (by omega) (by rw [Line.rev_p]; omega) dy
  obtain ⟨e, de⟩ := C.dep_exists lX nx st
  obtain ⟨k, dk⟩ := C.dep_exists lX ne.symm (Coord.back_at lY)
  have a := leave dr lo de
  have b := leave ρ.reverse_source (by omega) dk
  rw [Dep.unique a b] at de
  exact K.close_of_exit lX ne.symm nx (Coord.back_at lY) st (.inl rfl) dk de

/-- The raised target gives two sights of the same mark, with an exact difference. -/
theorem force_at_other (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y)
    (nx : Z ≠ X) (ny : Z ≠ Y) (st : C.At Z s)
    (dk : Dep (C.ln X) (C.ln Y).back k) (ds : Dep (C.ln X) s e)
    (dt : Dep (C.ln Y) s f) (dh : Dep (C.ln Y) (C.ln X).rev.back h)
    (nf : f ≠ h) (high : K.lap X Y + (O.d + 4) ≤ K.lap X Z) :
    ∃ (m : C.Dir X) (n : C.Dir Y) (b : Int),
      (C.ln X).kap 200 ((tree lX).D m.rev.e) = K.cash X Z ∧
      Line.Agree (C.ln X) s m.e.val ((tree lX).cut m (O.d + (O.e + 4))) ∧
      (tree lY).D n.e = f ∧ (tree lY).D n.rev.e = h ∧
      Line.Agree (C.ln Y) s n.e.val b ∧
      Line.Offset (C.ln X) (C.ln Y) s ((tree lX).cut m (O.d + (O.e + 4)) - b) := by
  let z : C.Dest X := ⟨s, Z, nx, st⟩
  let φ := (C.ln X).kap 200
  have val : K.cash X Z = K.val lX z := K.eval lX nx st
  have dep : (tree lX).D z = e := Dep.unique (z.dep lX).choose_spec ds
  have cz := K.cost_any lX nx st ds
  have cy := K.cost_any lX ne.symm (Coord.back_at lY) dk
  have lt : k < e := by
    apply Int.lt_of_not_ge
    intro ge
    have a := (C.ln X).up_iff (i := e) (y := (C.ln X).up k)
    have b := ((C.ln X).up_spec k).1
    have := a.mpr (by omega)
    omega
  have over : φ ((tree lX).D z) < K.val lX z := by
    rw [dep, ← val]
    have := (K.gain lX nx st ds).1
    by_cases he : φ e = K.cash X Z
    · have := K.lap_at lX he
      exact absurd (Dep.unique ((exit_laps lY lX ne.symm nx st (.inl rfl) dk ds dt).1 (by omega)) dh) nf
    · unfold φ at *; omega
  obtain ⟨m, a, b, g⟩ := K.donor lX z over
  obtain ⟨U, lu, ux, way⟩ := m.2
  have dm : Dep (C.ln X) m.val.back ((tree lX).D m.rev.e) := by
    rw [← m.e_rev]; exact (m.rev.e.dep lX).choose_spec
  have atM : C.At U m.1.back := by
    have f0 := way.rev.at_end C lu
    rwa [Line.rev_rev] at f0
  change φ ((tree lX).D m.rev.e) = _ at b
  rw [← val] at b
  have lb := K.lap_at lX b
  have uy : U ≠ Y := by rintro rfl; have := (K.cost_any lX ux atM dm).1; omega
  let n : C.Dir Y := ⟨m.val, U, lu, uy, way⟩
  have dm' : Dep (C.ln Y) m.val.back ((tree lY).D n.rev.e) := by
    change Dep _ n.val.back _; rw [← n.e_rev]; exact (n.rev.e.dep lY).choose_spec
  have dj : (tree lY).D n.rev.e = h := Dep.unique ((exit_laps lY lX ne.symm ux atM (.inl rfl) dk dm dm').1 (by omega)) dh
  have off := (tree lX).off m
  change (tree lX).D ((tree lX).e m) = _ at a
  rw [a, dep] at off
  have off' : e < (m.run lX).at ((m.run lX).q + O.d * m.val.p) := by
    change e < (m.run lX).at (m.run lX).q + O.d * m.val.p at off
    unfold Line.Run.at at off ⊢; omega
  obtain ⟨q, eq, vis⟩ : ∃ q, q = (m.run lX).q + ((O.e : Int) + 4) * m.val.p ∧
      ∃ j₀ : Nat, ∀ j, j₀ ≤ j → Line.Shows (C.ln X).back m.val q O.d (s j) ∧ Line.Shows (C.ln Y).back m.val q O.d (s j) :=
    ⟨_, rfl, (m.run lX).both_marks m.cur ds dk lt off' (by
      change Line.Agree _ s m.val.rev.back ((m.run lX).at (m.run lX).q + (O.d + (O.e + 4)) * m.val.p) at g
      apply g.mono; unfold Line.Run.at; omega)⟩
  have os := (m.run lX).offset (n.run lY) vis
  obtain ⟨j,v⟩ := vis
  obtain ⟨lo,seen⟩ := (n.run lY).of_shows (s := s) (Nat.le_refl O.d)
    (q := q) ⟨j, fun i hi => (v i hi).2⟩
  have le := n.val.up_le_phase (v j (Nat.le_refl _)).2.1 lo
  change (n.run lY).q ≤ q at le
  let B := (n.run lY).at (q + O.d * n.val.p)
  have cut : (tree lY).D n.e < B := by
    have h := (tree lY).off n
    change (tree lY).D n.e < (n.run lY).at (n.run lY).q + O.d * n.val.p at h
    unfold B Line.Run.at at *; omega
  let u : C.Dest Y := ⟨s, Z, ny, st⟩
  have t1 : (tree lY).D u = f := Dep.unique (u.dep lY).choose_spec dt
  have path : (tree lY).agree u n.e B := seen
  refine ⟨m, n, B, b, g, ((tree lY).dep _ _ _ ((tree lY).symm _ _ _ path) cut).symm.trans t1, dj,seen, ?_⟩
  have tie : (tree lX).cut m (O.d + (O.e + 4)) - B = (m.run lX).at q - (n.run lY).at q := by
    change (m.run lX).at (m.run lX).q + (O.d + (O.e + 4)) * m.val.p - (n.run lY).at (q + O.d * m.val.p) = _
    rw [Int.add_mul]; unfold Line.Run.at; omega
  rw [tie]; exact os

/-- **The target is not the upper one on both lines**, with `d + 4` laps in between. -/
theorem not_both_above (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y) (nx : Z ≠ X) (ny : Z ≠ Y)
    (high : K.lap X Y + (O.d + 4) ≤ K.lap X Z) (oh : K.lap Y X + (O.d + 4) ≤ K.lap Y Z) : False := by
  obtain ⟨s, st⟩ := C.at_exists Z
  have atY : C.At Y (C.ln Y).back := Coord.back_at lY
  have atY' : C.At Y (C.ln Y).rev.back := .inr ⟨lY, .inr rfl⟩
  have atX : C.At X (C.ln X).back := Coord.back_at lX
  have atX' : C.At X (C.ln X).rev.back := .inr ⟨lX, .inr rfl⟩
  obtain ⟨k, dk⟩ := C.dep_exists lX ne.symm atY
  obtain ⟨e, ds⟩ := C.dep_exists lX nx st
  obtain ⟨f, dt⟩ := C.dep_exists lY ny st
  obtain ⟨h, dh⟩ := C.dep_exists lY ne atX'
  obtain ⟨k', dk'⟩ := C.dep_exists lY ne atX
  obtain ⟨h', dh'⟩ := C.dep_exists lX ne.symm atY'
  have ce := K.cost_any lX nx st ds
  have cf := K.cost_any lY ny st dt
  have ch := K.cost_any lY ne atX' dh
  have ch' := K.cost_any lX ne.symm atY' dh'
  have nf : f ≠ h := by rintro rfl; omega
  have nf' : e ≠ h' := by rintro rfl; omega
  obtain ⟨m, n, bY, tM, vM, a, b, r, os⟩ := K.force_at_other lX lY ne nx ny st dk ds dt dh nf high
  obtain ⟨m', n', bX, tM', vM', a', b', r', os'⟩ := K.force_at_other lY lX ne.symm ny nx st dk' dt ds dh' nf' oh
  have tie := os.cancel os'
  have mx : m ≠ n' := by
    intro eq; rw [eq, b'] at tM; have := K.lap_at lX tM; omega
  have my : m' ≠ n := by
    intro eq; rw [eq, b] at tM'; have := K.lap_at lY tM'; omega
  have sameX : (tree lX).D m.e = e := by
    let z : C.Dest X := ⟨s, Z, nx, st⟩
    have a0 : (tree lX).agree z m.e ((tree lX).cut m (O.d + (O.e + 4))) := vM
    have off := (tree lX).off m
    exact (((tree lX).dep _ _ _ ((tree lX).symm _ _ _ a0)
      (Int.lt_of_lt_of_le off ((tree lX).cut_mono m (by change (O.d : Int) ≤ _; omega)))).symm.trans
      (Dep.unique (z.dep lX).choose_spec ds))
  have sameY : (tree lY).D m'.e = f := by
    let z : C.Dest Y := ⟨s, Z, ny, st⟩
    have a0 : (tree lY).agree z m'.e ((tree lY).cut m' (O.d + (O.e + 4))) := vM'
    have off := (tree lY).off m'
    exact (((tree lY).dep _ _ _ ((tree lY).symm _ _ _ a0)
      (Int.lt_of_lt_of_le off ((tree lY).cut_mono m' (by change (O.d : Int) ≤ _; omega)))).symm.trans
      (Dep.unique (z.dep lY).choose_spec dt))
  have j := cut_before lX m n' mx (by omega) (sameX.trans a'.symm) vM r'
  have j' := cut_before lY m' n my (by omega) (sameY.trans a.symm) vM' r
  omega

/-- **The symmetric test.** Two lines and one target are not `d + 4` laps apart on both lines. For six laps these are 10 laps. -/
theorem lap_symmetric (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y) (nx : Z ≠ X) (ny : Z ≠ Y)
    (far : O.d + 4 ≤ dst (K.lap X Y) (K.lap X Z)) : dst (K.lap Y X) (K.lap Y Z) ≤ O.d + 3 := by
  apply Int.le_of_not_gt
  intro bad
  by_cases a : K.lap X Z + (O.d + 4) ≤ K.lap X Y
  · have := K.line_above lY lX ne.symm ny nx a; omega
  by_cases b : K.lap Y Z + (O.d + 4) ≤ K.lap Y X
  · have := K.line_above lX lY ne nx ny b; omega
  exact K.not_both_above lX lY ne nx ny (by unfold dst at far; omega) (by unfold dst at bad; omega)

end Policy
end Scene
end Paths
