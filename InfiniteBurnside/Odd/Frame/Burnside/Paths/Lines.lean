import InfiniteBurnside.Odd.Frame.Burnside.Paths.Preferred

set_option autoImplicit false

/-!
# Lines

A line is a two-sided path in the old group that reads a lap over and over,
together with two collars `W`, `Z` for which `W Vᵈ Z` is preferred.  It is given
by its vertices and its letters: the letter `lab i` leads from the vertex
`vtx i` to the vertex `vtx (i + 1)`, the letters have period `p`, and the lap
`V` is the word between the positions `0` and `p`.

Proved here: `W Vᵏ Z` is preferred for all `k ≥ d`, and the line read backwards
is again a line.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

structure Line (O : Old S) where
  vtx : Int → G
  lab : Int → A
  p : Nat
  p_pos : 0 < p
  step : ∀ i, vtx (i + 1) = vtx i * S.gen (lab i)
  per : Per lab (p : Int)
  lap : O.Lap (seg lab 0 p)
  /-- the collars -/
  W : List A
  Z : List A
  cross : O.Pref (W ++ wpow (seg lab 0 p) O.d ++ Z)

/-- A segment of the reversed sequence is the inverse word of a segment. -/
theorem seg_rv (S : Gens G A) (s : Int → A) (lo : Int) (n : Nat) :
    seg (rv S.bar s) lo n = S.winv (seg s (-lo - n) n) := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    have e1 : -(lo + 1) - (n : Int) = -lo - ((n + 1 : Nat) : Int) := by omega
    have e2 : -lo - ((n + 1 : Nat) : Int) + (n : Int) = -lo - 1 := by omega
    rw [seg_succ, ih, seg_succ', S.winv_append, S.winv_singleton, e1, e2]
    rfl

theorem sg_rv (S : Gens G A) (s : Int → A) (lo hi : Int) :
    sg (rv S.bar s) lo hi = S.winv (sg s (-hi) (-lo)) := by
  unfold sg
  rw [seg_rv]
  have e : (-lo - -hi).toNat = (hi - lo).toNat := by omega
  rw [e]
  by_cases h : lo ≤ hi
  · have e2 : -lo - ((hi - lo).toNat : Int) = -hi := by omega
    rw [e2]
  · have e3 : (hi - lo).toNat = 0 := by omega
    rw [e3]
    rfl

namespace Line

variable {O : Old S} (ℓ : Line O)

/-- The lap of the line. -/
def V : List A := seg ℓ.lab 0 ℓ.p

theorem lapV : O.Lap ℓ.V := ℓ.lap

theorem crossV : O.Pref (ℓ.W ++ wpow ℓ.V O.d ++ ℓ.Z) := ℓ.cross

theorem length_V : ℓ.V.length = ℓ.p := length_seg _ _ _

theorem V_ne : ℓ.V ≠ [] := O.lap_ne _ ℓ.lap

theorem vtx_seg (i : Int) (n : Nat) : ℓ.vtx (i + n) = ℓ.vtx i * S.ev (seg ℓ.lab i n) := by
  induction n generalizing i with
  | zero =>
    have e : i + ((0 : Nat) : Int) = i := by omega
    rw [e, seg_zero, S.ev_nil, mul_one]
  | succ n ih =>
    have e : i + ((n + 1 : Nat) : Int) = (i + 1) + n := by omega
    rw [e, ih, ℓ.step, seg_succ, S.ev_cons, mul_assoc]

/-- Reading the line from `lo` to `hi` leads from the one vertex to the other. -/
theorem vtx_sg {lo hi : Int} (h : lo ≤ hi) : ℓ.vtx hi = ℓ.vtx lo * S.ev (sg ℓ.lab lo hi) := by
  have := ℓ.vtx_seg lo (hi - lo).toNat
  rw [show lo + ((hi - lo).toNat : Int) = hi by omega] at this
  exact this

theorem ev_sg {lo hi : Int} (h : lo ≤ hi) : S.ev (sg ℓ.lab lo hi) = (ℓ.vtx lo)⁻¹ * ℓ.vtx hi :=
  (inv_mul_eq (ℓ.vtx_sg h)).symm

/-- A phase position: a whole number of periods from the position 0. -/
def Phase (q : Int) : Prop := ∃ m : Int, q = m * ℓ.p

theorem phase_zero : ℓ.Phase 0 := ⟨0, by rw [Int.zero_mul]⟩

theorem Phase.add {ℓ : Line O} {q : Int} (hq : ℓ.Phase q) (k : Int) :
    ℓ.Phase (q + k * ℓ.p) := by
  obtain ⟨m, rfl⟩ := hq
  exact ⟨m + k, by rw [Int.add_mul]⟩

/-- The letters repeat from one phase position to another. -/
theorem lab_phase {q : Int} (hq : ℓ.Phase q) (i : Int) : ℓ.lab (q + i) = ℓ.lab i := by
  obtain ⟨m, rfl⟩ := hq
  have := ℓ.per.add_mul i m
  rw [Int.add_comm] at this
  exact this

/-- Between phase positions the line reads a power of its lap. -/
theorem sg_phase {q hi : Int} (hq : ℓ.Phase q) (k : Nat) (h : hi = q + (k : Int) * ℓ.p) :
    sg ℓ.lab q hi = wpow ℓ.V k := by
  subst h
  have e : q + (k : Int) * ℓ.p = q + ((k * ℓ.p : Nat) : Int) := by rw [Int.natCast_mul]
  rw [e, sg_eq_seg, seg_pow ℓ.per]
  obtain ⟨m, rfl⟩ := hq
  have := seg_per ℓ.per 0 m ℓ.p
  rw [Int.zero_add] at this
  unfold V
  rw [this]

/-- A mark is at least as long as two laps. -/
theorem dp_ge : 2 * (ℓ.p : Int) ≤ O.d * ℓ.p ∧ (0 : Int) < ℓ.p ∧ (0 : Int) < O.d := by
  have h1 := O.two_le ℓ.p
  have h2 : ((O.d * ℓ.p : Nat) : Int) = O.d * ℓ.p := Int.natCast_mul _ _
  have h3 := ℓ.p_pos
  have h4 := O.d_pos
  exact ⟨by omega, by omega, by omega⟩

/-- A mark of the line at a phase position. -/
theorem sg_mark {q : Int} (hq : ℓ.Phase q) : sg ℓ.lab q (q + O.d * ℓ.p) = wpow ℓ.V O.d :=
  ℓ.sg_phase hq O.d rfl

/-- The first letter of the lap. -/
theorem V_cons : ℓ.V = ℓ.lab 0 :: seg ℓ.lab 1 (ℓ.p - 1) := by
  unfold V
  have e : ℓ.p = (ℓ.p - 1) + 1 := by have := ℓ.p_pos; omega
  rw [e, seg_succ]
  have e2 : ℓ.p - 1 + 1 - 1 = ℓ.p - 1 := by omega
  rw [e2]
  rfl

/-- The last letter of the lap. -/
theorem V_snoc : ℓ.V = seg ℓ.lab 0 (ℓ.p - 1) ++ [ℓ.lab (-1)] := by
  unfold V
  have e : ℓ.p = (ℓ.p - 1) + 1 := by have := ℓ.p_pos; omega
  have e3 : ℓ.lab ((0 : Int) + ((ℓ.p - 1 : Nat) : Int)) = ℓ.lab (-1) := by
    have := ℓ.per (-1)
    have e4 : (0 : Int) + ((ℓ.p - 1 : Nat) : Int) = -1 + (ℓ.p : Int) := by
      have := ℓ.p_pos
      omega
    rw [e4, this]
  have e5 : seg ℓ.lab 0 (ℓ.p - 1 + 1) = seg ℓ.lab 0 (ℓ.p - 1) ++ [ℓ.lab (-1)] := by
    rw [seg_succ', e3]
  rw [← e5, ← e]

/-- `W Vᵏ Z` is preferred for every `k ≥ d`. -/
theorem cross_pow {k : Nat} (hk : O.d ≤ k) : O.Pref (ℓ.W ++ wpow ℓ.V k ++ ℓ.Z) :=
  Old.Pref.splice ℓ.lapV ℓ.crossV ℓ.crossV hk

theorem seg_rv_lap : seg (rv S.bar ℓ.lab) 0 ℓ.p = S.winv (seg ℓ.lab 0 ℓ.p) := by
  rw [seg_rv]
  have e : -(0 : Int) - (ℓ.p : Int) = 0 + (-1) * ℓ.p := by omega
  rw [e, seg_per ℓ.per]

/-- The line read backwards.  Its position `i` is the position `-i` of `ℓ`. -/
def rev : Line O where
  vtx := fun i => ℓ.vtx (-i)
  lab := rv S.bar ℓ.lab
  p := ℓ.p
  p_pos := ℓ.p_pos
  step := by
    intro i
    have h := ℓ.step (-i - 1)
    have e : -i - 1 + 1 = -i := by omega
    rw [e] at h
    show ℓ.vtx (-(i + 1)) = ℓ.vtx (-i) * S.gen (S.bar (ℓ.lab (-i - 1)))
    have e2 : -(i + 1) = -i - 1 := by omega
    rw [S.gen_bar, h, mul_assoc, mul_inv, mul_one, e2]
  per := by
    intro i
    show S.bar (ℓ.lab (-(i + ℓ.p) - 1)) = S.bar (ℓ.lab (-i - 1))
    have := ℓ.per.sub (-i - 1)
    have e : -(i + (ℓ.p : Int)) - 1 = -i - 1 - ℓ.p := by omega
    rw [e, this]
  lap := by
    rw [ℓ.seg_rv_lap]
    exact O.lap_inv _ ℓ.lap
  W := S.winv ℓ.Z
  Z := S.winv ℓ.W
  cross := by
    have h := ℓ.cross.inv
    rw [S.winv_append, S.winv_append, S.winv_wpow, ← List.append_assoc] at h
    rw [ℓ.seg_rv_lap]
    exact h

theorem rev_vtx (i : Int) : ℓ.rev.vtx i = ℓ.vtx (-i) := rfl
theorem rev_p : ℓ.rev.p = ℓ.p := rfl
theorem rev_W : ℓ.rev.W = S.winv ℓ.Z := rfl
theorem rev_Z : ℓ.rev.Z = S.winv ℓ.W := rfl
theorem rev_lab (i : Int) : ℓ.rev.lab i = S.bar (ℓ.lab (-i - 1)) := rfl

theorem rev_V : ℓ.rev.V = S.winv ℓ.V := ℓ.seg_rv_lap

theorem rev_sg (lo hi : Int) : sg ℓ.rev.lab lo hi = S.winv (sg ℓ.lab (-hi) (-lo)) :=
  sg_rv S ℓ.lab lo hi

theorem rev_phase {q : Int} (hq : ℓ.Phase q) : ℓ.rev.Phase (-q) := by
  obtain ⟨m, rfl⟩ := hq
  exact ⟨-m, by rw [Int.neg_mul]; rfl⟩

end Line

open Lean in
/-- Linear arithmetic that knows `2 p ≤ d p` for the lines named `ℓ`, `m`, `n`. -/
macro "lomega" : tactic => do
  let l := mkIdent `ℓ
  let m := mkIdent `m
  let n := mkIdent `n
  `(tactic| first
    | omega
    | (have := Line.dp_ge $l; omega)
    | (have := Line.dp_ge $m; omega)
    | (have := Line.dp_ge $n; omega)
    | (have := Line.dp_ge $l; have := Line.dp_ge $m; omega)
    | (have := Line.dp_ge $l; have := Line.dp_ge $n; omega))

end Paths

/-!
# Paths from an end of a line

The backward end of a line is approached by the points `y_i`, which lie `i`
periods back and behind the collar.  The preferred path from `y_i` to a point
`a` is `far i a`.

* `exists_tail`: stabilization.  From some index on, increasing `i` only adds
  laps at the start of the path.  The proof is a triangle argument. In the triangle
  `y_i`, `a`, forward collar point, the side to `a` covers the marks of the
  crossing that the fixed connector cannot reach; one such mark is enough to
  splice.
* `IsRay a e R`: the path from the end to `a` follows the line up to the
  position `e` and then reads `R`, and `R` does not continue along the line.
  `exists_ray` and `IsRay.unique` say that `e` and `R` exist and are determined
  by `a`.  The position `e` is the departure, the departure before
  costs.

Nothing infinite is used: a statement about the path from an end is a
statement about `far i a` for all large `i`.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

namespace Line

variable {O : Old S} (ℓ : Line O)

/-- The position `i` periods back from 0. -/
def pos (i : Nat) : Int := -((i : Int) * (ℓ.p : Int))

theorem phase_pos (i : Nat) : ℓ.Phase (ℓ.pos i) :=
  ⟨-(i : Int), by unfold pos; rw [Int.neg_mul]⟩

theorem pos_le (i : Nat) : ℓ.pos i ≤ -(i : Int) := by
  unfold pos
  have h1 : i ≤ i * ℓ.p := Nat.le_mul_of_pos_right i ℓ.p_pos
  have h2 : ((i * ℓ.p : Nat) : Int) = (i : Int) * ℓ.p := Int.natCast_mul i ℓ.p
  lomega

theorem pos_sub {k i : Nat} (h : k ≤ i) :
    ℓ.pos k = ℓ.pos i + ((i - k : Nat) : Int) * ℓ.p := by
  unfold pos
  have e : ((i - k : Nat) : Int) = (i : Int) - k := by lomega
  rw [e, Int.sub_mul]
  lomega

theorem pos_mono {k i : Nat} (h : k ≤ i) : ℓ.pos i ≤ ℓ.pos k := by
  have := ℓ.pos_sub h
  have h2 : 0 ≤ ((i - k : Nat) : Int) * (ℓ.p : Int) := Int.mul_nonneg (by lomega) (by lomega)
  lomega

theorem pos_zero : ℓ.pos 0 = 0 := by
  unfold pos
  simp

/-- Between two of these positions the line reads a power of its lap. -/
theorem sg_pos {k i : Nat} (h : k ≤ i) : sg ℓ.lab (ℓ.pos i) (ℓ.pos k) = wpow ℓ.V (i - k) :=
  ℓ.sg_phase (ℓ.phase_pos i) (i - k) (ℓ.pos_sub h)

theorem sg_pos_zero (i : Nat) : sg ℓ.lab (ℓ.pos i) 0 = wpow ℓ.V i := by
  have := ℓ.sg_pos (Nat.zero_le i)
  rw [ℓ.pos_zero, Nat.sub_zero] at this
  exact this

/-- The point `y_i`, far back on the line and behind the collar. -/
def back (i : Nat) : G := ℓ.vtx (ℓ.pos i) * (S.ev ℓ.W)⁻¹

/-- The preferred path from `y_i` to `a`. -/
def far (i : Nat) (a : G) : List A := O.pref ((ℓ.back i)⁻¹ * a)

theorem far_pref (i : Nat) (a : G) : O.Pref (ℓ.far i a) := O.pref_pref _

theorem ev_far (i : Nat) (a : G) :
    S.ev (ℓ.far i a) = S.ev ℓ.W * ((ℓ.vtx (ℓ.pos i))⁻¹ * a) := by
  unfold far back
  rw [O.ev_pref]
  group

/-- A preferred word with the value of `far i a` is `far i a`. -/
theorem far_eq {i : Nat} {a : G} {u : List A} (hu : O.Pref u)
    (h : S.ev u = S.ev ℓ.W * ((ℓ.vtx (ℓ.pos i))⁻¹ * a)) : ℓ.far i a = u := by
  apply (ℓ.far_pref i a).unique hu
  rw [ℓ.ev_far, h]

/-- Stabilization.  From some index on, the path from `y_i` to `a`
only gains laps at its start. -/
theorem exists_tail (a : G) : ∃ (k : Nat) (T : List A),
    ∀ i, k ≤ i → ℓ.far i a = ℓ.W ++ wpow ℓ.V (i - k) ++ T := by
  -- the fixed connector from `a` to the point behind the forward collar
  obtain ⟨K, hK⟩ : ∃ K, K = O.pref (a⁻¹ * (ℓ.vtx 0 * S.ev ℓ.Z)) := ⟨_, rfl⟩
  let k := K.length + 2 * O.d
  have hcross := ℓ.cross_pow (k := k) (by lomega)
  have e1 : wpow ℓ.V k = wpow ℓ.V O.d ++ wpow ℓ.V O.d ++ wpow ℓ.V (k - 2 * O.d) := by
    rw [← wpow_add, ← wpow_add]
    congr 1
    lomega
  have hval : S.ev (ℓ.W ++ wpow ℓ.V k ++ ℓ.Z) = S.ev (ℓ.far k a) * S.ev K := by
    rw [ℓ.ev_far, hK, O.ev_pref, S.ev_append, S.ev_append]
    have h0 := ℓ.vtx_sg (lo := ℓ.pos k) (hi := 0) (by have := ℓ.pos_le k; lomega)
    rw [ℓ.sg_pos_zero] at h0
    rw [h0]
    group
  have hd : ℓ.W ++ wpow ℓ.V k ++ ℓ.Z =
      (ℓ.W ++ wpow ℓ.V O.d) ++ wpow ℓ.V O.d ++ (wpow ℓ.V (k - 2 * O.d) ++ ℓ.Z) := by
    rw [e1]
    simp only [List.append_assoc]
  have hKp : O.Pref K := by
    rw [hK]
    exact O.pref_pref _
  rcases Old.Pref.cover hcross (ℓ.far_pref k a) hKp hval ℓ.lapV hd with
    ⟨x, U', R, _, hR⟩ | ⟨U', y, L, _, hL⟩
  · -- a mark of the crossing lies on the path to `a`; splice there
    refine ⟨k, wpow ℓ.V O.d ++ x :: R, ?_⟩
    intro i hi
    have hPk : O.Pref (ℓ.W ++ wpow ℓ.V O.d ++ x :: R) := by
      rw [← hR]
      exact ℓ.far_pref k a
    have hsp : O.Pref (ℓ.W ++ wpow ℓ.V (i - k + O.d) ++ x :: R) :=
      Old.Pref.splice ℓ.lapV hPk hPk (by lomega)
    have e3 : ℓ.W ++ wpow ℓ.V (i - k) ++ (wpow ℓ.V O.d ++ x :: R) =
        ℓ.W ++ wpow ℓ.V (i - k + O.d) ++ x :: R := by
      rw [wpow_add]
      simp only [List.append_assoc]
    rw [e3]
    apply ℓ.far_eq hsp
    have hv := ℓ.ev_far k a
    rw [hR] at hv
    have hv2 : S.ev (wpow ℓ.V O.d) * S.ev (x :: R) = (ℓ.vtx (ℓ.pos k))⁻¹ * a := by
      apply mul_left_cancel (a := S.ev ℓ.W)
      rw [← hv, S.ev_append, S.ev_append, mul_assoc]
    have hpos := ℓ.vtx_sg (ℓ.pos_mono hi)
    rw [ℓ.sg_pos hi] at hpos
    rw [wpow_add, S.ev_append, S.ev_append, S.ev_append]
    simp only [mul_assoc]
    rw [hv2, hpos]
    group
  · -- the connector is too short to reach the mark
    exfalso
    have hlen := congrArg List.length hL
    simp only [List.length_append, List.length_cons, length_wpow] at hlen
    have h3 : k - 2 * O.d ≤ (k - 2 * O.d) * ℓ.V.length :=
      Nat.le_mul_of_pos_right _ (by rw [ℓ.length_V]; exact ℓ.p_pos)
    lomega

/-- The path from the backward end of the line to `a`: it follows the line up
to the position `e` and then reads `R`, which does not continue along the
line. -/
structure IsRay (a : G) (e : Int) (R : List A) : Prop where
  stop : ∀ x R', R = x :: R' → x ≠ ℓ.lab e
  reads : ∃ i₀ : Nat, ∀ i, i₀ ≤ i →
    ℓ.pos i ≤ e ∧ ℓ.far i a = ℓ.W ++ sg ℓ.lab (ℓ.pos i) e ++ R

theorem exists_ray (a : G) : ∃ e R, ℓ.IsRay a e R := by
  obtain ⟨k, T, hT⟩ := ℓ.exists_tail a
  obtain ⟨n, R, hTR, hstop⟩ := exists_dep ℓ.lab (ℓ.pos k) T
  refine ⟨ℓ.pos k + n, R, hstop, k, ?_⟩
  intro i hi
  have hm := ℓ.pos_mono hi
  refine ⟨by lomega, ?_⟩
  rw [hT i hi, hTR, sg_split ℓ.lab hm (by lomega : ℓ.pos k ≤ ℓ.pos k + (n : Int)),
    ℓ.sg_pos hi, sg_eq_seg]
  simp only [List.append_assoc]

variable {ℓ}

/-- The path from the end at an index beyond a given one. -/
theorem IsRay.at {a : G} {e : Int} {R : List A} (h : ℓ.IsRay a e R) (n : Nat) :
    ∃ i, n ≤ i ∧ ℓ.pos i ≤ e ∧ ℓ.far i a = ℓ.W ++ sg ℓ.lab (ℓ.pos i) e ++ R := by
  obtain ⟨i₀, hi⟩ := h.reads
  exact ⟨max i₀ n, Nat.le_max_right _ _, hi _ (Nat.le_max_left _ _)⟩

/-- Two rays to the same point, at a common index. -/
theorem IsRay.at₂ {a b : G} {e e' : Int} {R R' : List A} (h : ℓ.IsRay a e R)
    (h' : ℓ.IsRay b e' R') (n : Nat) :
    ∃ i, n ≤ i ∧ (ℓ.pos i ≤ e ∧ ℓ.far i a = ℓ.W ++ sg ℓ.lab (ℓ.pos i) e ++ R) ∧
      (ℓ.pos i ≤ e' ∧ ℓ.far i b = ℓ.W ++ sg ℓ.lab (ℓ.pos i) e' ++ R') := by
  obtain ⟨i₀, hi⟩ := h.reads
  obtain ⟨i₁, hi'⟩ := h'.reads
  refine ⟨max (max i₀ i₁) n, Nat.le_max_right _ _, hi _ ?_, hi' _ ?_⟩
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

/-- The departure and the rest are determined by the point. -/
theorem IsRay.unique {a : G} {e e' : Int} {R R' : List A} (h : ℓ.IsRay a e R)
    (h' : ℓ.IsRay a e' R') : e = e' ∧ R = R' := by
  obtain ⟨i, _, ⟨h1, f1⟩, ⟨h2, f2⟩⟩ := h.at₂ h' 0
  rw [f1, List.append_assoc, List.append_assoc] at f2
  have f3 := List.append_cancel_left f2
  rcases Int.lt_trichotomy e e' with hlt | heq | hgt
  · obtain ⟨R₀, hR₀⟩ := sg_append_eq f3 h1 hlt
    exact absurd rfl (h.stop _ _ hR₀)
  · subst heq
    exact ⟨rfl, List.append_cancel_left f3⟩
  · obtain ⟨R₀, hR₀⟩ := sg_append_eq f3.symm h2 hgt
    exact absurd rfl (h'.stop _ _ hR₀)

/-- The rest of the ray leads from the departure vertex to the point. -/
theorem IsRay.ev {a : G} {e : Int} {R : List A} (h : ℓ.IsRay a e R) :
    ℓ.vtx e * S.ev R = a := by
  obtain ⟨i, _, hle, hf⟩ := h.at 0
  have hv := ℓ.ev_far i a
  rw [hf, S.ev_append, S.ev_append, mul_assoc] at hv
  have hv2 := mul_left_cancel hv
  rw [ℓ.vtx_sg hle, mul_assoc, hv2]
  group

theorem IsRay.ev_rest {a : G} {e : Int} {R : List A} (h : ℓ.IsRay a e R) :
    S.ev R = (ℓ.vtx e)⁻¹ * a :=
  (inv_mul_eq h.ev.symm).symm

end Line

end Paths
