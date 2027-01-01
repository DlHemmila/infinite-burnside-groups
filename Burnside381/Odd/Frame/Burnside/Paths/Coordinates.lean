import Burnside381.Odd.Frame.Burnside.Paths.Ranks
import Burnside381.Odd.Frame.Burnside.Projection.Order

set_option autoImplicit false

/-!
# Laps of one line shown on the paths from an end of another

`Shows s n q k z`: from some index on, the preferred path from `s i` to `z`
reads `k` whole laps of `n`, from the phase position `q` of `n`.  The source `s`
is a point or the far points of an end; the two are treated alike.

* `shows_fwd`, `shows_bwd`: if the departures of `m` toward `s` and
  toward `z` are `d + k` laps apart, `k` laps are shown, on `m` or on
  its reverse.
* `Shows.tail_lt`: a mark shown on the paths from an end of `ℓ` ends after the
  departure of `ℓ`.
* `Shows.redirect`: if a mark of `n` is shown, `ℓ` departs toward `z` where it
  departs toward the forward end of `n`.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

/-- Two readings of a line that stop at different places share no more than the
shorter one. -/
theorem stop_len {W R R' X Y Y' : List A} {s : Int → A} {lo e e' : Int}
    (h : W ++ sg s lo e ++ R = X ++ Y) (h' : W ++ sg s lo e' ++ R' = X ++ Y')
    (stop : ∀ x R₁, R = x :: R₁ → x ≠ s e) (hlo : lo ≤ e) (hlt : e < e') :
    X.length ≤ (W ++ sg s lo e).length := by
  apply Nat.le_of_not_lt
  intro hl
  obtain ⟨M, hM, hR⟩ := prefix_cut h (Nat.le_of_lt hl)
  cases M with
  | nil =>
    rw [List.append_nil] at hM
    rw [hM] at hl
    lomega
  | cons x M' =>
    rw [sg_split s hlo (Int.le_of_lt hlt), sg_cons s hlt, hM] at h'
    simp only [List.append_assoc, List.cons_append] at h'
    have h1 := List.append_cancel_left (List.append_cancel_left h')
    injection h1 with h2 _
    exact stop x _ hR h2.symm

namespace Line

variable {O : Old S} {ℓ m n : Line O}

def Shows (s : Nat → G) (n : Line O) (q : Int) (k : Nat) (z : G) : Prop :=
  n.Phase q ∧ ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P T,
    O.pref ((s i)⁻¹ * z) = P ++ wpow n.V k ++ T ∧ n.vtx (q + (k : Int) * n.p) * S.ev T = z

theorem Shows.mono {s : Nat → G} {q : Int} {k k' : Nat} {z : G} (h : Shows s n q k z) (hk : k' ≤ k) :
    Shows s n q k' z := by
  obtain ⟨hq, i₀, hi⟩ := h
  refine ⟨hq, i₀, fun i hi' => ?_⟩
  obtain ⟨P, T, f, v⟩ := hi i hi'
  obtain ⟨r, rfl⟩ : ∃ r, k = k' + r := ⟨k - k', by lomega⟩
  refine ⟨P, wpow n.V r ++ T, by rw [f, wpow_add]; simp only [List.append_assoc], ?_⟩
  have hr : (0 : Int) ≤ (r : Int) * n.p := Int.mul_nonneg (by lomega) (by lomega)
  have e : q + ((k' + r : Nat) : Int) * n.p = q + (k' : Int) * n.p + (r : Int) * n.p := by
    rw [Int.natCast_add, Int.add_mul]
    lomega
  have h1 := n.vtx_sg (by lomega : q + (k' : Int) * n.p ≤ q + (k' : Int) * n.p + (r : Int) * n.p)
  rw [n.sg_phase (hq.add k') r rfl] at h1
  rw [e, h1] at v
  rw [S.ev_append, ← mul_assoc]
  exact v

/-- `d + k` laps between the departures of `m` toward `s`
and toward `z`: the last `k` are shown. -/
theorem shows_fwd (deep : Deep O.pref O.d m.V) {s : Nat → G} {z : G} {ea eb q : Int} {Rb : List A} {k : Nat}
    (hX : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Ra, m.IsRay (s i) ea Ra)
    (hz : m.IsRay z eb Rb) (hq : m.Phase q) (h1 : ea ≤ q)
    (h2 : q + O.e * m.p + (k : Int) * m.p ≤ eb) : Shows s m (q + O.e * m.p) k z := by
  obtain ⟨i₀, hi₀⟩ := hX
  refine ⟨hq.add O.e, i₀, fun i hi => ?_⟩
  obtain ⟨Ra, ha⟩ := hi₀ i hi
  have hk : (0 : Int) ≤ (k : Int) * m.p := Int.mul_nonneg (by lomega) (by lomega)
  obtain ⟨L, hL⟩ := ha.ahead hz deep hq h1 (by lomega)
  refine ⟨L ++ [m.lab (-1)], sg m.lab (q + O.e * m.p + (k : Int) * m.p) eb ++ Rb, ?_, ?_⟩
  · show O.pref ((s i)⁻¹ * z) = _
    rw [hL, sg_split m.lab (by lomega : q + O.e * (m.p : Int) ≤ q + O.e * m.p + (k : Int) * m.p) h2,
      m.sg_phase (hq.add O.e) k rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · rw [S.ev_append, ← mul_assoc, ← m.vtx_sg h2]
    exact hz.ev

/-- The same when `z` comes first: the laps are shown on the reverse. -/
theorem shows_bwd (deep : Deep O.pref O.d m.V) {s : Nat → G} {z : G} {ea eb q : Int} {Rb : List A} {k : Nat}
    (hX : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Ra, m.IsRay (s i) ea Ra)
    (hz : m.IsRay z eb Rb) (hq : m.Phase q) (h1 : eb ≤ q)
    (h2 : q + O.e * m.p + (k : Int) * m.p ≤ ea) :
    Shows s m.rev (-(q + O.e * m.p + (k : Int) * m.p)) k z := by
  obtain ⟨i₀, hi₀⟩ := hX
  refine ⟨m.rev_phase ((hq.add O.e).add k), i₀, fun i hi => ?_⟩
  obtain ⟨Ra, ha⟩ := hi₀ i hi
  have hk : (0 : Int) ≤ (k : Int) * m.p := Int.mul_nonneg (by lomega) (by lomega)
  obtain ⟨L, hL⟩ := hz.ahead ha deep hq h1 (by lomega)
  have hL2 : O.pref (z⁻¹ * s i) = (L ++ [m.lab (-1)]) ++ (wpow m.V k ++
      (sg m.lab (q + O.e * m.p + (k : Int) * m.p) ea ++ Ra)) := by
    rw [hL, sg_split m.lab (by lomega : q + O.e * (m.p : Int) ≤ q + O.e * m.p + (k : Int) * m.p) h2,
      m.sg_phase (hq.add O.e) k rfl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨S.winv (sg m.lab (q + O.e * m.p + (k : Int) * m.p) ea ++ Ra),
    S.winv (L ++ [m.lab (-1)]), ?_, ?_⟩
  · have e : (s i)⁻¹ * z = (z⁻¹ * s i)⁻¹ := by rw [mul_inv_rev, inv_inv]
    show O.pref ((s i)⁻¹ * z) = _
    rw [e, O.pref_inv, hL2, S.winv_append, S.winv_append (wpow m.V k), S.winv_wpow, m.rev_V]
  · have hv := O.ev_pref (z⁻¹ * s i)
    have e1 : wpow m.V k ++ (sg m.lab (q + O.e * m.p + (k : Int) * m.p) ea ++ Ra) =
        sg m.lab (q + O.e * m.p) ea ++ Ra := by
      rw [sg_split m.lab
        (by lomega : q + O.e * (m.p : Int) ≤ q + O.e * m.p + (k : Int) * m.p) h2,
        m.sg_phase (hq.add O.e) k rfl, List.append_assoc]
    have hr := ha.ev
    rw [m.vtx_sg (by lomega : q + O.e * (m.p : Int) ≤ ea), mul_assoc, ← S.ev_append] at hr
    rw [hL2, e1, S.ev_append, ← hr, ← mul_assoc] at hv
    have hv2 := mul_right_cancel hv
    have e2 : -(-(q + O.e * (m.p : Int) + (k : Int) * m.p) + (k : Int) * m.rev.p) =
        q + O.e * m.p := by
      rw [m.rev_p]
      lomega
    rw [m.rev_vtx, e2, S.ev_winv, hv2]
    group

/-- The vertex where a mark on a preferred path starts. -/
theorem mark_source {g z : G} {q : Int} {P T : List A} (hq : n.Phase q)
    (f : O.pref (g⁻¹ * z) = P ++ wpow n.V O.d ++ T) (v : n.vtx (q + O.d * n.p) * S.ev T = z) :
    g * S.ev P = n.vtx q := by
  have h1 := O.ev_pref (g⁻¹ * z)
  have h3 := n.vtx_sg (by lomega : q ≤ q + O.d * (n.p : Int))
  rw [n.sg_mark hq] at h3
  rw [f, ← v, h3, S.ev_append, S.ev_append, ← mul_assoc, ← mul_assoc] at h1
  have h4 := mul_right_cancel (mul_right_cancel h1)
  rw [h4, mul_inv_left]

/-- What follows a shown mark does not depend on the index. -/
theorem Shows.tail {s : Nat → G} {q : Int} {z : G} (h : Shows s n q O.d z) :
    ∃ T, n.vtx (q + O.d * n.p) * S.ev T = z ∧ ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P,
      O.pref ((s i)⁻¹ * z) = P ++ wpow n.V O.d ++ T := by
  obtain ⟨hq, i₀, hi₀⟩ := h
  obtain ⟨en, Rn, hn⟩ := n.exists_ray z
  have key : ∀ i, i₀ ≤ i → ∃ P, O.pref ((s i)⁻¹ * z) =
      P ++ wpow n.V O.d ++ (sg n.lab (q + O.d * n.p) en ++ Rn) ∧
      n.vtx (q + O.d * n.p) * S.ev (sg n.lab (q + O.d * n.p) en ++ Rn) = z := by
    intro i hi
    obtain ⟨P, T, f, v⟩ := hi₀ i hi
    have hp := O.pref_pref ((s i)⁻¹ * z)
    rw [f] at hp
    have hT := (hn.of_mark hp hq v).2
    rw [← hT]
    exact ⟨P, f, v⟩
  obtain ⟨_, _, v⟩ := key i₀ (Nat.le_refl _)
  refine ⟨_, v, i₀, fun i hi => ?_⟩
  obtain ⟨P, f, _⟩ := key i hi
  exact ⟨P, f⟩

/-- A mark inside the part of a path from the end of `ℓ` that is on `ℓ` is a
common stretch. -/
theorem mark_on {i : Nat} {q c : Int} {P R₀ Y : List A} (hq : n.Phase q)
    (hP : ℓ.back i * S.ev P = n.vtx q) (hWP : ℓ.W.length ≤ P.length) (hc : ℓ.pos i ≤ c)
    (hw0 : ℓ.W ++ sg ℓ.lab (ℓ.pos i) c ++ R₀ = P ++ wpow n.V O.d ++ Y)
    (hl : (P ++ wpow n.V O.d).length ≤ (ℓ.W ++ sg ℓ.lab (ℓ.pos i) c).length) :
    ∃ c', Runs ℓ n c' q (O.d * n.p) := by
  obtain ⟨M, hM, _⟩ := prefix_cut hw0.symm hl
  rw [List.append_assoc] at hM
  obtain ⟨M₁, hM₁, hM₂⟩ := prefix_cut hM hWP
  obtain ⟨x, hx⟩ : ∃ x : Nat, c = ℓ.pos i + x := ⟨(c - ℓ.pos i).toNat, by lomega⟩
  have hlen := congrArg List.length hM₂
  rw [hx, sg_eq_seg, length_seg] at hlen
  simp only [List.length_append, length_wpow, n.length_V] at hlen
  rw [hx, sg_eq_seg, hlen, seg_add, seg_add] at hM₂
  obtain ⟨a1, a2⟩ := List.append_inj hM₂ (length_seg _ _ _)
  obtain ⟨a3, _⟩ := List.append_inj a2 (by rw [length_seg, length_wpow, n.length_V])
  refine ⟨ℓ.pos i + M₁.length, ?_, ?_⟩
  · rw [ℓ.vtx_seg, a1, ← hP, hM₁, S.ev_append]
    unfold back
    group
  · rw [a3, n.seg_mark hq]

/-- A mark shown on the paths from the end of `ℓ` to `z`, and not on `ℓ`, ends
after the departure: less than the rest of the path follows it. -/
theorem Shows.tail_lt {q e : Int} {z : G} {T R : List A} (hq : n.Phase q)
    (hno : ∀ c, ¬ Runs ℓ n c q (O.d * n.p)) (hz : ℓ.IsRay z e R)
    (v : n.vtx (q + O.d * n.p) * S.ev T = z)
    (h : ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P,
      O.pref ((ℓ.back i)⁻¹ * z) = P ++ wpow n.V O.d ++ T) : T.length < R.length := by
  apply Nat.lt_of_not_le
  intro hle
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨i₁, hi₁⟩ := hz.reads
  let i := i₀ + i₁ + (O.d * n.p + T.length + (-e).toNat)
  obtain ⟨P, f⟩ := hi₀ i (by lomega)
  obtain ⟨l1, f1⟩ := hi₁ i (by lomega)
  have w1 := f1.symm.trans f
  have hpi := ℓ.pos_le i
  have h1 := congrArg List.length w1
  have h2 := length_sg ℓ.lab l1
  simp only [List.length_append, length_wpow, n.length_V] at h1
  obtain ⟨c', hr⟩ := mark_on hq (mark_source hq f v) (by lomega) l1 w1
    (by simp only [List.length_append, length_wpow, n.length_V]; lomega)
  exact hno c' hr

/-- A mark of `n` shown on the paths to `z` identifies the departure toward `z`
with the departure toward the forward end of `n`, provided the mark is not on
`ℓ` itself. -/
theorem Shows.redirect {q : Int} {k : Nat} {z : G} (h : Shows ℓ.back n q k z) (hk : O.d ≤ k)
    (hno : ∀ c, ¬ Runs ℓ n c q (O.d * n.p)) {e e' : Int} {R R' : List A} {j : Nat}
    (hz : ℓ.IsRay z e R) (hj : q + O.d * n.p ≤ -(n.pos j))
    (hw : ℓ.IsRay (n.rev.back j) e' R') : e = e' := by
  obtain ⟨hq, i₀, hi₀⟩ := h.mono hk
  obtain ⟨en, Rn, hn⟩ := n.exists_ray z
  obtain ⟨u, hu⟩ := id hq
  have hp := n.p_pos
  -- the number of laps from `q` to the far point
  obtain ⟨r, hr⟩ : ∃ r : Nat, (r : Int) = j - u := by
    refine ⟨((j : Int) - u).toNat, ?_⟩
    have h1 : (u + O.d) * (n.p : Int) < ((j : Int) + 1) * n.p := by
      rw [Int.add_mul, Int.add_mul]
      unfold pos at hj
      lomega
    have := Int.lt_of_mul_lt_mul_right h1 (by lomega)
    lomega
  have hr6 : O.d ≤ r := by
    have h1 : (u + O.d) * (n.p : Int) < ((j : Int) + 1) * n.p := by
      rw [Int.add_mul, Int.add_mul]
      unfold pos at hj
      lomega
    have := Int.lt_of_mul_lt_mul_right h1 (by lomega)
    lomega
  have hqr : -(n.pos j) = q + (r : Int) * n.p := by
    rw [hr, hu, Int.sub_mul]
    unfold pos
    lomega
  let N : Nat := O.d * n.p + (en - q).toNat + Rn.length + (-e).toNat
  obtain ⟨i₁, hi₁⟩ := hz.reads
  obtain ⟨i₂, hi₂⟩ := hw.reads
  let i := i₀ + i₁ + i₂ + N
  obtain ⟨P, T, f, v⟩ := hi₀ i (by lomega)
  obtain ⟨l1, f1⟩ := hi₁ i (by lomega)
  obtain ⟨l2, f2⟩ := hi₂ i (by lomega)
  have hpref := O.pref_pref ((ℓ.back i)⁻¹ * z)
  rw [f] at hpref
  obtain ⟨len, hT⟩ := hn.of_mark hpref hq v
  have hTl : (T.length : Int) = en - (q + O.d * n.p) + Rn.length := by
    rw [hT, List.length_append]
    have := length_sg n.lab len
    lomega
  have hP : ℓ.back i * S.ev P = n.vtx q := mark_source hq f v
  -- the path to the far point of the forward end
  have g : ℓ.far i (n.rev.back j) = P ++ wpow n.V O.d ++ (wpow n.V (r - O.d) ++ n.Z) := by
    have p1 := Old.Pref.splice n.lapV hpref n.crossV (k := r) hr6
    have h3 := n.vtx_sg (by
      have : (0 : Int) ≤ (r : Int) * n.p := Int.mul_nonneg (by lomega) (by lomega)
      lomega : q ≤ q + (r : Int) * n.p)
    rw [n.sg_phase hq r rfl] at h3
    have e1 : ℓ.far i (n.rev.back j) = P ++ wpow n.V r ++ n.Z := by
      apply p1.eq_pref
      rw [n.rev_back, hqr, h3, ← hP, S.ev_append, S.ev_append]
      group
    have e2 : r = O.d + (r - O.d) := by lomega
    rw [e1]
    conv => lhs; rw [e2, wpow_add]
    simp only [List.append_assoc]
  have w1 := f1.symm.trans f
  have w2 := f2.symm.trans g
  have hpi := ℓ.pos_le i
  have hWP : ℓ.W.length ≤ P.length := by
    have h1 := congrArg List.length w1
    simp only [List.length_append, length_wpow, n.length_V] at h1
    have h2 := length_sg ℓ.lab l1
    lomega
  -- a shared part that stays on `ℓ` puts the mark on `ℓ`
  have key : ∀ (c : Int) (R₀ Y : List A), ℓ.pos i ≤ c →
      ℓ.W ++ sg ℓ.lab (ℓ.pos i) c ++ R₀ = P ++ wpow n.V O.d ++ Y →
      (P ++ wpow n.V O.d).length ≤ (ℓ.W ++ sg ℓ.lab (ℓ.pos i) c).length → False := by
    intro c R₀ Y hc hw0 hl
    obtain ⟨c', hr⟩ := mark_on hq hP hWP hc hw0 hl
    exact hno c' hr
  rcases Int.lt_trichotomy e e' with hlt | heq | hgt
  · exact (key e R T l1 w1 (stop_len w1 w2 hz.stop l1 hlt)).elim
  · exact heq
  · exact (key e' R' _ l2 w2 (stop_len w2 w1 hw.stop l2 hgt)).elim

end Line

end Paths

/-!
# Scenes

A `Scene` is a family of objects, points and pairwise different current lines. A line is read at
either of its ends; `At z s` says that the sequence `s` of group elements reads the object `z`, and
`Dep ℓ s e` that `e` is the departure of `ℓ` toward it.
-/

namespace Paths

open Tight (dst)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-- `e` is the departure of `ℓ` toward the object read by the sequence `s`. -/
def Dep (ℓ : Line O) (s : Nat → G) (e : Int) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ R, ℓ.IsRay (s j) e R

structure Scene (R : Ranks O) (α : Type) where
  line : α → Prop
  ln : α → Line O
  pt : α → G
  cur : ∀ X, line X → R.Cur (ln X).V
  deep : ∀ X, line X → Deep O.pref O.d (ln X).V
  differ : ∀ X Y, line X → line Y → X ≠ Y → Line.Differ (ln X) (ln Y)

namespace Scene

variable {R : Ranks O} {α : Type} (C : Scene R α)

/-- The sequences that read an object: a point, or either end of a line. -/
def At (z : α) (s : Nat → G) : Prop :=
  (¬ C.line z ∧ s = fun _ => C.pt z) ∨
    (C.line z ∧ (s = (C.ln z).back ∨ s = (C.ln z).rev.back))

theorem at_exists (z : α) : ∃ s, C.At z s := by
  by_cases h : C.line z
  · exact ⟨_, Or.inr ⟨h, Or.inl rfl⟩⟩
  · exact ⟨_, Or.inl ⟨h, rfl⟩⟩

theorem dep_exists {X z : α} {s : Nat → G} (hX : C.line X) (hz : z ≠ X) (hs : C.At z s) :
    ∃ e, Dep (C.ln X) s e := by
  rcases hs with ⟨_, rfl⟩ | ⟨hl, rfl | rfl⟩
  · obtain ⟨e, r, h⟩ := (C.ln X).exists_ray (C.pt z)
    exact ⟨e, 0, fun _ _ => ⟨r, h⟩⟩
  · obtain ⟨e, _, j₁, _, h⟩ := (C.differ X z hX hl (Ne.symm hz)).ray_end
    exact ⟨e, j₁, fun j hj => ⟨_, h j hj⟩⟩
  · obtain ⟨e, _, j₁, _, h⟩ := (C.differ X z hX hl (Ne.symm hz)).rev_right.ray_end
    exact ⟨e, j₁, fun j hj => ⟨_, h j hj⟩⟩

/-- A line or its reverse. -/
def Way (Y : α) (n : Line O) : Prop := n = C.ln Y ∨ n = (C.ln Y).rev

theorem Way.at_end {Y : α} {n : Line O} (h : C.Way Y n) (hY : C.line Y) :
    C.At Y n.rev.back := by
  rcases h with rfl | rfl
  · exact Or.inr ⟨hY, Or.inr rfl⟩
  · rw [Line.rev_rev]
    exact Or.inr ⟨hY, Or.inl rfl⟩

/-- A mark of `Y`, in either direction, is not on `X`. -/
theorem Way.not_on {X Y : α} {n : Line O} (h : C.Way Y n) (hX : C.line X) (hY : C.line Y)
    (ne : X ≠ Y) {q : Int} (hq : n.Phase q) (c : Int) :
    ¬ Line.Runs (C.ln X) n c q (O.d * n.p) := by
  have hd := C.differ X Y hX hY ne
  intro hr
  rcases h with rfl | rfl
  · exact R.no_mark_on (C.cur Y hY) (C.cur X hX) hd.symm.1 hq hr.symm
  · have hc : R.Cur (C.ln Y).rev.V := by
      rw [Line.rev_V]
      exact R.cur_inv _ (C.cur Y hY)
    exact R.no_mark_on hc (C.cur X hX) hd.rev_right.symm.1 hq hr.symm

/-- `k` laps of `Y`, in one of the two directions, are shown on the paths from
the backward end of `X` to the object read by `s`. -/
def Displays (X Y : α) (k : Nat) (s : Nat → G) : Prop :=
  ∃ n q, C.Way Y n ∧ ∃ j₀ : Nat, ∀ j, j₀ ≤ j → Line.Shows (C.ln X).back n q k (s j)

/-- Costs `d + k + δ` apart on `Y` display `k` laps of `Y`. -/
theorem displays_of_cost {d : Nat} (hd : 0 < d) {X Y : α} {s : Nat → G}
    {ea eb : Int} (k : Nat) (lY : C.line Y)
    (ha : Dep (C.ln Y) (C.ln X).back ea) (hb : Dep (C.ln Y) s eb)
    (h : (O.e + (k : Int)) * ((d : Int) * (C.ln Y).p) + (C.ln Y).p ≤
          (C.ln Y).kap d eb - (C.ln Y).kap d ea ∨
        (O.e + (k : Int)) * ((d : Int) * (C.ln Y).p) + (C.ln Y).p ≤
          (C.ln Y).kap d ea - (C.ln Y).kap d eb) : C.Displays X Y k s := by
  obtain ⟨j₀, hj⟩ := hb
  rcases h with h | h
  · obtain ⟨q, hq, h1, h2⟩ := (C.ln Y).laps_of_cost hd h
    rw [Int.add_mul] at h2
    refine ⟨C.ln Y, q + O.e * (C.ln Y).p, Or.inl rfl, j₀, fun j hj' => ?_⟩
    obtain ⟨r, hr⟩ := hj j hj'
    exact Line.shows_fwd (C.deep Y lY) ha hr hq h1 (by lomega)
  · obtain ⟨q, hq, h1, h2⟩ := (C.ln Y).laps_of_cost hd h
    rw [Int.add_mul] at h2
    refine ⟨(C.ln Y).rev, -(q + O.e * (C.ln Y).p + (k : Int) * (C.ln Y).p), Or.inr rfl, j₀, fun j hj' => ?_⟩
    obtain ⟨r, hr⟩ := hj j hj'
    exact Line.shows_bwd (C.deep Y lY) ha hr hq h1 (by lomega)

/-- If a mark of `Y` is displayed, `X` departs toward the object where it
departs toward one of the ends of `Y`. -/
theorem Displays.dep {X Y : α} {s : Nat → G} {k : Nat} (h : C.Displays X Y k s) (hk : O.d ≤ k)
    (hX : C.line X) (hY : C.line Y) (ne : X ≠ Y) {e : Int} (he : Dep (C.ln X) s e) :
    ∃ s', C.At Y s' ∧ Dep (C.ln X) s' e := by
  obtain ⟨n, q, hn, j₀, hj⟩ := h
  have hat := hn.at_end C hY
  obtain ⟨e', j₂, he'⟩ := C.dep_exists hX (Ne.symm ne) hat
  obtain ⟨j₁, hj₁⟩ := he
  obtain ⟨r, hr⟩ := hj₁ (j₀ + j₁) (by lomega)
  have hsh := hj (j₀ + j₁) (by lomega)
  let j := j₂ + (q + O.d * n.p).toNat
  obtain ⟨r', hr'⟩ := he' j (by lomega)
  have hp := n.pos_le j
  have e1 := hsh.redirect hk (hn.not_on C hX hY ne hsh.1) hr (by lomega) hr'
  exact ⟨_, hat, j₂, by rw [e1]; exact he'⟩

end Scene

namespace Coord

variable {R : Ranks O} {α : Type} {C : Scene R α}

theorem back_at {X : α} (lX : C.line X) : C.At X (C.ln X).back := Or.inr ⟨lX, Or.inl rfl⟩

end Coord

end Paths
