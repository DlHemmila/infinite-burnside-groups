import InfiniteBurnside.Odd.Frame.Burnside.Triangle.Switch

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Stretches of a line on a path

A path from a point `a` reads `P₀` and then laps of a later circle, as the periodic word `w` with
lap length `v`. `Rch O a P₀ w u y`: the path from `a` to `u` reads `P₀` and the first `y` letters of `w`.
`Str O a u n q k P`: behind `P` this path reads `k` laps of the line `n`, from the phase `q` on.

* `five_of`: if a stretch of a line starts at or before the display, the paths from its incoming
  end read the display.
* `copy_off`: two copies of a mark a number of laps apart are on different lines.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-- The path from `a` to `u` reads `P₀` and the first `y` letters of `w`. -/
def Rch (O : Old S) (a : G) (P₀ : List A) (w : Int → A) (u : G) (y : Nat) : Prop :=
  ∃ T, O.pref (a⁻¹ * u) = P₀ ++ (seg w 0 y ++ T)

variable {a u u' : G} {P₀ : List A} {w : Int → A} {v : Nat}

theorem Rch.mono {y y' : Nat} (h : Rch O a P₀ w u y) (hy : y' ≤ y) : Rch O a P₀ w u y' := by
  obtain ⟨T, h⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r, y = y' + r := ⟨y - y', by omega⟩
  exact ⟨seg w (0 + y') r ++ T, by rw [h, seg_add, List.append_assoc]⟩

/-- The data of a stretch of `k` laps of `n` on the path from `a` to `u`. -/
structure Str (O : Old S) (a u : G) (n : Line O) (q : Int) (k : Nat) (P : List A) : Prop where
  phase : n.Phase q
  word : ∃ T, O.pref (a⁻¹ * u) = P ++ (wpow n.V k ++ T)
  src : n.vtx q = a * S.ev P

theorem Str.of_shows {n : Line O} {q : Int} {k : Nat} (h : Line.Shows (fun _ => a) n q k u) :
    ∃ P, Str O a u n q k P := by
  obtain ⟨hq, i₀, h⟩ := h
  obtain ⟨P, T, f, e⟩ := h i₀ (Nat.le_refl _)
  refine ⟨P, hq, ⟨T, by rw [f, List.append_assoc]⟩, ?_⟩
  have hk : (0 : Int) ≤ (k : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have h1 := n.vtx_sg (by omega : q ≤ q + (k : Int) * n.p)
  rw [n.sg_phase hq k rfl] at h1
  have h2 := O.ev_pref (a⁻¹ * u)
  rw [f, S.ev_append, S.ev_append] at h2
  apply mul_right_cancel (b := S.ev (wpow n.V k) * S.ev T)
  rw [← mul_assoc, ← h1, e, mul_assoc, ← mul_assoc (S.ev P), h2, mul_inv_left]

theorem Str.mono {n : Line O} {q : Int} {k k' : Nat} {P : List A} (h : Str O a u n q k P)
    (hk : k' ≤ k) : Str O a u n q k' P := by
  obtain ⟨T, h1⟩ := h.word
  obtain ⟨r, rfl⟩ : ∃ r, k = k' + r := ⟨k - k', by omega⟩
  exact ⟨h.phase, ⟨wpow n.V r ++ T, by rw [h1, wpow_add, List.append_assoc]⟩, h.src⟩

/-- The letters of the stretch where the display is read. -/
theorem Str.letters {n : Line O} {q : Int} {k y : Nat} {P : List A} (h : Str O a u n q k P)
    (hr : Rch O a P₀ w u y) {x : Int} {l : Nat} (h0 : 0 ≤ x) (h1 : x + l ≤ y)
    (h2 : (P.length : Int) ≤ P₀.length + x)
    (h3 : (P₀.length : Int) + x + l ≤ P.length + ((k * n.p : Nat) : Int)) :
    seg n.lab (q + (P₀.length + x - P.length)) l = seg w x l := by
  obtain ⟨T, f⟩ := h.word
  obtain ⟨T', f'⟩ := hr
  have e1 : wpow n.V k = sg n.lab q (q + (k : Int) * n.p) := (n.sg_phase h.phase k rfl).symm
  have e2 : seg w 0 y = sg w 0 (0 + (y : Int)) := (sg_eq_seg w 0 y).symm
  have ek : ((k * n.p : Nat) : Int) = (k : Int) * n.p := Int.natCast_mul _ _
  rw [e1, ← List.append_assoc] at f
  rw [e2, ← List.append_assoc] at f'
  exact mid (f.symm.trans f') (by omega) (by omega) h0 (by omega) (by omega)

/-- The word of a stretch inside the display. -/
theorem Str.power {n : Line O} {q : Int} {k y : Nat} {P : List A} (h : Str O a u n q k P)
    (hr : Rch O a P₀ w u y) {s₁ : Nat} (hs : P.length = P₀.length + s₁)
    (hy : s₁ + k * n.p ≤ y) : seg n.lab q (k * n.p) = seg w s₁ (k * n.p) := by
  have h1 := h.letters hr (x := s₁) (l := k * n.p) (by omega) (by omega) (by omega) (by omega)
  have e : q + ((P₀.length : Int) + s₁ - P.length) = q := by omega
  rw [e] at h1
  exact h1

theorem Str.prefix_eq {n : Line O} {q : Int} {k y : Nat} {P : List A} (h : Str O a u n q k P)
    (hr : Rch O a P₀ w u y) {s₁ : Nat} (hs : P.length = P₀.length + s₁) (hy : s₁ ≤ y) :
    P = P₀ ++ seg w 0 s₁ := by
  obtain ⟨T, f⟩ := h.word
  obtain ⟨T', f'⟩ := hr.mono hy
  have e : P ++ (wpow n.V k ++ T) = (P₀ ++ seg w 0 s₁) ++ T' := by
    rw [← f, f', List.append_assoc]
  exact (List.append_inj e (by rw [List.length_append, length_seg]; exact hs)).1

namespace Scene

variable {R : Ranks O}

/-- Five laps of the display, as laps. -/
theorem Late.five (L : Late R w v) : seg w 0 (5 * v) = wpow (seg w 0 v) 5 := seg_pow L.per 0 5

/-- If a stretch starts at or before the display, and holds no lap of it, the paths
from its incoming end read the display. -/
theorem five_of {n : Line O} {q : Int} {P : List A} (hq : n.Phase q)
    (hv : n.vtx q = a * S.ev P) (hP : P.length ≤ P₀.length) (L : Late R w v) {M : List A}
    (hM : P ++ (wpow n.V O.d ++ M) = P₀ ++ seg w 0 (5 * v)) (hr : Rch O a P₀ w u (5 * v)) :
    FiveAt n (seg w 0 v) (a * S.ev P₀) u := by
  obtain ⟨T, f⟩ := hr
  have f1 : O.pref (a⁻¹ * u) = P ++ (wpow n.V O.d ++ (M ++ T)) := by
    rw [f, ← List.append_assoc, ← hM]
    simp only [List.append_assoc]
  obtain ⟨M₁, hM₁, hM₂⟩ := prefix_cut hM hP
  obtain ⟨i₁, hi⟩ := Line.far_of_point hq f1 hv
  refine ⟨i₁, fun i hi' => ?_⟩
  obtain ⟨li, fi⟩ := hi i hi'
  refine ⟨(n.W ++ sg n.lab (n.pos i) q) ++ M₁, T, ?_, ?_⟩
  · have e : wpow n.V O.d ++ (M ++ T) = M₁ ++ (wpow (seg w 0 v) 5 ++ T) := by
      rw [← L.five, ← List.append_assoc, hM₂, List.append_assoc]
    rw [fi, e]
    simp only [List.append_assoc]
  · rw [S.ev_append, ← mul_assoc, Line.back_sg i li, hv, hM₁, S.ev_append, mul_assoc]

/-- Two copies of a mark, a word `B` apart that is part of the display and at least a
lap long, are not on one line. -/
theorem copy_off {α : Type} (L : Late R w v) {C : Scene R α} {X : α} {n₁ n₂ : Line O} {q₁ q₂ : Int}
    {P B T₁ T₂ : List A} (hX : C.line X) (h1 : C.Way X n₁) (h2 : C.Way X n₂) (hV : n₂.V = n₁.V)
    (hq₁ : n₁.Phase q₁) (hq₂ : n₂.Phase q₂)
    (f₁ : O.pref (a⁻¹ * u) = P ++ (wpow n₁.V O.d ++ T₁))
    (f₂ : O.pref (a⁻¹ * u) = (P ++ B) ++ (wpow n₁.V O.d ++ T₂))
    (s₁ : n₁.vtx q₁ = a * S.ev P) (s₂ : n₂.vtx q₂ = a * S.ev (P ++ B))
    {x : Int} {l : Nat} (hB : B ++ wpow n₁.V O.d = seg w x l) (hl : v + n₁.p ≤ l) : False := by
  have hp := O.pref_pref (a⁻¹ * u)
  have hp1 := hp
  rw [f₁, ← List.append_assoc] at hp1
  -- the two directions of one line have different laps
  have same : n₂ = n₁ := by
    have hne : S.winv n₁.V ≠ n₁.V := hp1.winv_ne n₁.lapV
    rcases h1 with a1 | a1 <;> rcases h2 with a2 | a2
    · rw [a1, a2]
    · exfalso
      apply hne
      have h := hV
      rw [a1, a2, Line.rev_V] at h
      rw [a1]
      exact h
    · exfalso
      apply hne
      have h := hV
      rw [a1, a2, Line.rev_V] at h
      rw [a1, Line.rev_V, S.winv_winv]
      exact h
    · rw [a1, a2]
  subst same
  have e : P ++ wpow n₂.V O.d ++ T₁ = (P ++ B) ++ wpow n₂.V O.d ++ T₂ := by
    rw [List.append_assoc, List.append_assoc, ← f₁, f₂]
  obtain ⟨hle, hB2⟩ := Line.one_stretch (a := a) hp1 e hq₁ hq₂ (by rw [s₁]; group)
    (by rw [s₂]; group) (by rw [List.length_append]; omega)
  have hB3 := List.append_cancel_left hB2
  have h3 : seg n₂.lab q₁ l = seg w x l := by
    have hd := n₂.dp_ge
    have h4 := sg_split n₂.lab hle (by omega : q₂ ≤ q₂ + O.d * n₂.p)
    rw [n₂.sg_mark hq₂, ← hB3, hB] at h4
    have h5 := congrArg List.length h4
    rw [length_seg] at h5
    have h6 := length_sg n₂.lab (by omega : q₁ ≤ q₂ + O.d * n₂.p)
    have e2 : q₂ + O.d * n₂.p = q₁ + (l : Int) := by omega
    rw [e2, sg_eq_seg] at h4
    exact h4
  exact L.no_long (h1.cur hX) hl h3

/-! ### The coordinates with their numbers -/

variable (r₀ : Raw R) (markSize : 6 ≤ O.d) (n : Int) [Paths.Scene.Ungapped O]

variable {r₀ markSize n hn}

/-! ### Position of a violation -/

variable {nn : Line O} {q : Int} {P : List A} {X : Obj R} {z' : Obj R} {t : Nat → G} {z : G} {m : Nat}

end Scene

end Paths
