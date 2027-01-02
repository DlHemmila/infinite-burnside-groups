import InfiniteBurnside.Odd.Step.LightLoss
import InfiniteBurnside.Odd.Step.Fork

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# The picture of a failed step, for any number of laps

`a → b` shows `d` copies of a later lap `W` (`Fails.base`), `w` is the periodic word of `W` with the first copy at the places `0 … v - 1`. `u` and `z` are
the short lifts of one target, seen from `a` and from `b`. The rule of `d` laps fails: `a → u` shows at most the first copy and nothing behind it
(`Fails.left`), and `b → z` at most the last one (`Fails.right`).

If `W` has no run of `g` laps, `Fails.picture` gives `Reading.Views.Fork` with the following meaning.
* `LeftLine g X`: `g` laps of `X` lie on `a → b`, and their first one begins with the strip or before. `RightLine g Z`: the mirror image.
* `s = g + 3`: a line with `g` laps or more on `a → b` is a left or a right line. On every other line `a` and `b` are at most `g + 3` departures apart.
* `g` is the lowest gate for the short runs, and the highest gate for the medium ones.

`Rch O x P w y k`: the preferred way from `x` to `y` shows `P` and the first `k` letters of `w`. From the right end the word is `rv S.bar w` and `P` is
`S.winv D`.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {a b u z : Point C} {w : Int → A} {v g : Nat} {P D : List A}

/-- The rule of `d` laps fails for the later lap with the periodic word `w`. -/
structure Fails (R : Ranks O) (C : Scene R α) (a b u z : Point C) (P : List A) (w : Int → A) (v : Nat) (D : List A) : Prop where
  late : Late R w v
  base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (O.d * v) ++ D)
  left : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (v + 1)
  right : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (v + 1)

/-- `g` laps of `X` lie on `a → b`, and they begin with the strip or before. -/
def LeftLine (g : Nat) (a b : Point C) (P : List A) (X : Observer C) : Prop :=
  ∃ n q H, C.Way X.1 n ∧ Str O (C.pt a.1) (C.pt b.1) n q g H ∧ H.length ≤ P.length

/-- `g` laps of `Z` lie on `a → b`, and they end with the strip or behind. Seen from `b`, `Z` is a left line. -/
def RightLine (g : Nat) (a b : Point C) (D : List A) (Z : Observer C) : Prop := LeftLine g b a (S.winv D) Z

private theorem rev_word (L : Late R w v) (e : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (O.d * v) ++ D)) :
    O.pref ((C.pt b.1)⁻¹ * C.pt a.1) = S.winv D ++ (seg (rv S.bar w) 0 (O.d * v) ++ S.winv P) := by
  rw [reflect O, e, S.winv_append, S.winv_append, List.append_assoc]
  congr 2
  rw [← rv_copies (S := S) (m := O.d) L.per (O.d * v)]; congr 2; omega

theorem rv_twice (w : Int → A) : rv S.bar (rv S.bar w) = w := by
  funext i; unfold rv; rw [S.bar_bar, show -(-i - 1) - 1 = i by omega]

/-- The mirror image. -/
theorem Fails.flip (T : Fails R C a b u z P w v D) : Fails R C b a z u (S.winv D) (rv S.bar w) v (S.winv P) := by
  refine ⟨reversed_late T.late, rev_word T.late T.base, T.right, ?_⟩
  rw [S.winv_winv, rv_twice]; exact T.left

/-- A line with `g + 4` departures or more between `a` and `b` is a left or a right line, if `W` has no run of `g` laps. -/
theorem Fails.side [Narrow O] (hg : O.d ≤ g) (T : Fails R C a b u z P w v D) (short : Short R w g) (X : Observer C)
    (far : ((g : Int) + 3) < dst (raw X a) (raw X b)) : LeftLine g a b P X ∨ RightLine g a b D X := by
  obtain ⟨n, q, H, way, st⟩ := wide_laps hg (by omega : (g : Int) + 4 ≤ dst (raw X a) (raw X b))
  obtain ⟨F, word⟩ := st.word
  have base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ sg w 0 (0 + ((O.d * v : Nat) : Int)) ++ D := by
    rw [sg_eq_seg, T.base, List.append_assoc]
  rcases short.outside (way.cur X.2) base (by omega) st word with h | h
  · exact .inl ⟨n, q, H, way, st, h⟩
  · exact .inr ⟨n.rev, _, _, way.rev, flip_run st word, by rwa [S.length_winv, S.length_winv]⟩

/-- No line separates `u` and `z`. Here the copies `2` to `4` are missed by both ways. -/
theorem Fails.not_across [Ungapped O] [Narrow O] (K : Policy C) (five : 5 ≤ O.d) (fr : Framed O) (T : Fails R C a b u z P w v D) {X : Observer C}
    (ac : (views111 K).Across a b u z X) : False := by
  obtain ⟨n, cn, s1, s2⟩ := across_ends K ac
  obtain ⟨l₀, e1⟩ := s1.eventual
  obtain ⟨l₁, e2⟩ := s2.swap.eventual
  have vp := T.late.v_pos
  have big : v + 1 ≤ O.d * v := by
    have := Nat.mul_le_mul_right v five; omega
  have cut : ∀ {w' : Int → A}, seg w' 0 (O.d * v) = seg w' 0 (v + 1) ++ seg w' ((v + 1 : Nat) : Int) (O.d * v - (v + 1)) := by
    intro w'
    conv => lhs; rw [show O.d * v = (v + 1) + (O.d * v - (v + 1)) by omega]
    rw [seg_add, Int.zero_add]
  have one : 1 * v + 1 = v + 1 := by omega
  refine no_three_missed fr T.late cn (i := 1) (j := O.d - 4) (m := O.d) (by omega) T.base ⟨l₀, fun l hl r => T.left ?_⟩
    ⟨l₁, fun l hl r => T.right ?_⟩
  · rw [one] at r
    have s := e1 l hl (P ++ seg w 0 (v + 1)) ⟨seg w ((v + 1 : Nat) : Int) (O.d * v - (v + 1)) ++ D, by
      rw [T.base, cut]; simp only [List.append_assoc]⟩
    obtain ⟨E, t⟩ := r
    rw [Line.rev_rev] at s
    obtain ⟨E', t'⟩ := s.mpr ⟨E, by rw [t, List.append_assoc]⟩
    exact ⟨E', by rw [← t', List.append_assoc]⟩
  · have r := r.mono (show v + 1 ≤ (O.d - 4) * v + 1 by
      have := Nat.le_mul_of_pos_left v (show 0 < O.d - 4 by omega); omega)
    have s := e2 l hl (S.winv D ++ seg (rv S.bar w) 0 (v + 1)) ⟨seg (rv S.bar w) ((v + 1 : Nat) : Int) (O.d * v - (v + 1)) ++ S.winv P, by
      rw [rev_word T.late T.base, cut]; simp only [List.append_assoc]⟩
    obtain ⟨E, t⟩ := r
    obtain ⟨E', t'⟩ := s.mpr ⟨E, by rw [t, List.append_assoc]⟩
    exact ⟨E', by rw [← t', List.append_assoc]⟩

/-- `u` and `z` are different points. -/
theorem Fails.ne (fr : Framed O) (T : Fails R C a b u z P w v D) : u ≠ z := by
  rintro rfl
  have L := T.late
  have vp := L.v_pos
  have d0 := O.d_pos
  have g1 : O.pref (((C.pt a.1)⁻¹ * C.pt u.1) * ((C.pt u.1)⁻¹ * C.pt b.1)) = P ++ wpow (seg w 0 v) O.d ++ D := by
    rw [show ((C.pt a.1)⁻¹ * C.pt u.1) * ((C.pt u.1)⁻¹ * C.pt b.1) = (C.pt a.1)⁻¹ * C.pt b.1 by group, T.base, ← seg_pow L.per,
      List.append_assoc]
  rcases fr _ L.lap _ _ _ _ g1 with ⟨c, W', E, hW, hit⟩ | ⟨W', c, E, hW, hit⟩
  · apply T.left
    have w0 : seg w (v : Int) 1 = [c] := by
      have h1 : seg w 0 v = seg w 0 1 ++ seg w (0 + ((1 : Nat) : Int)) (v - 1) := by
        conv => lhs; rw [show v = 1 + (v - 1) by omega]
        rw [seg_add]
      rw [h1] at hW
      have h2 : seg w 0 1 = [c] := (List.append_inj (s₂ := [c]) hW (by simp [length_seg])).1
      have := seg_per L.per 0 1 1
      rw [← h2, ← this]; congr 1; omega
    refine ⟨E, ?_⟩
    rw [hit, seg_add, Int.zero_add, w0]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  · apply T.right
    have cl : seg w (-1) 1 = [c] := by
      have h1 : seg w 0 v = seg w 0 (v - 1) ++ seg w ((v - 1 : Nat) : Int) 1 := by
        conv => lhs; rw [show v = (v - 1) + 1 by omega]
        rw [seg_add, Int.zero_add]
      rw [h1] at hW
      have h2 := (List.append_inj' hW rfl).2
      rw [← h2]
      have := seg_per L.per (-1) 1 1
      rw [← this]; congr 1; omega
    have whole : O.pref ((C.pt u.1)⁻¹ * C.pt b.1) = E ++ (seg w (((1 * v : Nat) : Int) - ((v + 1 : Nat) : Int)) (v + 1) ++ D) := by
      rw [hit, show ((1 * v : Nat) : Int) - ((v + 1 : Nat) : Int) = -1 by omega, Nat.add_comm v 1, seg_add, cl,
        show (-1 : Int) + ((1 : Nat) : Int) = 0 by omega]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine ⟨S.winv E, ?_⟩
    rw [reflect O, whole, S.winv_append, S.winv_append, rv_copies L.per, List.append_assoc]

/-- **The picture of a failed step**, if `W` has no run of `g` laps. -/
theorem Fails.picture [Ungapped O] [Narrow O] (K : Policy C) {h : Int} (fit : Reading.Fit (O.d + 3) (K.top + 4) h) (five : 5 ≤ O.d) (fr : Framed O)
    (hg : O.d ≤ g) (gt : g ≤ K.top) (short : Short R w g) (T : Fails R C a b u z P w v D)
    (chain : u = z ∨ (∃ X, (views111 K).Pinned X a b ∧ (views111 K).Across a b u z X) ∨
      ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ (views111 K).Sequence h a b u z i) :
    (views111 K).Fork h (g + 3) (LeftLine g a b P) (RightLine g a b D) a b u z := by
  rcases Reading.Views.fork (F := views111 K) fit (by omega : (g : Int) + 3 < K.top + 4) (by omega) (fun X _ far => T.side hg short X far) chain with
    q | ⟨X, _, ac⟩ | e
  · exact q
  · exact (T.not_across K five fr ac).elim
  · exact (T.ne fr e).elim

end Paths.Scene.Measure
