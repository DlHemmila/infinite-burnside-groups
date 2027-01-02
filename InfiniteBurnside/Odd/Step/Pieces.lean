import InfiniteBurnside.Odd.Step.Strip
import InfiniteBurnside.Odd.Frame.TriangleN
import InfiniteBurnside.Odd.Frame.TowerD

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# The step of the induction, cut into independent pieces

`Steps` of `TowerD` follows from four statements about one stage, `K` is the reading of the stage:
* `ShortWork`: no failed step, if `W` has no run of `K.low` laps,
* `MediumWork`: no failed step, if the longest run of `W` has `K.low` to `K.top - 1` laps,
* `LongWork`: no failed step, if `W` has a run of `K.top` laps,
* `LongLoss`: the rule of three laps for such a `W`. Without such a run it is proved here (`three_light`).
The pictures in the first two are those of `Strip`.
-/

namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}

private theorem first_letter {w : Int → A} {v : Nat} (L : Late R w v) (j : Nat) :
    ∃ U, seg w 0 v = w ((j * v : Nat) : Int) :: U := by
  have vp := L.v_pos
  refine ⟨seg w (0 + 1) (v - 1), ?_⟩
  have := L.per.add_mul 0 j
  rw [show ((j * v : Nat) : Int) = 0 + (j : Int) * v by rw [Int.natCast_mul]; omega, this]
  conv => lhs; rw [show v = (v - 1) + 1 by omega]
  exact seg_succ _ _ _

private theorem last_letter {w : Int → A} {v : Nat} (L : Late R w v) : ∃ U, seg w 0 v = U ++ [w (-1)] := by
  have vp := L.v_pos
  refine ⟨seg w 0 (v - 1), ?_⟩
  conv => lhs; rw [show v = (v - 1) + 1 by omega]
  rw [seg_succ', Int.zero_add]
  congr 2
  have := L.per (-1)
  rw [← this]; congr 1; omega

/-- `Rch` from the left: the letter behind `j` copies. -/
theorem reach_first {w : Int → A} {v : Nat} (L : Late R w v) {g y : G} {P : List A} {j : Nat} (r : Rch O g P w y (j * v + 1)) :
    ∃ x U T, seg w 0 v = x :: U ∧ O.pref (g⁻¹ * y) = P ++ wpow (seg w 0 v) j ++ x :: T := by
  obtain ⟨T, e⟩ := r
  obtain ⟨U, hU⟩ := first_letter L j
  refine ⟨_, U, T, hU, ?_⟩
  have one : seg w ((j * v : Nat) : Int) 1 = [w ((j * v : Nat) : Int)] := rfl
  rw [e, seg_add, Int.zero_add, one, seg_pow L.per]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `Rch` from the right: the letter before `j` copies. -/
theorem reach_last {w : Int → A} {v : Nat} (L : Late R w v) {x y : G} {D : List A} {j : Nat}
    (r : Rch O x (S.winv D) (rv S.bar w) y (j * v + 1)) :
    ∃ U c T, seg w 0 v = U ++ [c] ∧ O.pref (y⁻¹ * x) = T ++ c :: (wpow (seg w 0 v) j ++ D) := by
  obtain ⟨T, e⟩ := r
  obtain ⟨U, hU⟩ := last_letter L
  refine ⟨U, _, S.winv T, hU, ?_⟩
  have s : seg w (((j * v : Nat) : Int) - ((j * v + 1 : Nat) : Int)) (j * v + 1) = w (-1) :: seg w 0 (j * v) := by
    rw [show ((j * v : Nat) : Int) - ((j * v + 1 : Nat) : Int) = -1 by omega, Nat.add_comm (j * v) 1, seg_add]
    rfl
  rw [reflect O, e, S.winv_append, S.winv_append, S.winv_winv, ← rv_copies (S := S) (m := j) L.per (j * v + 1), S.winv_winv, s,
    seg_pow L.per]
  simp only [List.append_assoc, List.cons_append]

/-- A group element as a point of the scene. -/
def tipD (r₀ : Raw R) (x : G) : Point (allScene r₀) := ⟨.point x, fun h => h⟩

section
variable (r₀ : Raw R) [Ungapped O] [Narrow O] (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n) (odd : n % 2 = 1)
local notation "K" => Policy.safePolicy (allScene r₀) d

/-- Short runs. `s = K.low + 3`. -/
def ShortWork : Prop := ∀ {a b u z : Point (allScene r₀)} {w : Int → A} {v : Nat} {P D : List A},
  Fails R (allScene r₀) a b u z P w v D → Short R w (K).low →
  (views111 K).Fork (n / 2) ((K).low + 3) (LeftLine (K).low a b P) (RightLine (K).low a b D) a b u z → False

/-- Medium runs. `s = K.top + 3`. -/
def MediumWork : Prop := ∀ {a b u z : Point (allScene r₀)} {w : Int → A} {v : Nat} {P D : List A},
  Fails R (allScene r₀) a b u z P w v D → Short R w (K).top → ¬ Short R w (K).low →
  (views111 K).Fork (n / 2) ((K).top + 3) (LeftLine (K).top a b P) (RightLine (K).top a b D) a b u z → False

/-- Long runs. Here the chain itself is given, with one to three visible turns. -/
def LongWork : Prop := ∀ {a b u z : Point (allScene r₀)} {w : Int → A} {v : Nat} {P D : List A},
  Fails R (allScene r₀) a b u z P w v D → ¬ Short R w (K).top →
  ∀ i, 1 ≤ i → i ≤ 3 → (views111 K).Sequence (n / 2) a b u z i → False

/-- The rule of three laps for a later lap with a long run. -/
def LongLoss : Prop := ∀ (w : Int → A) (v : Nat), Late R w v → ¬ Short R w (K).top → Keep3 (chosenPath r₀ d n hn odd) (seg w 0 v)

include hn in
/-- The numbers of the reading rules fit to `n`. -/
theorem roomyD : Reading.Views.Roomy (O.d + 3) ((K).top + 4) (n / 2) := by
  have l := (K).low_ge
  have t := (K).top_ge
  have de : O.d = O.e+1 := rfl
  have h := hn.size
  have c := hn.cap
  rw [Policy.safe_top] at *
  constructor
  · constructor <;> omega
  all_goals omega

/-- **The rule of `d` laps is handed on**, if the three pieces hold. -/
theorem laps_of (fr : Framed O) (s : ShortWork r₀ d n) (m : MediumWork r₀ d n) (l : LongWork r₀ d n) : FrameStep r₀ d n hn odd := by
  intro V lap later
  by_cases occ : ∃ P T, O.Pref (P ++ wpow V O.d ++ T)
  case neg =>
    intro g h P D e
    exact (occ ⟨P, D, by rw [← e]; exact path_old (r₀ := r₀) (d := d) (hn := hn) (odd := odd) _⟩).elim
  obtain ⟨w, L, word⟩ := late_of lap later occ
  rw [← word]
  intro g h P D base
  obtain ⟨b, u, z, t, tu, tz, orb, p, l', r⟩ := triangle (r₀ := r₀) (d := d) (hn := hn) (odd := odd) g h
  rw [p, ← seg_pow L.per, List.append_assoc] at base
  rw [l', r]
  have chain := chain_cases r₀ d n hn odd (a := tipD r₀ 1) (b := tipD r₀ b) (u := tipD r₀ u) (z := tipD r₀ z) t tu tz orb
  have hh := roomyD r₀ d n hn
  have kl := (K).low_ge
  have kt := (K).top_ge
  have main : Rch O ((allScene r₀).pt (tipD r₀ 1).1) P w ((allScene r₀).pt (tipD r₀ u).1) (V.length + 1) ∨
      Rch O ((allScene r₀).pt (tipD r₀ b).1) (S.winv D) (rv S.bar w) ((allScene r₀).pt (tipD r₀ z).1) (V.length + 1) := by
    apply Classical.byContradiction
    intro no
    have T : Fails R (allScene r₀) (tipD r₀ 1) (tipD r₀ b) (tipD r₀ u) (tipD r₀ z) P w V.length D :=
      ⟨L, base, fun x => no (.inl x), fun x => no (.inr x)⟩
    by_cases long : Short R w (K).top
    · by_cases short : Short R w (K).low
      · exact s T short (T.picture K hh.fit (by omega) fr (by omega) (by omega) short chain)
      · exact m T long short (T.picture K hh.fit (by omega) fr (by omega) (Nat.le_refl _) long chain)
    · rcases chain with e | ⟨X, _, ac⟩ | ⟨i, i1, i3, q⟩
      · exact T.ne fr e
      · exact T.not_across K (by omega) fr ac
      · exact l T long i i1 i3 q
  rcases main with q | q
  · left
    obtain ⟨x, U, T, e, hit⟩ := reach_first L (j := 1) (by rw [Nat.one_mul]; exact q)
    exact ⟨x, U, T, e, by rw [show wpow (seg w 0 V.length) 1 = seg w 0 V.length by simp [wpow]] at hit; exact hit⟩
  · right
    obtain ⟨U, x, T, e, hit⟩ := reach_last L (j := 1) (by rw [Nat.one_mul]; exact q)
    exact ⟨U, x, T, e, by rw [show wpow (seg w 0 V.length) 1 = seg w 0 V.length by simp [wpow]] at hit; exact hit⟩

/-- **The rule of three laps is handed on** for a later lap without a run of `K.top` laps. -/
theorem three_light (fr : Framed O) (l3 : Lost3 O) {w : Int → A} {v : Nat} (L : Late R w v) (cap : Short R w (K).top) :
    Keep3 (chosenPath r₀ d n hn odd) (seg w 0 v) := by
  intro g h P D m base hu hz i j hm
  obtain ⟨b, u, z, t, tu, tz, orb, p, l, r⟩ := triangle (r₀ := r₀) (d := d) (hn := hn) (odd := odd) g h
  rw [p, ← seg_pow L.per, List.append_assoc] at base
  rw [l] at hu ⊢
  rw [r] at hz ⊢
  have ku : Rch O ((allScene r₀).pt (tipD r₀ 1).1) P w ((allScene r₀).pt (tipD r₀ u).1) v := by
    obtain ⟨T, e⟩ := hu
    exact ⟨T, by rw [← List.append_assoc]; exact e.symm⟩
  have kz : Rch O ((allScene r₀).pt (tipD r₀ b).1) (S.winv D) (rv S.bar w) ((allScene r₀).pt (tipD r₀ z).1) v := by
    obtain ⟨T, e⟩ := hz
    refine ⟨S.winv T, ?_⟩
    have e : O.pref (z⁻¹ * b) = T ++ (seg w 0 v ++ D) := e.symm
    show O.pref (b⁻¹ * z) = _
    rw [reflect O, e, S.winv_append, S.winv_append, List.append_assoc]
    congr 2
    rw [← rv_copies (S := S) (m := 1) L.per v]; congr 2; omega
  have chain := chain_cases r₀ d n hn odd (a := tipD r₀ 1) (b := tipD r₀ b) (u := tipD r₀ u) (z := tipD r₀ z) t tu tz orb
  rcases light_loss (a := tipD r₀ 1) (b := tipD r₀ b) (u := tipD r₀ u) (z := tipD r₀ z) K (roomyD r₀ d n hn) fr l3 L cap hm base ku kz chain with q | q
  · left; exact reach_first L q
  · right; exact reach_last L q

theorem three_of (fr : Framed O) (l3 : Lost3 O) (long : LongLoss r₀ d n hn odd) (s : FrameStep r₀ d n hn odd) : Lost3 (advance s) := by
  rintro V ⟨lap, later⟩ ⟨P, T, occ⟩
  have old : O.Pref (P ++ wpow V O.d ++ T) := ((path_iff (r₀ := r₀) (d := d) (hn := hn) (odd := odd) _).mp occ).1
  obtain ⟨w, L, word⟩ := late_of lap later ⟨P, T, old⟩
  rw [← word]
  by_cases cap : Short R w (K).top
  · exact three_light r₀ d n hn odd fr l3 L cap
  · exact long w V.length L cap

end
end Paths.Scene.Measure.RealN

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated Covered)
variable [T₀ : Turns] [model121 : ReadingModel]

/-- **The four pieces**, for every stage whose current laps satisfy both rules and where no whole lap lies in the overlap of two ways. -/
structure Pieces (six : 6 ≤ T₀.d) (n : Nat) (hn : Room T₀.d n) (od : (n : Int) % 2 = 1) : Prop where
  short : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ShortWork r (clocked six u) n
  medium : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    MediumWork r (clocked six u) n
  long : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    LongWork r (clocked six u) n
  loss : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    LongLoss r (clocked six u) n (roomed hn u) od
  cover : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ∀ s : FrameStep r (clocked six u) n (roomed hn u) od, Covered (advance s)

theorem steps_of {six : 6 ≤ T₀.d} {n : Nat} {hn : Room T₀.d n} {od : (n : Int) % 2 = 1} (p : Pieces six n hn od) : Steps six n hn od where
  laps := by
    intro i u fr l3 sep cov r
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    exact laps_of r (clocked six u) n (roomed hn u) od fr (p.short u fr l3 sep cov r) (p.medium u fr l3 sep cov r) (p.long u fr l3 sep cov r)
  three := by
    intro i u fr l3 sep cov r
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    exact fun s => three_of r (clocked six u) n (roomed hn u) od fr l3 (p.loss u fr l3 sep cov r) s
  cover := p.cover

end Paths.TowerD
