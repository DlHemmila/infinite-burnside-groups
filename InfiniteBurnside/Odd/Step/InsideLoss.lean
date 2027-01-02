import InfiniteBurnside.Odd.Step.Inside

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# What is left of the rule of three laps for a later lap with a long run

`LongLoss` of `Pieces` follows from `InsideLoss`: there the chain has one to three visible turns, and all of them are about lines from inside (6.7).
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b u z : Point C} {w : Int → A} {v m i j : Nat} {P D : List A}

private theorem take_seg {w : Int → A} {p n : Nat} (h : p ≤ n) : seg w 0 n = seg w 0 p ++ seg w (0 + (p : Int)) (n - p) := by
  conv => lhs; rw [show n = p + (n - p) by omega]
  rw [seg_add]

/-- Rule (3) for a later lap of any kind, **up to a chain with one to three visible turns.** One point, or hidden turns only, cause no failure. -/
theorem loss_cases [Ungapped O] [Narrow O] (K : Policy C) {h : Int} (fr : Framed O) (l3 : Lost3 O)
    (L : Late R w v) (hm : m = i + 3 + j)
    (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D))
    (hu : Rch O (C.pt a.1) P w (C.pt u.1) v) (hz : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) v)
    (chain : u = z ∨ (∃ X, (views111 K).Pinned X a b ∧ (views111 K).Across a b u z X) ∨
      ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ (views111 K).Sequence h a b u z i) :
    Rch O (C.pt a.1) P w (C.pt u.1) (i * v + 1) ∨
      Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j * v + 1) ∨
      ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ (views111 K).Sequence h a b u z i := by
  have vp := L.v_pos
  have per := L.per
  -- a line separates the ends
  have cut : (∃ X, (views111 K).Across a b u z X) → Rch O (C.pt a.1) P w (C.pt u.1) (i * v + 1) ∨
      Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j * v + 1) := by
    rintro ⟨X, ac⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨n, cn, s1, s2⟩ := across_ends K ac
    obtain ⟨l₀, e1⟩ := s1.eventual
    obtain ⟨l₁, e2⟩ := s2.swap.eventual
    refine no_three_missed fr L cn hm base ⟨l₀, fun l hl r => no (.inl ?_)⟩ ⟨l₁, fun l hl r => no (.inr ?_)⟩
    · have s := e1 l hl (P ++ seg w 0 (i * v + 1)) (by
        refine ⟨seg w (0 + ((i * v + 1 : Nat) : Int)) (m * v - (i * v + 1)) ++ D, ?_⟩
        rw [base]
        have : i * v + 1 ≤ m * v := by rw [hm, Nat.add_mul, Nat.add_mul]; omega
        rw [take_seg this]; simp only [List.append_assoc])
      obtain ⟨T, t⟩ := r
      rw [Line.rev_rev] at s
      obtain ⟨T', t'⟩ := s.mpr ⟨T, by rw [t, List.append_assoc]⟩
      exact ⟨T', by rw [← t', List.append_assoc]⟩
    · have baser : O.pref ((C.pt b.1)⁻¹ * C.pt a.1) = S.winv D ++ (seg (rv S.bar w) 0 (m * v) ++ S.winv P) := by
        rw [reflect O, base, S.winv_append, S.winv_append, List.append_assoc]
        congr 2
        rw [← rv_copies (S := S) (m := m) per (m * v)]; congr 2; omega
      have s := e2 l hl (S.winv D ++ seg (rv S.bar w) 0 (j * v + 1)) (by
        refine ⟨seg (rv S.bar w) (0 + ((j * v + 1 : Nat) : Int)) (m * v - (j * v + 1)) ++ S.winv P, ?_⟩
        rw [baser]
        have : j * v + 1 ≤ m * v := by rw [hm, Nat.add_mul, Nat.add_mul]; omega
        rw [take_seg this]; simp only [List.append_assoc])
      obtain ⟨T, t⟩ := r
      obtain ⟨T', t'⟩ := s.mpr ⟨T, by rw [t, List.append_assoc]⟩
      exact ⟨T', by rw [← t', List.append_assoc]⟩
  rcases chain with rfl | ⟨X, _, ac⟩ | ⟨k, k1, k3, sq⟩
  · -- one point: the rule for the group itself
    have g : O.pref (((C.pt a.1)⁻¹ * C.pt u.1) * ((C.pt u.1)⁻¹ * C.pt b.1)) = P ++ wpow (seg w 0 v) m ++ D := by
      rw [show ((C.pt a.1)⁻¹ * C.pt u.1) * ((C.pt u.1)⁻¹ * C.pt b.1) = (C.pt a.1)⁻¹ * C.pt b.1 by group, base, ← seg_pow per,
        List.append_assoc]
    obtain ⟨T, t⟩ := hu
    obtain ⟨T', t'⟩ := hz
    have back : O.pref ((C.pt u.1)⁻¹ * C.pt b.1) = S.winv T' ++ (seg w (((1 * v : Nat) : Int) - (v : Int)) v ++ D) := by
      rw [reflect O, t', S.winv_append, S.winv_append, S.winv_winv, ← rv_copies (S := S) (m := 1) per v, S.winv_winv, List.append_assoc]
    rw [show ((1 * v : Nat) : Int) - (v : Int) = 0 by omega] at back
    rcases l3 _ L.lap L.occurs _ _ _ _ m g ⟨T, by rw [t, List.append_assoc]⟩ ⟨S.winv T', back.symm⟩ i j hm with
      ⟨c, U, T, hU, hit⟩ | ⟨U, c, T, hU, hit⟩
    · left
      have c0 : seg w ((i * v : Nat) : Int) 1 = [c] := by
        have h1 : seg w 0 v = seg w 0 1 ++ seg w (0 + ((1 : Nat) : Int)) (v - 1) := take_seg (by omega)
        rw [h1] at hU
        have h2 : seg w 0 1 = [c] := (List.append_inj (s₂ := [c]) hU (by simp [length_seg])).1
        have := seg_per per 0 i 1
        rw [← h2, ← this]; congr 1; rw [Int.natCast_mul]; omega
      refine ⟨T, ?_⟩
      rw [hit, seg_add, Int.zero_add, c0, seg_pow per]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    · right; left
      have cl : seg w (-1) 1 = [c] := by
        have h1 : seg w 0 v = seg w 0 (v - 1) ++ seg w ((v - 1 : Nat) : Int) 1 := by
          conv => lhs; rw [show v = (v - 1) + 1 by omega]
          rw [seg_add, Int.zero_add]
        rw [h1] at hU
        have h2 := (List.append_inj' hU rfl).2
        rw [← h2]
        have := seg_per per (-1) 1 1
        rw [← this]; congr 1; omega
      have whole : O.pref ((C.pt u.1)⁻¹ * C.pt b.1) = T ++ (seg w (((j * v : Nat) : Int) - ((j * v + 1 : Nat) : Int)) (j * v + 1) ++ D) := by
        rw [hit, show ((j * v : Nat) : Int) - ((j * v + 1 : Nat) : Int) = -1 by omega, Nat.add_comm (j * v) 1, seg_add, cl,
          show (-1 : Int) + ((1 : Nat) : Int) = 0 by omega, seg_pow per]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      refine ⟨S.winv T, ?_⟩
      rw [reflect O, whole, S.winv_append, S.winv_append, rv_copies per, List.append_assoc]
  · exact (cut ⟨X, ac⟩).imp_right .inl
  · exact .inr (.inr ⟨k, k1, k3, sq⟩)

end Paths.Scene.Measure

namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
variable (r₀ : Raw R) [Ungapped O] [Narrow O] (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n) (odd : n % 2 = 1)
local notation "K" => Policy.safePolicy (allScene r₀) d

/-- **The rest of the rule of three laps.** `a → b` shows `m = i + 3 + j` copies of `W`, `a → u` the first one and `b → z` the last one, and the three copies
behind the first `i` ones are touched by neither. `W` has a run of `K.top` laps, and only lines from inside are turned. -/
def InsideLoss : Prop := ∀ {a b u z : Point (allScene r₀)} {w : Int → A} {v m i j : Nat} {P D : List A},
  Late R w v → ¬ Short R w (K).top → m = i + 3 + j →
  O.pref (((allScene r₀).pt a.1)⁻¹ * (allScene r₀).pt b.1) = P ++ (seg w 0 (m * v) ++ D) →
  Rch O ((allScene r₀).pt a.1) P w ((allScene r₀).pt u.1) v →
  Rch O ((allScene r₀).pt b.1) (S.winv D) (rv S.bar w) ((allScene r₀).pt z.1) v →
  ¬ Rch O ((allScene r₀).pt a.1) P w ((allScene r₀).pt u.1) (i * v + 1) →
  ¬ Rch O ((allScene r₀).pt b.1) (S.winv D) (rv S.bar w) ((allScene r₀).pt z.1) (j * v + 1) →
  ∀ k, 1 ≤ k → k ≤ 3 →
    (views111 K).ChainOf (n / 2) (fun X => ¬ LeftLine (K).low a b P X ∧ ¬ RightLine (K).low a b D X) a b u z k → False

/-- `LongLoss` from `InsideLoss`, if the lowest gate is at most `2 d + 4`. For six laps these are the gates 15 and 16. -/
theorem long_loss_of (fr : Framed O) (l3 : Lost3 O) (few : (K).low ≤ 2 * O.d + 4) (s : InsideLoss r₀ d n) : LongLoss r₀ d n hn odd := by
  intro w v L long g h P D m base hu hz i j hm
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
  have low := (K).low_ge
  have de : O.d = O.e + 1 := rfl
  have main : Rch O ((allScene r₀).pt (tipD r₀ 1).1) P w ((allScene r₀).pt (tipD r₀ u).1) (i * v + 1) ∨
      Rch O ((allScene r₀).pt (tipD r₀ b).1) (S.winv D) (rv S.bar w) ((allScene r₀).pt (tipD r₀ z).1) (j * v + 1) := by
    rcases loss_cases (a := tipD r₀ 1) (b := tipD r₀ b) (u := tipD r₀ u) (z := tipD r₀ z) K fr l3 L hm base ku kz chain with q | q | ⟨k, k1, k3, q⟩
    · exact .inl q
    · exact .inr q
    · apply Classical.byContradiction
      intro no
      exact s (a := tipD r₀ 1) (b := tipD r₀ b) (u := tipD r₀ u) (z := tipD r₀ z) L long hm base ku kz (fun x => no (.inl x)) (fun x => no (.inr x)) k k1 k3
        (only_inside K (roomyD r₀ d n hn) (by omega) few L (by omega) base ku kz q)
  rcases main with q | q
  · left; exact reach_first L q
  · right; exact reach_last L q

end Paths.Scene.Measure.RealN

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated Covered)
variable [T₀ : Turns] [model121 : ReadingModel]

/-- The four pieces with the smaller last one, and the rule for covered paths. -/
structure Parts (six : 6 ≤ T₀.d) (n : Nat) (hn : Room T₀.d n) (od : (n : Int) % 2 = 1) : Prop where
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
  inside : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    InsideLoss r (clocked six u) n
  cover : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ∀ s : FrameStep r (clocked six u) n (roomed hn u) od, Covered (advance s)

theorem pieces_of {six : 6 ≤ T₀.d} {n : Nat} {hn : Room T₀.d n} {od : (n : Int) % 2 = 1} (few : ReadingModel.low T₀.d ≤ 2 * T₀.d + 4)
    (p : Parts six n hn od) : Pieces six n hn od where
  short := p.short
  medium := p.medium
  long := p.long
  cover := p.cover
  loss := by
    intro i u fr l3 sep cov r
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    refine long_loss_of r (clocked six u) n (roomed hn u) od fr l3 ?_ (p.inside u fr l3 sep cov r)
    rw [Policy.safe_low, u.clock]; exact few

end Paths.TowerD
