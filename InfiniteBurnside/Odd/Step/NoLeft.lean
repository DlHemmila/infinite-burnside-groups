import InfiniteBurnside.Odd.Step.Fork

set_option autoImplicit false
set_option maxHeartbeats 3000000

/-!
# docs/odd.md, (6.7): only lines from inside are turned

A wide line on which `u` stands next to `b` is not turned. No geometry is used: the order of two wide lines
along the way from `a` to `b` follows from the rules `thin` and `side`.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h g : Int} {I Z : Type} {F : Views L f I Z} {X Y V W T : I} {a b c u v z t w : Z}

/-- The numbers of this section. -/
structure Roomy (L f h : Int) : Prop where
  fit : Fit L f h
  five : 5 * L + 1 ≤ h
  wide : 3 * L + 1 ≤ f
  two : 2 ≤ L

/-- (3.4) A visible turn about a line with departures at most `2 L + 1` apart moves the price of another visible line by at most `2 L`. -/
theorem Turn.drift_of (hh : Roomy L f h) (s : F.Turn h a b X u z) (small : dst (F.r X a) (F.r X b) ≤ 2 * L + 1)
    (ne : X ≠ Y) (act : F.r Y a ≠ F.r Y b) :
    dst (F.P Y X) (F.p Y u) ≤ L ∧ dst (F.P Y X) (F.p Y z) ≤ L ∧ dst (F.p Y u) (F.p Y z) ≤ 2 * L := by
  have bet := between act ne
  have raw := s.raw_far
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩ := hh
  have h1 := (F.thin X Y u ne (by unfold dst at *; omega)).2
  have h2 := (F.thin X Y z ne (by unfold dst at *; omega)).2
  refine ⟨h1, h2, ?_⟩
  unfold dst at *; omega

/-- Two wide lines: `T` stands next to `b` on `V`, or next to `a`. -/
theorem beside (ne : V ≠ T) (wT : 2 * L + 1 ≤ dst (F.r T a) (F.r T b)) :
    dst (F.D V T) (F.r V b) ≤ L ∨ dst (F.D V T) (F.r V a) ≤ L := by
  by_cases h1 : dst (F.D V T) (F.r V b) ≤ L
  · exact .inl h1
  right
  have h2 := (F.thin V T b ne (by omega)).1
  exact (F.thin T V a ne.symm (by unfold dst at *; omega)).1

/-- `c` is the start of a visible turn about `V`, and `x` was the end of an earlier turn about `T`, up to `2 L` in the
price of `V`. Then `T` does not stand next to `b` on `V`. -/
theorem not_behind (hh : Roomy L f h) {x u₁ t₁ : Z} (q : F.Pulse h a b V c t) (wV : 2 * L + 2 ≤ dst (F.r V a) (F.r V b))
    (p : F.Turn h a b T u₁ t₁) (px : F.p T x = F.p T t₁) (near : dst (F.p V x) (F.p V c) ≤ 2 * L) (ne : V ≠ T)
    (at' : dst (F.D V T) (F.r V b) ≤ L) : False := by
  have nums := hh
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩ := nums
  have ord := q.turn.order
  have far := q.turn.longStart
  have ca := F.cost V a
  have cb := F.cost V b
  have cx := F.cost V x
  have e := F.side V T a x ne (by unfold dst at *; omega)
  have l := p.longFinish
  have ta := F.cost T a
  have tx := F.cost T x
  rw [← px] at l
  unfold dst at *; omega

/-- If `T` stands next to `a` on `V` and `u` next to `b`, then `u` leaves `T` like `b`. -/
theorem before_like (wV : 2 * L + 2 ≤ dst (F.r V a) (F.r V b)) (room : 2 * L + 1 + g ≤ dst (F.r V a) (F.r V b))
    (gu : dst (F.r V u) (F.r V b) ≤ g) (g0 : 0 ≤ g) (ne : V ≠ T) (at' : dst (F.D V T) (F.r V a) ≤ L) :
    F.r T u = F.r T b := F.side V T u b ne (by unfold dst at *; omega)

/-- The first visible turn is not about a line on which `u` stands next to `b`. -/
theorem not_first (hh : Roomy L f h) (e : F.Equal a b u c) (q : F.Pulse h a b V c t) (gu : dst (F.r V u) (F.r V b) ≤ L) :
    False := by
  have nums := hh
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩ := nums
  have := e V q.live
  have far := q.turn.longStart
  have cb := F.cost V b
  have cu := F.cost V u
  unfold dst at *; omega

theorem not_second (hh : Roomy L f h) {u₁ z₁ : Z} (e : F.Equal a b u u₁) (p : F.Pulse h a b T u₁ z₁)
    (k : F.Equal a b z₁ c) (q : F.Pulse h a b V c t) (wV : 2 * L + 2 ≤ dst (F.r V a) (F.r V b))
    (room : 2 * L + 1 + g ≤ dst (F.r V a) (F.r V b)) (g0 : 0 ≤ g) (g10 : g ≤ L) (gu : dst (F.r V u) (F.r V b) ≤ g) : False := by
  have nums := hh
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩ := nums
  have ne : V ≠ T := (p.spent k).ne q.turn
  have e1 := e V q.live
  have e2 := k V q.live
  by_cases s : dst (F.r T a) (F.r T b) ≤ 2 * L + 1
  · have dr := (p.turn.drift_of hh s ne.symm (Views.live q.live)).2.2
    have far := q.turn.longStart
    have cb := F.cost V b
    have cu := F.cost V u
    unfold dst at *; omega
  · rcases beside ne (F := F) (a := a) (b := b) (by omega) with x | x
    · exact not_behind hh q wV p.turn rfl (by rw [e2]; unfold dst; omega) ne x
    · have := before_like wV room gu g0 ne x
      exact not_first hh e p (by rw [this]; unfold dst; omega)

theorem not_third (hh : Roomy L f h) {u₁ z₁ u₂ z₂ : Z} (e : F.Equal a b u u₁) (p : F.Pulse h a b T u₁ z₁)
    (k : F.Equal a b z₁ u₂) (r : F.Pulse h a b W u₂ z₂) (j : F.Equal a b z₂ c)
    (q : F.Pulse h a b V c t) (wV : f ≤ dst (F.r V a) (F.r V b)) (gu : dst (F.r V u) (F.r V b) ≤ L) : False := by
  have nums := hh
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩ := nums
  have ne : V ≠ W := (r.spent j).ne q.turn
  have e3 := j V q.live
  by_cases s : dst (F.r W a) (F.r W b) ≤ 2 * L + 1
  · -- the turn before is short, so the one before that is wide
    have wT : f ≤ dst (F.r T a) (F.r T b) := by
      apply Int.le_of_not_gt
      intro lt
      exact two_short hh.fit p r k (by omega) (by omega)
    have dr := (r.turn.drift_of hh s ne.symm (Views.live q.live)).2.2
    have e2 := k V q.live
    by_cases same : V = T
    · subst same
      exact not_first hh e p gu
    rcases beside same (F := F) (a := a) (b := b) (by omega) with x | x
    · exact not_behind hh q (by omega) p.turn rfl (by rw [e2, ← e3]; exact dr) same x
    · have := before_like (g := L) (by omega) (by omega) gu (by omega) same x
      exact not_first hh e p (by rw [this]; unfold dst; omega)
  · rcases beside ne (F := F) (a := a) (b := b) (by omega) with x | x
    · exact not_behind hh q (by omega) r.turn rfl (by rw [e3]; unfold dst; omega) ne x
    · have := before_like (g := L) (by omega) (by omega) gu (by omega) ne x
      exact not_second (g := 0) hh e p k r (by omega) (by omega) (by omega) (by omega) (by rw [this]; unfold dst; omega)

/-- **docs/odd.md, (6.7), with (6.6).** If on every visible line with departures `f` or more apart `u` stands next to `b` or `z` next to
`a`, then the chain has no visible turn, or exactly one, about a line with departures less than `f` apart. -/
theorem Sequence.light {i : Nat} (hh : Roomy L f h) (s : F.Sequence h a b u z i) (i3 : i ≤ 3)
    (ends : ∀ X, ¬ F.Pinned X a b → f ≤ dst (F.r X a) (F.r X b) →
      dst (F.r X u) (F.r X b) ≤ L ∨ dst (F.r X z) (F.r X a) ≤ L) :
    (i = 0 ∧ F.Equal a b u z) ∨ ∃ X u' z', F.Pulse h a b X u' z' ∧ F.Equal a b u u' ∧ F.Equal a b z' z ∧
      dst (F.r X a) (F.r X b) < f := by
  have nums := hh
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7, g8⟩ := nums
  have flipD : ∀ {X : I}, f ≤ dst (F.r X a) (F.r X b) → f ≤ dst (F.r X b) (F.r X a) := by
    intro X w; unfold dst at *; omega
  cases s with
  | done e => exact .inl ⟨rfl, e⟩
  | @step _ u₁ z₁ _ X _ e p s =>
    cases s with
    | done k =>
      by_cases w : dst (F.r X a) (F.r X b) < f
      · exact .inr ⟨X, _, _, p, e, k, w⟩
      exfalso
      rcases ends X p.live (by omega) with x | x
      · exact not_first hh e p x
      · exact not_first hh k.swap p.flip x
    | @step _ u₂ z₂ _ Y _ k q s =>
      exfalso
      cases s with
      | done j =>
        by_cases w : dst (F.r X a) (F.r X b) < f
        · by_cases w' : dst (F.r Y a) (F.r Y b) < f
          · exact two_short hh.fit p q k w w'
          rcases ends Y q.live (by omega) with x | x
          · exact not_second (g := L) hh e p k q (by omega) (by omega) (by omega) (by omega) x
          · exact not_first hh j.swap q.flip x
        · rcases ends X p.live (by omega) with x | x
          · exact not_first hh e p x
          · have := flipD (X := X) (by omega)
            exact not_second (g := L) hh j.swap q.flip k.swap p.flip (by omega) (by omega) (by omega) (by omega) x
      | @step _ u₃ z₃ _ M _ j r s =>
        cases s with
        | done l =>
          have left := fun (w : f ≤ dst (F.r X a) (F.r X b)) => ends X p.live w
          by_cases w : dst (F.r X a) (F.r X b) < f
          · by_cases w' : dst (F.r Y a) (F.r Y b) < f
            · exact two_short hh.fit p q k w w'
            have := flipD (X := Y) (by omega)
            rcases ends Y q.live (by omega) with x | x
            · exact not_second (g := L) hh e p k q (by omega) (by omega) (by omega) (by omega) x
            · exact not_second (g := L) hh l.swap r.flip j.swap q.flip (by omega) (by omega) (by omega) (by omega) x
          · have := flipD (X := X) (by omega)
            rcases left (by omega) with x | x
            · exact not_first hh e p x
            · exact not_third hh l.swap r.flip j.swap q.flip k.swap p.flip (by omega) x
        | step _ _ _ => omega

end Views
end Reading
