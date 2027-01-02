import InfiniteBurnside.Odd.Frame.ThreeTurns

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Rows of turns about lines with close departures

Turns about lines on which `a` and `b` are at most `m` laps apart in departures. A row of them, of any length, has equal
ends or a pivot on which the two ends stick out on opposite sides. A pinned line is such a line with `m = L`.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h m : Int} {I Z : Type} {F : Views L f I Z} {X Y M N : I} {a b c u v z t w : Z}

/-- The extra relation for close departures. -/
structure Close (L f h m : Int) : Prop where
  fit : Fit L f h
  m0 : 0 ≤ m
  room : 3 * L + m ≤ h

/-- A turn about a line with close departures. -/
structure Step (F : Views L f I Z) (h m : Int) (a b : Z) (X : I) (u z : Z) : Prop where
  turn : F.Turn h a b X u z
  small : dst (F.r X a) (F.r X b) ≤ m

theorem Step.flip (s : F.Step h m a b X u z) : F.Step h m b a X z u :=
  ⟨s.turn.flip, by have := s.small; unfold dst at *; omega⟩

theorem Step.ne (s : F.Step h m a b X u c) (k : F.Step h m a b Y c z) : X ≠ Y := by
  rintro rfl
  exact (Int.not_le_of_gt k.turn.longStart) s.turn.finish

theorem Turn.long (s : F.Turn h a b X u z) :
    h + 1 - L ≤ dst (F.r X a) (F.r X z) ∧ h + 1 - L ≤ dst (F.r X b) (F.r X u) := by
  have := s.longFinish
  have := s.longStart
  have := F.cost X a
  have := F.cost X b
  have := F.cost X u
  have := F.cost X z
  unfold dst at *; omega

theorem Step.fixed (g : Close L f h m) (s : F.Step h m a b X u z) (flat : F.r X a = F.r X b)
    (act : F.r Y a ≠ F.r Y b) : F.p Y u = F.P Y X ∧ F.p Y z = F.P Y X := by
  have ne : X ≠ Y := by rintro rfl; exact act flat
  have p := between act ne
  obtain ⟨m1, m2⟩ := s.turn.long
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7⟩ := g
  exact ⟨(F.freeze X Y u ne (by unfold dst at *; omega)).symm, (F.freeze X Y z ne (by unfold dst at *; omega)).symm⟩

theorem Step.clear (g : Close L f h m) (s : F.Step h m a b X u z) (act : F.r Y a ≠ F.r Y b) (ne : X ≠ Y) :
    dst (F.D Y X) (F.r Y z) ≤ L ∧ dst (F.P Y X) (F.p Y z) ≤ L := by
  have p := between act ne
  obtain ⟨m1, m2⟩ := s.turn.long
  have hi := s.small
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7⟩ := g
  apply F.thin X Y z ne
  unfold dst at *; omega

theorem Step.near (g : Close L f h m) (s : F.Step h m a b X u c) (k : F.Step h m a b Y c z) (flat : F.r X a = F.r X b) :
    L + 1 ≤ dst (F.D X Y) (F.r X c) := by
  obtain ⟨m1, m2⟩ := s.turn.long
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7⟩ := g
  apply Int.le_of_not_gt
  intro lt
  have p : f ≤ dst (F.D X Y) (F.r X a) := by unfold dst at *; omega
  have e := (F.freeze X Y a (s.ne k) p).symm.trans (F.freeze X Y b (s.ne k) (by rwa [← flat]))
  have := k.turn.order
  omega

/-- Of two such turns in a row, exactly one is about a line with equal departures. -/
theorem alternate (g : Close L f h m) (s : F.Step h m a b X u c) (k : F.Step h m a b Y c z) :
    F.r X a ≠ F.r X b ↔ F.r Y a = F.r Y b := by
  constructor
  · intro q
    apply Classical.byContradiction
    intro t
    have n := (s.clear g t (s.ne k)).1
    have p := between q (s.ne k).symm
    have lo := k.turn.long.2
    have hi := k.small
    obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7⟩ := g
    unfold dst at *; omega
  · intro e q
    have p := (F.thin X Y c (s.ne k) (s.near g k q)).1
    have t := k.flip.near g s.flip e.symm
    omega

theorem no_valley (g : Close L f h m) (s : F.Step h m a b X u c) (k : F.Step h m a b M c z) (l : F.Step h m a b Y z t)
    (p : F.r X a ≠ F.r X b) (q : F.r Y a ≠ F.r Y b) : False := by
  have flat := (alternate g s k).mp p
  obtain ⟨x1, x2⟩ := k.fixed g flat p
  obtain ⟨y1, y2⟩ := k.fixed g flat q
  have ne : X ≠ Y := by
    rintro rfl
    have e := s.turn.finish
    rw [x1, ← x2] at e
    exact (Int.not_le_of_gt l.turn.longStart) e
  have readY := (s.clear g q ne).2
  have readX := (l.flip.clear g p.symm ne.symm).2
  have close := g
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7⟩ := g
  have equality : F.P X Y = F.p X b := by
    apply F.freeze Y X b ne.symm
    have lh := l.turn.longStart
    have lc := F.line Y X ne.symm
    have bc := F.cost Y b
    unfold dst at *; omega
  have sf := s.turn.longFinish
  have spread := s.small
  have ac := F.cost X a
  have bc := F.cost X b
  unfold dst at *; omega

theorem triple (g : Close L f h m) (s : F.Step h m a b X u c) (k : F.Step h m a b M c z) (l : F.Step h m a b Y z t) :
    F.r X a = F.r X b ∧ F.r M a ≠ F.r M b ∧ F.r Y a = F.r Y b := by
  by_cases p : F.r M a = F.r M b
  · have q := (alternate g s k).mpr p
    have r : F.r Y a ≠ F.r Y b := fun n => (alternate g k l).mpr n p
    exact (no_valley g s k l q r).elim
  · refine ⟨Classical.byContradiction fun q => p ((alternate g s k).mp q), p, (alternate g k l).mp p⟩

/-- Equal prices for every observer with distinct departures. -/
def Same (F : Views L f I Z) (a b u z : Z) : Prop := ∀ X, F.r X a ≠ F.r X b → F.p X u = F.p X z

theorem Step.flat (g : Close L f h m) (s : F.Step h m a b X u z) (p : F.r X a = F.r X b) :
    F.Same a b u z := fun _ q => (s.fixed g p q).1.trans (s.fixed g p q).2.symm

/-- One turn controls both ends of the row. -/
structure Center (F : Views L f I Z) (h m : Int) (a b u z : Z) (X : I) (v w : Z) : Prop where
  step : F.Step h m a b X v w
  before : F.Same a b u v
  after : F.Same a b w z
  exactly : u = v ∧ z = w ∨ F.r X a ≠ F.r X b

/-- A nonempty row, whose lines satisfy `Q`. -/
inductive Steps (F : Views L f I Z) (h m : Int) (Q : I → Prop) (a b : Z) : Z → Z → Prop where
  | one {X u v} : Q X → F.Step h m a b X u v → Steps F h m Q a b u v
  | more {X u v z} : Q X → F.Step h m a b X u v → Steps F h m Q a b v z → Steps F h m Q a b u z

variable {Q : I → Prop}

/-- **Every nonempty row has a pivot.** -/
theorem Steps.compress (g : Close L f h m) (p : F.Steps h m Q a b u z) : ∃ X v w, Q X ∧ F.Center h m a b u z X v w := by
  have refl : ∀ u, F.Same a b u u := fun _ _ _ => rfl
  cases p with
  | one q s => exact ⟨_, _, _, q, s, refl _, refl _, .inl ⟨rfl, rfl⟩⟩
  | @more X _ _ _ qX s r =>
    cases r with
    | one qK k =>
      by_cases q : F.r X a = F.r X b
      · have act : F.r _ a ≠ F.r _ b := fun e => (alternate g s k).mpr e q
        exact ⟨_, _, _, qK, k, s.flat g q, refl _, .inr act⟩
      · exact ⟨_, _, _, qX, s, refl _, k.flat g ((alternate g s k).mp q), .inr q⟩
    | more qK k l =>
      cases l with
      | one qE e =>
        have q := triple g s k e
        exact ⟨_, _, _, qK, k, s.flat g q.1, e.flat g q.2.2, .inr q.2.1⟩
      | more qE e t =>
        cases t with
        | one _ j => exact ((triple g s k e).2.1 (triple g k e j).1).elim
        | more _ j _ => exact ((triple g s k e).2.1 (triple g k e j).1).elim

/-- The two ends stick out on opposite sides. -/
def Across (F : Views L f I Z) (a b u z : Z) (X : I) : Prop :=
  (F.r X u + (L + 1) ≤ min (F.r X a) (F.r X b) ∧ max (F.r X a) (F.r X b) + (L + 1) ≤ F.r X z) ∨
  (F.r X z + (L + 1) ≤ min (F.r X a) (F.r X b) ∧ max (F.r X a) (F.r X b) + (L + 1) ≤ F.r X u)

theorem Center.across (g : Close L f h m) (p : F.Center h m a b u z X v w) : F.Across a b u z X := by
  have L0 : 0 ≤ L := g.fit.pos
  have near : ∀ {x y}, F.p X x = F.p X y → dst (F.r X x) (F.r X y) ≤ L := by
    intro x y e
    have := F.cost X x
    have := F.cost X y
    unfold dst; omega
  have left : dst (F.r X u) (F.r X v) ≤ L := by
    rcases p.exactly with ⟨rfl, _⟩ | q
    · unfold dst; omega
    · exact near (p.before X q)
  have right : dst (F.r X z) (F.r X w) ≤ L := by
    rcases p.exactly with ⟨_, rfl⟩ | q
    · unfold dst; omega
    · exact near (p.after X q).symm
  have mid := p.step.small
  have ord := p.step.turn.order
  obtain ⟨m1, m2⟩ := p.step.turn.long
  have ca := F.cost X a
  have cb := F.cost X b
  have cv := F.cost X v
  have cw := F.cost X w
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := p.step.turn
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6, g7⟩ := g
  unfold Across
  unfold dst at *; omega

/-- The departures on a pinned line are at most `L` apart. -/
theorem Pinned.close (q : F.Pinned X a b) : dst (F.r X a) (F.r X b) ≤ L := by
  obtain ⟨i, x, y⟩ := q
  have := F.band_cost X a i x
  have := F.band_cost X b i y
  have := F.band_low X a i x
  have := F.band_low X b i y
  have := F.cost X a
  have := F.cost X b
  unfold dst; omega

/-- **Every chain of full turns:** its ends are equal, or a pinned line is a pivot on which they stick out on
opposite sides, or there are one to three visible turns. -/
theorem Row.cases (g : Fit L f h) (s : F.Row h a b u z) :
    u = z ∨ (∃ X, F.Pinned X a b ∧ F.Across a b u z X) ∨ ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ F.Sequence h a b u z i := by
  have close : Close L f h L := ⟨g, g.pos, by have := g.five; have := g.pos; omega⟩
  have split : u = z ∨ F.Steps h L (fun X => F.Pinned X a b) a b u z ∨ ∃ i, 1 ≤ i ∧ F.Sequence h a b u z i := by
    induction s with
    | nil => exact .inl rfl
    | @cons X u v z t r ih =>
      by_cases p : F.Pinned X a b
      · have st : F.Step h L a b X u v := ⟨t, p.close⟩
        rcases ih with rfl | q | ⟨i, i1, q⟩
        · exact .inr (.inl (.one p st))
        · exact .inr (.inl (.more p st q))
        · refine .inr (.inr ⟨i, i1, q.move fun Y act => ?_⟩)
          have ne : X ≠ Y := by rintro rfl; exact act p
          have := p.still g t ne (live act)
          exact this.1.symm.trans this.2
      · obtain ⟨i, _, q⟩ := r.three g
        exact .inr (.inr ⟨i + 1, by omega, .step (fun _ _ => rfl) ⟨t, p⟩ q⟩)
  rcases split with e | q | ⟨i, i1, q⟩
  · exact .inl e
  · obtain ⟨X, _, _, p, c⟩ := q.compress close
    exact .inr (.inl ⟨X, p, c.across close⟩)
  · exact .inr (.inr ⟨i, i1, q.three g, q⟩)

end Views
end Reading
