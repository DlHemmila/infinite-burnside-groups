import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Chains of turns, with the error of a reading as a variable

`Views L f`: departures `r`, prices `p` with error `L`, and the rules which connect two observers.
`L + 1` laps between two departures show a mark, `f` laps show as many laps as the highest gate. A *band* is a set of departures
of one point; two points are *pinned* on `X` if their bands meet.

For exponents from 93 on they hold with `L = 9`, `f = 29` and `h ≥ 46` (`views111` in `Error10`).
Here they are only assumed. `Row.three` says that a chain of full turns has at most three visible ones.
-/

namespace Reading
open Tight (dst)

/-- Beyond both `a` and `b` by more than the error. -/
def Beyond (m ra rb rc : Int) : Prop := rc + m ≤ min ra rb ∨ max ra rb + m ≤ rc

structure Views (L f : Int) (I Z : Type) where
  r : I → Z → Int
  p : I → Z → Int
  D : I → I → Int
  P : I → I → Int
  band : I → Z → Int → Prop
  cost : ∀ X z, r X z ≤ p X z ∧ p X z ≤ r X z + L
  line : ∀ X Y, X ≠ Y → D X Y ≤ P X Y ∧ P X Y ≤ D X Y + L
  thin : ∀ X Y z, X ≠ Y → L + 1 ≤ dst (D X Y) (r X z) →
    dst (D Y X) (r Y z) ≤ L ∧ dst (P Y X) (p Y z) ≤ L
  side : ∀ X Y a b, X ≠ Y →
    (D X Y + (L + 1) ≤ r X a ∧ D X Y + (L + 1) ≤ r X b ∨
      r X a + (L + 1) ≤ D X Y ∧ r X b + (L + 1) ≤ D X Y) → r Y a = r Y b
  freeze : ∀ X Y z, X ≠ Y → f ≤ dst (D X Y) (r X z) → P Y X = p Y z
  raw_band : ∀ X z, band X z (r X z)
  band_cost : ∀ X z i, band X z i → i ≤ p X z ∧ p X z ≤ i + L
  band_low : ∀ X z i, band X z i → i ≤ r X z
  band_side : ∀ X Y a b i, X ≠ Y → band X a i → band X b i → L + 1 ≤ dst (D X Y) i → r Y a = r Y b
  conflict : ∀ X Y a b c, X ≠ Y → Beyond (L + 1) (r X a) (r X b) (r X c) →
    Beyond (L + 1) (r Y a) (r Y b) (r Y c) →
    (∃ i, band X a i ∧ band X b i) ∨ ∃ i, band Y a i ∧ band Y b i

/-- The relations between error, freeze and half of the exponent. -/
structure Fit (L f h : Int) : Prop where
  pos : 0 ≤ L
  low : 2 * L ≤ f
  high : f ≤ 4 * L
  five : 5 * L ≤ h
  roof : f + 2 * L ≤ h + 1

namespace Views
variable {L f h : Int} {I Z : Type} (F : Views L f I Z) {X Y M N W : I} {a b c u v z t w : Z}

/-- One full turn. -/
structure Turn (h : Int) (a b : Z) (X : I) (u z : Z) : Prop where
  start : dst (F.p X a) (F.p X u) ≤ h
  middle : dst (F.p X a) (F.p X b) ≤ h
  finish : dst (F.p X b) (F.p X z) ≤ h
  longStart : h < dst (F.p X b) (F.p X u)
  longFinish : h < dst (F.p X a) (F.p X z)
  spin : dst (F.r X u) (F.r X z) = 2 * h + 1
  full : dst (F.p X u) (F.p X z) = 2 * h + 1

def Pinned (X : I) (a b : Z) : Prop := ∃ i, F.band X a i ∧ F.band X b i

variable {F}

theorem Turn.flip (s : F.Turn h a b X u z) : F.Turn h b a X z u := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := s
  refine ⟨s3, ?_, s1, s5, s4, ?_, ?_⟩ <;> unfold dst at * <;> omega

theorem Pinned.flip (q : F.Pinned X a b) : F.Pinned X b a := by obtain ⟨i, x, y⟩ := q; exact ⟨i, y, x⟩

theorem live (q : ¬ F.Pinned X a b) : F.r X a ≠ F.r X b :=
  fun e => q ⟨_, F.raw_band X a, by rw [e]; exact F.raw_band X b⟩

theorem Turn.order (s : F.Turn h a b X u z) :
    (F.p X u < F.p X a ∧ F.p X a < F.p X b ∧ F.p X b < F.p X z) ∨
    (F.p X z < F.p X b ∧ F.p X b < F.p X a ∧ F.p X a < F.p X u) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := s
  unfold dst at *; omega

/-- (6.6) A turn about a pinned line changes no price of a line which separates `a` and `b`. -/
theorem Pinned.still (g : Fit L f h) (q : F.Pinned X a b) (s : F.Turn h a b X u z) (ne : X ≠ Y)
    (act : F.r Y a ≠ F.r Y b) : F.P Y X = F.p Y u ∧ F.P Y X = F.p Y z := by
  obtain ⟨i, x, y⟩ := q
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have close : dst (F.D X Y) i ≤ L := by
    apply Int.le_of_not_gt
    intro lt
    exact act (F.band_side X Y a b i ne x y (by omega))
  have := F.band_cost X a i x
  have := F.band_cost X b i y
  have := F.cost X u
  have := F.cost X z
  have h1 := s.longStart
  have h2 := s.longFinish
  exact ⟨F.freeze X Y u ne (by unfold dst at *; omega), F.freeze X Y z ne (by unfold dst at *; omega)⟩

theorem between (act : F.r Y a ≠ F.r Y b) (ne : X ≠ Y) :
    min (F.r X a) (F.r X b) - L ≤ F.D X Y ∧ F.D X Y ≤ max (F.r X a) (F.r X b) + L := by
  apply Classical.byContradiction
  intro bad
  exact act (F.side X Y a b ne (by omega))

/-- `c` is the end of an earlier turn about `Y`, up to turns which `Y` does not see. -/
structure Spent (F : Views L f I Z) (h : Int) (a b : Z) (Y : I) (c : Z) : Prop where
  active : F.r Y a ≠ F.r Y b
  far : h < dst (F.p Y a) (F.p Y c)
  near : dst (F.p Y b) (F.p Y c) ≤ h
  off : (F.p Y a < F.p Y b ∧ F.p Y b < F.p Y c) ∨ (F.p Y c < F.p Y b ∧ F.p Y b < F.p Y a)

theorem Turn.spent (s : F.Turn h a b X u z) (act : F.r X a ≠ F.r X b) : F.Spent h a b X z :=
  ⟨act, s.longFinish, s.finish, by have := s.order; omega⟩

theorem Spent.eq (q : F.Spent h a b X c) (e : F.p X c = F.p X z) : F.Spent h a b X z := by
  obtain ⟨l, g, j, o⟩ := q
  rw [e] at g j o
  exact ⟨l, g, j, o⟩

theorem Spent.ne (q : F.Spent h a b Y u) (s : F.Turn h a b X u z) : X ≠ Y := by
  rintro rfl
  exact (Int.not_le_of_gt s.longStart) q.near

theorem Spent.lock (g : Fit L f h) (q : F.Spent h a b Y u) (ne : X ≠ Y) (far : L + 1 ≤ dst (F.D X Y) (F.r X u)) :
    F.P X Y = F.p X a := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have := (F.thin X Y u ne far).2
  have := F.line Y X ne.symm
  have := F.cost Y a
  have := q.far
  apply F.freeze Y X a ne.symm
  unfold dst at *; omega

theorem lock_price (ne : X ≠ Y) (far : f + L ≤ dst (F.P X Y) (F.p X a)) : F.P Y X = F.p Y a := by
  have := F.line X Y ne
  have := F.cost X a
  apply F.freeze X Y a ne
  unfold dst at *; omega

/-- (6.6), second half: the end of a visible turn sticks out if the turn before was visible. -/
theorem Turn.apart (g : Fit L f h) (s : F.Turn h a b X u z) (prev : F.Spent h a b Y u) :
    Beyond (L + 1) (F.r X a) (F.r X b) (F.r X z) := by
  have ne := prev.ne s
  have cu := F.cost X u
  have cz := F.cost X z
  have ca := F.cost X a
  have cb := F.cost X b
  have ord := s.order
  have bet := between prev.active ne
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := s
  have fit := g
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  apply Classical.byContradiction
  intro bad
  unfold Beyond at bad
  have lu : L + 1 ≤ dst (F.D X Y) (F.r X u) := by unfold dst at *; omega
  have eq := prev.lock fit ne lu
  have cy := F.line X Y ne
  have atU := F.freeze X Y u ne (by unfold dst at *; omega)
  have atB := F.freeze X Y b ne (by unfold dst at *; omega)
  have off := prev.off
  omega

end Views
end Reading
