import InfiniteBurnside.Odd.Frame.Views

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! # At most three visible turns, for any error `L` and freeze `f` that fit to `h` -/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h : Int} {I Z : Type} {F : Views L f I Z} {X Y M N W : I} {a b c u v z t w : Z}

/-- The far price arm of a turn after a visible one is longer than the error. -/
theorem Turn.margin (g : Fit L f h) (s : F.Turn h a b X u z) (prev : F.Spent h a b Y u) :
    L + 1 ≤ dst (F.p X b) (F.p X z) := by
  have ne := prev.ne s
  have cu := F.cost X u
  have ca := F.cost X a
  have cb := F.cost X b
  have bet := between prev.active ne
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := s
  have fit := g
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  apply Int.le_of_not_gt
  intro small
  have lu : L + 1 ≤ dst (F.D X Y) (F.r X u) := by unfold dst at *; omega
  have eq := prev.lock fit ne lu
  have k := lock_price (a := b) ne (by rw [eq]; unfold dst at *; omega)
  have j := lock_price (a := u) ne (by rw [eq]; unfold dst at *; omega)
  have off := prev.off
  omega

/-- A turn that changes the price of an observer misled before starts near this observer. -/
theorem Turn.latch (g : Fit L f h) (s : F.Turn h a b X u z) (prev : F.Spent h a b Y u)
    (space : F.p Y z ≠ F.p Y u) : dst (F.D X Y) (F.r X u) < f := by
  apply Int.lt_of_not_ge
  intro far
  have ne := prev.ne s
  have lock := F.freeze X Y u ne far
  have small : dst (F.D X Y) (F.r X z) < f := by
    apply Int.lt_of_not_ge
    intro large
    exact space ((F.freeze X Y z ne large).symm.trans lock)
  have ca := F.cost X a
  have cz := F.cost X z
  have diff := prev.far
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := s
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have thin := (F.thin X Y a ne (by unfold dst at *; omega)).2
  rw [lock] at thin
  unfold dst at *; omega

theorem Turn.hidden (g : Fit L f h) (s : F.Turn h a b X u z) (prev : F.Spent h a b Y u)
    (same : F.p X z = F.p X t) (bad : ¬ Beyond (L + 1) (F.r X a) (F.r X b) (F.r X t)) :
    f + L ≤ dst (F.p X a) (F.p X b) ∧ L + 1 ≤ dst (F.p X z) (F.p X b) ∧
    ∀ i : Int, i ≤ F.p X b → F.p X b ≤ i + L → L + 1 ≤ dst i (F.r X z) := by
  have ne := prev.ne s
  have cu := F.cost X u
  have cz := F.cost X z
  have ca := F.cost X a
  have cb := F.cost X b
  have ct := F.cost X t
  have ord := s.order
  have bet := between prev.active ne
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := s
  have fit := g
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  unfold Beyond at bad
  have lu : L + 1 ≤ dst (F.D X Y) (F.r X u) := by unfold dst at *; omega
  have eq := prev.lock fit ne lu
  have cy := F.line X Y ne
  have atB := F.freeze X Y b ne (by unfold dst at *; omega)
  have near : dst (F.D X Y) (F.r X u) < f := by
    apply Int.lt_of_not_ge
    intro far
    have atU := F.freeze X Y u ne far
    have off := prev.off
    omega
  refine ⟨?_, ?_, fun i l r => ?_⟩ <;> unfold dst at * <;> omega

theorem joint (g : Fit L f h) (ne : X ≠ Y)
    (x : f + L ≤ dst (F.p X a) (F.p X b)) (y : f + L ≤ dst (F.p Y b) (F.p Y a))
    (longX : h + 1 ≤ dst (F.p X a) (F.p X c)) (longY : h + 1 ≤ dst (F.p Y b) (F.p Y c))
    (reachX : ∀ i : Int, i ≤ F.p X b → F.p X b ≤ i + L → L + 1 ≤ dst i (F.r X c))
    (reachY : L + 1 ≤ dst (F.p Y c) (F.p Y a)) : False := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  have align : F.P X Y = F.p X b ∧ F.P Y X = F.p Y a := by
    by_cases far : L + 1 ≤ dst (F.D X Y) (F.r X c)
    · have near := (F.thin X Y c ne far).2
      have q := lock_price (F := F) (a := b) ne.symm (by unfold dst at *; omega)
      exact ⟨q, lock_price ne (by rw [q]; unfold dst at *; omega)⟩
    · have := F.cost X a
      have := F.cost X c
      have q := F.freeze X Y a ne (by unfold dst at *; omega)
      exact ⟨lock_price ne.symm (by rw [q]; unfold dst at *; omega), q⟩
  have g := F.line X Y ne
  rw [align.1] at g
  have near := (F.thin X Y c ne (reachX _ g.1 g.2)).2
  rw [align.2] at near
  unfold dst at *; omega

/-- Equal prices on every line which is not pinned. -/
def Equal (F : Views L f I Z) (a b u z : Z) : Prop := ∀ X, ¬ F.Pinned X a b → F.p X u = F.p X z

theorem Equal.trans (q : F.Equal a b u v) (r : F.Equal a b v z) : F.Equal a b u z :=
  fun X k => (q X k).trans (r X k)

theorem Equal.swap (q : F.Equal a b u v) : F.Equal b a v u := fun X k => (q X fun r => k r.flip).symm

/-- A turn about a line whose bands do not meet. -/
structure Pulse (F : Views L f I Z) (h : Int) (a b : Z) (X : I) (u z : Z) : Prop where
  turn : F.Turn h a b X u z
  live : ¬ F.Pinned X a b

theorem Pulse.flip (q : F.Pulse h a b X u z) : F.Pulse h b a X z u := ⟨q.turn.flip, fun k => q.live k.flip⟩

theorem Pulse.spent (q : F.Pulse h a b X u z) (e : F.Equal a b z t) : F.Spent h a b X t :=
  (q.turn.spent (Views.live q.live)).eq (e _ q.live)

theorem Pulse.far (g : Fit L f h) (q : F.Pulse h a b X u z) (r : F.Pulse h a b Y t v) (e : F.Equal a b v u) :
    Beyond (L + 1) (F.r X a) (F.r X b) (F.r X z) := q.turn.apart g (r.spent e)

theorem Beyond.flip {m ra rb rc : Int} (q : Beyond m ra rb rc) : Beyond m rb ra rc := by unfold Beyond at *; omega

/-- (6.6) No point sticks out on two visible lines. -/
theorem Pulse.touch (q : F.Pulse h a b X u c) (r : F.Pulse h a b Y t v) (e : F.Equal a b c t)
    (l : Beyond (L + 1) (F.r X a) (F.r X b) (F.r X w)) (k : Beyond (L + 1) (F.r Y a) (F.r Y b) (F.r Y w)) : False :=
  (F.conflict X Y a b w (q.spent e |>.ne r.turn).symm l k).elim q.live r.live

/-- Two visible turns in the middle of four are impossible. -/
theorem four_pulses (g : Fit L f h) {u₁ u₂ u₃ u₄ z₁ z₂ z₃ z₄ : Z}
    (p : F.Pulse h a b X u₁ z₁) (q : F.Pulse h a b Y u₂ z₂)
    (r : F.Pulse h a b M u₃ z₃) (s : F.Pulse h a b W u₄ z₄)
    (e : F.Equal a b z₁ u₂) (k : F.Equal a b z₂ u₃) (j : F.Equal a b z₃ u₄) : False := by
  have l := q.far g p e
  have m := r.flip.far g s.flip j.swap
  have badY : ¬ Beyond (L + 1) (F.r Y a) (F.r Y b) (F.r Y u₃) := fun v => q.touch r k v (Beyond.flip m)
  have badZ : ¬ Beyond (L + 1) (F.r M b) (F.r M a) (F.r M z₂) := fun v => r.flip.touch q.flip k.swap v (Beyond.flip l)
  have left := q.turn.hidden g (p.spent e) (t := u₃) (k _ q.live) badY
  have right := r.turn.flip.hidden g (s.flip.spent j.swap) (t := z₂) (k _ r.live).symm badZ
  have ne := ((q.spent k).ne r.turn).symm
  have matchZ : F.p M u₃ = F.p M z₂ := (k _ r.live).symm
  have last := q.turn.longFinish
  have first := r.turn.longStart
  have distal := right.2.1
  rw [matchZ] at first distal
  exact joint g ne left.1 right.1 (c := z₂) last first left.2.2 distal

/-- The number of visible turns between two points. -/
inductive Sequence (F : Views L f I Z) (h : Int) (a b : Z) : Z → Z → Nat → Prop where
  | done {u v} : F.Equal a b u v → Sequence F h a b u v 0
  | step {x u v z X k} : F.Equal a b x u → F.Pulse h a b X u v → Sequence F h a b v z k → Sequence F h a b x z (k + 1)

theorem Sequence.move {i : Nat} (e : F.Equal a b t u) (r : F.Sequence h a b u z i) : F.Sequence h a b t z i := by
  cases r with
  | done k => exact .done (e.trans k)
  | step k p s => exact .step (e.trans k) p s

theorem Sequence.three {i : Nat} (g : Fit L f h) (s : F.Sequence h a b u z i) : i ≤ 3 := by
  cases s with
  | done => omega
  | step _ p s =>
    cases s with
    | done => omega
    | step e q s =>
      cases s with
      | done => omega
      | step k r s =>
        cases s with
        | done => omega
        | step j s _ => exact (four_pulses g p q r s e k j).elim

/-- Any chain of full turns. -/
inductive Row (F : Views L f I Z) (h : Int) (a b : Z) : Z → Z → Prop where
  | nil {u} : Row F h a b u u
  | cons {X u v z} : F.Turn h a b X u v → Row F h a b v z → Row F h a b u z

/-- **(8.5) Every chain of full turns, of any length, has at most three visible ones.** -/
theorem Row.three (g : Fit L f h) (s : F.Row h a b u z) : ∃ i, i ≤ 3 ∧ F.Sequence h a b u z i := by
  have : ∃ i, F.Sequence h a b u z i := by
    induction s with
    | nil => exact ⟨0, .done fun _ _ => rfl⟩
    | @cons X u v z t _ ih =>
      obtain ⟨i, s⟩ := ih
      by_cases p : F.Pinned X a b
      · refine ⟨i, s.move fun Y act => ?_⟩
        have ne : X ≠ Y := by rintro rfl; exact act p
        have := p.still g t ne (live act)
        exact this.1.symm.trans this.2
      · exact ⟨i + 1, .step (fun _ _ => rfl) ⟨t, p⟩ s⟩
  obtain ⟨i, s⟩ := this
  exact ⟨i, s.three g, s⟩

end Views
end Reading
