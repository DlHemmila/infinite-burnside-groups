import InfiniteBurnside.Odd.Step.ReduceReal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-!
# Long runs, E2: the outside exits

`ChainOf.ends`: the cases of `ChainOf.few` with the full turns about the first and the last line (`Ends`).
`Spent.outside`: if the arm from `b` to the finish price on `X` is at most `2 L`, then the start `u` lies at least `h + 1 - 2 L` in price and `h + 1 - 3 L` in departures
outside the base, on the side of `a`. At 93 these are 29 and 20. With two actual ends this holds without a further assumption (`Points.outside`).
`Spent.outside_end`: then `u` leaves `a → b` like the remote points of `X` in its direction.
-/

namespace Reading
open Tight (dst)
namespace Views
variable {L f h : Int} {I Z' : Type} {F : Views L f I Z'} {X Y Z : I} {a b c c' u z : Z'} {Q : I → Prop}

/-- `Few` with the full turns about the outer lines. -/
inductive Ends (F : Views L f I Z') (h : Int) (Q : I → Prop) (a b u z : Z') : Prop where
  | one {X x y} : Q X → F.Pulse h a b X x y → F.Equal a b u x → F.Equal a b y z →
      (L + 1 ≤ dst (F.p X u) (F.p X a) ∨ L + 1 ≤ dst (F.p X z) (F.p X b)) → Ends F h Q a b u z
  | point {X Z c} : Q X → Q Z → X ≠ Z → ¬ F.Pinned X a b → ¬ F.Pinned Z a b → F.Spent h a b X c → F.Spent h b a Z c →
      F.Spent h b a X u → F.Spent h a b Z z → L + 1 ≤ dst (F.p X u) (F.p X a) → L + 1 ≤ dst (F.p Z z) (F.p Z b) →
      dst (F.p X a) (F.p X b) ≤ h → dst (F.p Z b) (F.p Z a) ≤ h →
      dst (F.p X u) (F.p X c) = 2 * h + 1 → dst (F.p Z c) (F.p Z z) = 2 * h + 1 → Ends F h Q a b u z
  | points {X Y Z c c'} : Q X → Q Y → Q Z → X ≠ Z → F.Points h a b X Y Z c c' →
      F.Spent h b a X u → F.Spent h a b Z z → L + 1 ≤ dst (F.p X u) (F.p X a) → L + 1 ≤ dst (F.p Z z) (F.p Z b) →
      dst (F.p X a) (F.p X b) ≤ h → dst (F.p Z b) (F.p Z a) ≤ h →
      dst (F.p X u) (F.p X c) = 2 * h + 1 → dst (F.p Z c') (F.p Z z) = 2 * h + 1 → Ends F h Q a b u z

private theorem dst_swap (x y : Int) : dst x y = dst y x := by unfold dst; omega

theorem Ends.flip (q : F.Ends h Q a b u z) : F.Ends h Q b a z u := by
  cases q with
  | one q p e k o => exact .one q p.flip k.swap e.swap o.symm
  | point q r ne v w x y s t l m o p i j =>
    exact .point r q ne.symm (fun k => w k.flip) (fun k => v k.flip) y x t s m l p o (by rw [dst_swap]; exact j) (by rw [dst_swap]; exact i)
  | points q r s ne p x y l m o o' i j => exact .points s r q ne.symm p.flip y x m l o' o (by rw [dst_swap]; exact j) (by rw [dst_swap]; exact i)

theorem ChainOf.ends {i : Nat} (g : Fit L f h) (q : F.ChainOf h Q a b u z i) (i1 : 1 ≤ i) (i3 : i ≤ 3) : F.Ends h Q a b u z := by
  have two : ∀ {X Z : I} {c : Z'}, F.Spent h a b X c → F.Spent h b a Z c → X ≠ Z := by
    rintro X _ c x y rfl
    exact Int.not_le_of_gt x.far y.near
  have whole := q.few g i1 i3
  cases q with
  | done => omega
  | @step _ x₁ y₁ _ X _ qX e₁ p₁ q =>
    have startX : F.Spent h b a X u := p₁.flip.spent e₁.swap
    cases q with
    | done e₂ =>
      refine .one qX p₁ e₁ e₂ ?_
      have ord := p₁.turn.order
      have full := p₁.turn.full
      have mid := p₁.turn.middle
      have a1 := e₁ X p₁.live
      have a2 := e₂ X p₁.live
      obtain ⟨g1, g2, g3, g4, g5⟩ := g
      unfold dst at *
      omega
    | @step _ x₂ y₂ _ Y _ qY e₂ p₂ q =>
      have fenceX : L + 1 ≤ dst (F.p X u) (F.p X a) := by
        have := (p₁.flip.turn.arm g (p₂.flip.spent e₂.swap)).1
        rwa [e₁ X p₁.live]
      have spinX : dst (F.p X u) (F.p X x₂) = 2 * h + 1 := by rw [e₁ X p₁.live, ← e₂ X p₁.live]; exact p₁.turn.full
      have c₂ : F.Spent h a b X x₂ := p₁.spent e₂
      have sY : F.Spent h b a Y x₂ := p₂.flip.spent (fun _ _ => rfl)
      cases q with
      | done e₃ =>
        have fenceY : L + 1 ≤ dst (F.p Y z) (F.p Y b) := by
          have := (p₂.turn.arm g c₂).1
          rwa [← e₃ Y p₂.live]
        exact .point qX qY (two c₂ sY) p₁.live p₂.live c₂ sY startX (p₂.spent e₃) fenceX fenceY p₁.turn.middle p₂.flip.turn.middle spinX
          (by rw [← e₃ Y p₂.live]; exact p₂.turn.full)
      | @step _ x₃ y₃ _ Z _ qZ e₃ p₃ q =>
        cases q with
        | step => omega
        | done e₄ =>
          have c₃ : F.Spent h a b Y x₃ := p₂.spent e₃
          have sZ : F.Spent h b a Z y₂ := p₃.flip.spent e₃.swap
          have fenceZ : L + 1 ≤ dst (F.p Z z) (F.p Z b) := by
            have := (p₃.turn.arm g c₃).1
            rwa [← e₄ Z p₃.live]
          have spinZ : dst (F.p Z y₂) (F.p Z z) = 2 * h + 1 := by rw [e₃ Z p₃.live, ← e₄ Z p₃.live]; exact p₃.turn.full
          have finZ : F.Spent h a b Z z := p₃.spent e₄
          by_cases chX : F.p X y₂ = F.p X x₂
          · have cX := c₂.eq chX.symm
            exact .point qX qZ (two cX sZ) p₁.live p₃.live cX sZ startX finZ fenceX fenceZ p₁.turn.middle p₃.flip.turn.middle (by rw [chX]; exact spinX) spinZ
          by_cases chZ : F.p Z x₂ = F.p Z y₂
          · have cZ := sZ.eq chZ.symm
            exact .point qX qZ (two c₂ cZ) p₁.live p₃.live c₂ cZ startX finZ fenceX fenceZ p₁.turn.middle p₃.flip.turn.middle spinX (by rw [chZ]; exact spinZ)
          have pts : F.Points h a b X Y Z x₂ y₂ := ⟨p₂, c₂, sZ, p₁.live, p₃.live, chX, chZ⟩
          refine .points qX qY qZ ?_ pts startX finZ fenceX fenceZ p₁.turn.middle p₃.flip.turn.middle spinX spinZ
          rintro rfl
          have o1 := (pts.outer g).2.1
          have o2 := (pts.flip.outer g).2.1
          have n1 := pts.neX
          have l := pts.latch g
          have sp := p₂.turn.spin
          have s := pts.sights
          have f1 := c₂.price_far.1
          have f2 := sZ.price_far.1
          have t1 := F.freeze Y X x₂ n1
          have t2 := F.freeze Y X y₂ n1
          have ac := pts.across g
          obtain ⟨g1, g2, g3, g4, g5⟩ := g
          unfold Across at ac
          unfold dst at *
          omega

/-- **The outside exit of `u`.** -/
theorem Spent.outside (g : Fit L f h) (fin : F.Spent h a b X c) (st : F.Spent h b a X u) (spin : dst (F.p X u) (F.p X c) = 2 * h + 1)
    (base : dst (F.p X a) (F.p X b) ≤ h) (arm : dst (F.p X c) (F.p X b) ≤ 2 * L) :
    h + 1 - 2 * L ≤ dst (F.p X u) (F.p X a) ∧ Beyond (h + 1 - 3 * L) (F.r X a) (F.r X b) (F.r X u) := by
  obtain ⟨_, f1, f2, f3⟩ := fin
  obtain ⟨_, s1, s2, s3⟩ := st
  have ca := F.cost X a
  have cb := F.cost X b
  have cu := F.cost X u
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  unfold Beyond
  unfold dst at *
  omega

/-- With two actual ends the outer arms are short, so both outside exits are far. -/
theorem Points.outside (g : Fit L f h) (P : F.Points h a b X Y Z c c') (su : F.Spent h b a X u) (sz : F.Spent h a b Z z)
    (o : dst (F.p X a) (F.p X b) ≤ h) (o' : dst (F.p Z b) (F.p Z a) ≤ h) (i : dst (F.p X u) (F.p X c) = 2 * h + 1) (j : dst (F.p Z c') (F.p Z z) = 2 * h + 1) :
    Beyond (h + 1 - 3 * L) (F.r X a) (F.r X b) (F.r X u) ∧ Beyond (h + 1 - 3 * L) (F.r Z b) (F.r Z a) (F.r Z z) :=
  ⟨(P.left.outside g su i o (P.outer g).2.1).2, (P.right.outside g sz (by rw [dst_swap]; exact j) o' (P.flip.outer g).2.1).2⟩

end Views
end Reading

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {X : Observer C} {a b c u : Point C} {h : Int}

/-- The cut of `u` on the base is the one of an end of `X`. -/
theorem Spent.outside_end [Ungapped O] [Narrow O] (K : Policy C) (g : Reading.Fit (O.d + 3) (K.top + 4) h) (room : 4 * (O.d : Int) + 12 ≤ h)
    (fin : (views111 K).Spent h a b X c) (st : (views111 K).Spent h b a X u)
    (spin : dst (K.lap X.1 u.1) (K.lap X.1 c.1) = 2 * h + 1) (base : dst (K.lap X.1 a.1) (K.lap X.1 b.1) ≤ h)
    (arm : dst (K.lap X.1 c.1) (K.lap X.1 b.1) ≤ 2 * (O.d + 3)) :
    ∃ n, C.Way X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt u.1) := by
  have q : Reading.Beyond (h + 1 - 3 * (O.d + 3)) (raw X a) (raw X b) (raw X u) := (Reading.Views.Spent.outside g fin st spin base arm).2
  refine Beyond.end_of ?_
  unfold Reading.Beyond at *
  omega

end Paths.Scene.Measure
