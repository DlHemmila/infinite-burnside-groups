import InfiniteBurnside.Odd.Frame.TwinEdge

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}

def Trail (P : Space α) : Prop :=
  ∀ Z A B C, Z ≠ A → Z ≠ B → Z ≠ C → A ≠ B → B ≠ C →
    3*P.u < P.D B Z A → 3*P.u < P.D C Z B →
    P.D Z A B = 0 ∨ P.D Z B C = 0 ∨ P.D Z A C = 0

namespace Motion
variable {g : Motion P} {X Y Z : α}

/-- At the previous pivot a fourth line distinguishes the outgoing
neighbor from its translate, and sees the two neighboring directions
from far away. The residual alone need not be large. -/
structure Shield (g : Motion P) (Y X : α) : Prop where
  before : 3*P.u < P.D Y (g.f (-1) Y) X
  after : 4*P.u < P.D Y (g.f 1 Y) X
  offset : P.D Y (g.f 1 Y) (g.f 1 X) ≠ 0

/-- A heavy double cannot be followed by a second very large double
across a shield. The two intermediate views would display three prices
on a single chain of two complete gates. -/
theorem Shield.stop (c : Extra P) (tr : Trail P) (p : Shield g Y X) (q : Twin g Y Z)
    (ceiling : g.Limit Y (5*P.u)) (big : 2*P.H - P.u ≤ g.angle Z) : False := by
  have := P.pos;have := P.room
  have a := p.before
  have b := p.after
  have m := p.offset
  have w : 4*P.u < g.Edge Y Z := by
    apply Int.lt_of_not_ge
    intro k
    have := q.slow c k
    omega
  unfold Edge at w
  have l := P.pin _ _ _ w
  have d := P.pin Z (g.f 1 Y) Y (by rw [P.sym];exact w)
  obtain ⟨zy,zt,yt⟩ := Space.ne (Int.lt_trans (by omega : (0:Int)<4*P.u) w)
  have xz : X ≠ Z := by intro e;rw [e,P.sym,l] at b;omega
  have yz : Y ≠ X := (Space.ne (Int.lt_trans (by omega : (0:Int) < 4*P.u) b)).2.1
  have fx : g.f 1 Y ≠ g.f 1 X := fun e => yz (g.inject e)
  have za : Z ≠ g.f 1 X := by intro e;apply m;rw [←e,P.sym];exact l
  have strong : P.D Z Y X = 0 := P.pin Y Z X (by rw [Space.extR l zy.symm yt];exact b)
  have r : P.D Z Y (g.f 1 X) ≤ 4*P.u := by
    apply Int.le_of_not_gt
    intro e
    apply m
    rw [←Space.extR l zy.symm yt]
    exact P.pin _ _ _ e
  have zc := ends_ne q.heavy
  have e := q.a
  rw [g.L0] at e
  have cap : P.D Z (g.f 1 Z) (g.f 1 X) ≤ 4*P.u := by
    apply Int.le_of_not_gt
    intro j
    have v := P.pin _ _ _ j
    rw [←g.dist (-1),g.cancel,g.cancel] at v
    apply e
    rw [Space.extL strong zy xz.symm];exact v
  have zY : 5*P.u < P.D Z Y (g.f 1 Z) := by
    have k := through q.apart 0
    have bnd := q.caps.1
    rw [g.R0,P.sym Z (g.f 1 Z)] at k
    omega
  have endSep : 3*P.u < g.L Z Y 0 := by
    have k := P.tri Z Y (g.f 1 X) (g.f 1 Z) za
    rw [P.sym Z (g.f 1 X) (g.f 1 Z)] at k
    have cut := ceiling Z
    have bound := q.sum
    have other := (q.inward c).2.1
    have large := (Space.count q.caps.1 q.caps.2 (q.inward c)).2.1
    unfold Edge at cut bound
    have := through q.apart 0
    rw [g.R0,P.sym Z (g.f 1 Z)] at this
    omega
  have north : 3*P.u < P.D (g.f 1 Z) Z (g.f 1 Y) := by
    rw [←g.dist (-1),g.cancel,g.cancel]
    rwa [g.L0] at endSep
  have south : 3*P.u < P.D (g.f 1 Y) Z (g.f 1 X) := by
    rw [Space.extR d zt.symm yt.symm,←g.dist (-1),g.cancel,g.cancel];exact a
  have all := tr Z (g.f 1 X) (g.f 1 Y) (g.f 1 Z) za zt zc.1 fx.symm
    (fun t => zy (g.inject t).symm) south north
  rcases all with eq|eq|eq
  · rw [←Space.extL eq za zt] at w;omega
  · apply q.c
    unfold R;rw [P.sym];exact eq
  rw [←Space.extL eq za zc.1] at zY
  omega

end Motion
end Ridge
