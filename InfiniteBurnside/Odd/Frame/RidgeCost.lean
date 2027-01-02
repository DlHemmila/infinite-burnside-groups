import InfiniteBurnside.Odd.Frame.RidgeTriple

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}

namespace Space
variable {a b w s i j : Int}

theorem cut_cost (r : Block P a i) (t : Block P w j) (l : s ≤ i+j) :
    (2*P.u < w → 2*P.u < a → s < 2*P.u) ∧
    (2*P.u < w → P.u ≤ a → s < 3*P.u) ∧
    (2*P.u < w → 3*P.u < 2*a → 2*s < 5*P.u) ∧
    (P.u ≤ w → 2*P.u < a → s < 3*P.u) :=
  ⟨fun e f => by have := r.1 f;have := t.1 e;omega,
   fun e f => by have := r.2.1;have := t.1 e;omega,
   fun e f => by have := r.2.2.2.2.1 f;have := t.1 e;omega,
   fun e f => by have := r.1 f;have := t.2.1;omega⟩

theorem count (pa : a ≤ 4*P.u) (pb : b ≤ 4*P.u) (q : Block P a b) :
    a+b < 5*P.u ∧ (a+b > 4*P.u → 3*P.u < a ∨ 3*P.u < b) ∧
    (a ≤ 2*P.u → b ≤ 2*P.u → 2*(a+b) ≤ 7*P.u) := by
  have := P.pos
  have := q.1
  have := q.2.1
  have := q.2.2.2.2.1
  omega

theorem narrow_sum (q : Block P a b) (f : Block P s a) (g : Block P s b)
    (u : P.u < s) (lo : s ≤ 2*P.u) : a+b+s ≤ 5*P.u := by
  have w := f.2.1
  have w' := g.2.1
  have p := f.2.2.2.2.1
  have p' := g.2.2.2.2.1
  have h := q.2.2.2.2.1
  omega
end Space

namespace Motion
variable {g : Motion P} {X Y : α}

theorem Doubled.slow (p : Doubled g X Y) (c : Extra P)
    (w : g.Edge X Y ≤ 4*P.u) :
    g.angle X < 3*P.u ∧
    (2*P.u < g.angle X → g.angle Y + g.angle X ≤ 10*P.u) ∧
    (P.u ≤ g.angle X → g.angle Y ≤ 8*P.u) ∧ g.angle Y < 9*P.u := by
  obtain ⟨b,⟨i,j,ai,ej,s⟩,⟨k,m,bk,em,t⟩⟩ := p.split c
  have l := Space.cut_cost ai ej s
  have r := Space.cut_cost bk em t
  obtain ⟨a,z,h⟩ := Space.count p.caps.1 p.caps.2 (p.inward c)
  have := p.heavy
  have := p.sum
  have := P.pos;have := P.room
  have big : 6*P.u < g.angle Y := by omega
  have f : P.u < g.Edge X Y := by omega
  have hh : P.u ≤ g.angle X → g.angle Y ≤ 8*P.u := by
    intro hi
    by_cases top : 3*P.u < g.Edge X Y
    · have := b top
      omega
    omega
  have final : g.angle Y < 9*P.u := by omega
  refine ⟨?_,?_,hh,final⟩
  · by_cases short : g.Edge X Y ≤ 2*P.u
    · have := l.2.2.2
      have := r.2.2.2
      omega
    have := l.2.1; have := r.2.1
    omega
  intro hi
  by_cases short : g.Edge X Y ≤ 2*P.u
  · have := l.2.2.2
    have := r.2.2.2
    omega
  have aa := l.1 (by omega)
  have bb := r.1 (by omega)
  have s3 : g.angle X < 3*P.u := by have := l.2.1;have := r.2.1;omega
  have := l.2.2.1 (by omega)
  have := r.2.2.1 (by omega)
  omega

theorem Twin.slow (p : Twin g X Y) (c : Extra P) (w : g.Edge X Y ≤ 4*P.u) :
    g.angle X < 3*P.u ∧
    (2*P.u < g.angle X → g.angle Y + g.angle X ≤ 10*P.u) ∧
    (P.u ≤ g.angle X → g.angle Y ≤ 8*P.u) ∧ g.angle Y < 9*P.u := by
  rcases p.center c with b|b
  · exact b.slow c w
  have := P.pos; omega
end Motion
end Ridge
