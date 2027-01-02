import InfiniteBurnside.Odd.Long.LongMiddle
import InfiniteBurnside.Odd.Long.Boundary95

/-! C1. Pick a longest letter period among the 30-lap witnesses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
namespace Paths.Scene.Measure
open Pin
open Tight (dst)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b u z c c' : Point C} {X Y Z : Observer C}
    {K : Policy C} {h : Int} {L : Line O} {k v m i j : Nat} {P D U : List A} {w : Int → A} {s : Int}
    {f g t : Mounted C (C.pt a.1) (C.pt b.1)}

def Peak97 (R : Ranks O) (w : Int → A) (U : List A) : Prop :=
  ∀ V, R.Cur V → ∀ t, seg w t (30*V.length) = wpow V 30 → V.length ≤ U.length

theorem witness97 (q : ¬ Short R w k) :
    ∃ U t, R.Cur U ∧ seg w t (k*U.length) = wpow U k := by
  apply Classical.byContradiction
  exact fun bad => q fun V hv i e => bad ⟨V,i,hv,e⟩

theorem choose97 (L : Late R w v) (q : ¬ Short R w 30) :
    ∃ U k s, LongRun R w v U k s ∧ 30 ≤ k ∧ Peak97 R w U := by
  obtain ⟨V,t,cur,pow⟩ := witness97 q
  let Q := fun r => ∃ A₁ i, R.Cur A₁ ∧ seg w i (30*A₁.length) = wpow A₁ 30 ∧ A₁.length = r
  have bound : ∀ r, Q r → r ≤ v := by
    rintro _ ⟨U,s,c,e,rfl⟩
    have := fitsTurn L c (by decide : 2 ≤ 30) e
    omega
  obtain ⟨_,⟨U,i,cu,e,rfl⟩,best⟩ := bounded_peak Q bound (k:=V.length) ⟨V,t,cur,pow,rfl⟩
  obtain ⟨k,_,s,_,T,h,_⟩ := exists_long L cu (by decide : 25 ≤ 30) e
  exact ⟨U,k,s,T,by omega,fun V hv j z => best _ ⟨V,j,hv,z,rfl⟩⟩

variable [Ungapped O] [Narrow O]

/-- Both remaining alternatives from A. The intermediate points in
the last alternative are the actual endpoints of a visible turn. -/
structure Test97 (K : Policy C) (h : Int) (a b u z c c' : Point C) (X Z : Observer C) : Prop where
  left : Screen97 K h X a b u c
  right : Screen97 K h Z b a z c'
  middle : c = c' ∨ ∃ Y, (views111 K).Points h a b X Y Z c c'

theorem Test97.flip (Q : Test97 K h a b u z c c' X Z) : Test97 K h b a z u c' c Z X := by
  refine ⟨Q.right,Q.left,?_⟩
  rcases Q.middle with e|⟨Y,p⟩
  · exact .inl e.symm
  · exact .inr ⟨Y,p.flip⟩

namespace Joint97
variable {l : Rail97 a b u k} {r : Rail97 b a z k}

theorem meet (J : Joint97 l r) (H : Range97 K h) (E : Test97 K h a b u z c c' X Z)
    (cut : (30 ≤ k ∧ ¬ l.g.B.front (k-5) (C.pt c.1)) ∨ ¬ l.g.B.front 11 (C.pt c.1)) :
    ∃ Y, (views111 K).Points h a b X Y Z c c' := by
  apply E.middle.resolve_left
  intro e
  have h := J.cross H cut
  rw [e] at h
  exact E.right.not_all H r.side h

/-- The same argument localizes the final 33-lap mark, not just the
initial 15-lap witness. Its position is not assumed to be unchanged. -/
theorem within97 (J : Joint97 l r) (t : Mounted C (C.pt a.1) (C.pt b.1))
    (lo : l.g.B.st < t.B.st) (hi : r.g.B.st < t.flip.B.st) (len : 30 ≤ t.B.k) :
    ∃ p, seg l.w p (30*t.B.L.V.length) = wpow t.B.L.V 30 := by
  apply l.inside t len
  · have := l.starts.2; omega
  · change r.g.B.st < t.B.flip.st at hi
    rw [Tile.flip_st] at hi
    have := t.B.total
    have tl := congrArg List.length l.base
    rw [List.length_append,List.length_append,length_seg] at tl
    have := r.starts.2
    have := J.tail
    omega

theorem large (J : Joint97 l r) (H : Range97 K h) (E : Test97 K h a b u z c c' X Z)
    (big : 30 ≤ k) (peak : Peak97 R l.w l.U) : False := by
  have wl : Window95 K h l.P l.w l.v l.D l.U k l.s 6 1 l.f l.g :=
    ⟨H,l.run,l.base,by decide,by decide,l.first,l.second⟩
  have wr : Window95 K h r.P r.w r.v r.D r.U k r.s 6 1 r.f r.g :=
    ⟨H,r.run,r.base,by decide,by decide,r.first,r.second⟩
  have cut := wl.cut30 l.side E.left big
  have cut' := wr.cut30 r.side E.right big
  have miss := E.left.not_all H l.side
  have miss' := E.right.not_all H r.side
  obtain ⟨Y,Q⟩ := J.meet H E (.inl ⟨big,cut⟩)
  have ne := J.distinct_mid H Q cut'
  have ne' := J.flip.distinct_mid H Q.flip cut
  have left := J.exact_sight H Q miss' ne E.left
  have right := J.flip.exact_sight H Q.flip miss ne' E.right
  have := H.top
  have := H.six
  have := H.half
  obtain ⟨t,ty,tk⟩ := (Points.middle_run_two (k:=33) Q H.fit (by omega) (by omega) left right).tile
  have lo := (J.beyond H Q miss' ne t ty (by omega)).1
  have hi := (J.flip.beyond H Q.flip miss ne' t.flip ty (by change 6 ≤ t.B.k;omega)).1
  have len := J.longer H Q miss' ne cut t ty (by omega)
  obtain ⟨p,hp⟩ := J.within97 t lo hi (by omega)
  have bound := peak _ (t.way.cur t.X.2) p hp
  rw [l.second.period] at len
  rw [t.B.L.length_V] at bound
  omega

end Joint97
end Paths.Scene.Measure
