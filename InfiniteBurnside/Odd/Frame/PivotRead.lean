import InfiniteBurnside.Odd.Frame.Arrival

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

theorem depart (h : P.H < g.angle Y) (ne : ¬ g.Rel X Y) :
    ∃ i : Int, 0 ≤ i ∧ g.R Y X i = 0 := by
  have e : ¬ g.rev.Rel X Y := by rintro ⟨i,h⟩;exact ne ⟨-i,h⟩
  obtain ⟨i,k,l⟩ := arrive (by rwa [rev_angle] : P.H < g.rev.angle Y) e
  exact ⟨-i,by omega,l⟩

theorem remote (h : P.H < g.angle Y) (ne : ¬ g.Rel X Y) :
    ∃ i j, i < 0 ∧ 0 < j ∧ g.L Y X i = 0 ∧ g.R Y X j = 0 := by
  have e (k : Int) : ¬ g.Rel (g.f k X) Y := by
    intro a
    exact ne (Rel.trans ⟨k,rfl⟩ a)
  obtain ⟨i,a,b⟩ := arrive h (e (-1))
  obtain ⟨j,c,d⟩ := depart h (e 1)
  unfold L at b; unfold R at d
  rw [g.add] at b d
  exact ⟨i+(-1),j+1,by omega,by omega,b,d⟩

theorem one_end (h : P.H < g.angle Y) (ne : ¬ g.Rel X Y) (ax : 4*P.u < g.angle X) :
    P.D Y (g.f (-1) Y) X = 0 ∨ P.D Y (g.f 1 Y) X = 0 := by
  obtain ⟨i,j,hi,hj,l,r⟩ := remote h ne
  have := P.pos;have := P.room
  have hx := next_ne ax
  have hy := next_ne (show 4*P.u < g.angle Y by omega)
  have n (k : Int) : Y ≠ g.f k X := fun e => ne ⟨k,e.symm⟩
  have hi' := one_side ax hi
  have hj' := straight ax hj
  have a : P.H < P.D Y (g.f i X) (g.f j X) := by
    rw [← Space.extR l hy.2 (n i),←Space.extL r hy.1 (n j)]
    exact h
  have b : 4*P.u < P.D X (g.f i X) (g.f j X) := by
    rw [←Space.extR hi'.2 hx.2 hi'.1,←Space.extL hj'.2 hx.1 hj'.1]
    exact ax
  have n0 : Y ≠ X := by rintro rfl;exact ne ⟨0,g.zero _⟩
  rcases Space.two a b n0 with t|t
  · right
    rw [Space.extR r hy.1 (n j),P.sym];exact t.1
  left
  rw [Space.extR l hy.2 (n i),P.sym];exact t.1

theorem changeover {Q : Int → Prop} (i j : Int) (ij : i ≤ j) (a : Q i) (b : ¬Q j) :
    ∃ k, Q (k-1) ∧ ¬Q k := by
  by_cases e : Q (j-1)
  · exact ⟨j,e,b⟩
  have : i ≠ j := by rintro rfl;exact b a
  exact changeover i (j-1) (by omega) a e
termination_by (j-i).toNat
decreasing_by omega

theorem mouth (h : P.H < g.angle Y) (ne : ¬ g.Rel X Y) :
    ∃ V, g.Rel Y V ∧ g.L V X (-1) = 0 ∧ g.L V X 0 ≠ 0 := by
  have := P.pos;have := P.room
  obtain ⟨i,j,hi,hj,l,r⟩ := remote h ne
  have := through ne j
  obtain ⟨k,t,b⟩ := changeover (Q:=fun k => g.L Y X k = 0) i j (by omega) l (by omega)
  refine ⟨g.f (-k) Y,⟨_,rfl⟩,?_,?_⟩
  · unfold L at *
    rw [←g.dist k,g.add,g.add,g.add,g.add,show k + -k = 0 by omega,
        show k+ -1 + -k = -1 by omega,show k+ -1=k-1 by omega,g.zero]
    exact t
  unfold L at *
  rw [←g.dist k,g.add,g.add,g.add,g.add,show k + -k = 0 by omega,
        show k+ -1 + -k = -1 by omega,Int.add_zero,g.zero]
  exact b

theorem direct (h : P.H < g.angle Y) (ne : ¬ g.Rel X Y) (ax : 4*P.u < g.angle X) :
    ∃ Z, g.Rel Y Z ∧ g.Edge X Z = g.angle Y := by
  obtain ⟨V,e,t,b⟩ := mouth h ne
  have dis : ¬g.Rel X V := fun k => ne (k.trans e.symm)
  have n (i : Int) : V ≠ g.f i X := fun eq => dis ⟨i,eq.symm⟩
  have := P.pos;have := P.room
  have a : P.H < g.angle V := by rwa [←e.angle_eq]
  have nv := next_ne (show 4*P.u < g.angle V by omega)
  have z := one_end a dis ax
  unfold L at t b;rw [g.zero] at b
  have q := z.resolve_left b
  refine ⟨g.f 1 V,e.trans ⟨1,rfl⟩,?_⟩
  rw [e.angle_eq]
  unfold Edge
  have d := g.dist 1 V (g.f (-1) X) X
  rw [g.add,show 1+(-1:Int)=0 by omega,g.zero] at d
  rw [d,←Space.extR t nv.2 (n _),←Space.extL q nv.1 (by simpa only [g.zero] using n 0)]
  rfl

end Motion
end Ridge
