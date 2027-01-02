import InfiniteBurnside.Odd.Frame.Census

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

variable {n : Nat} {F : Motion P → Prop}

def Stable (F : Motion P → Prop) : Prop :=
  ∀ g, F g → ∀ X, P.H < g.angle X → ∃ f, F f ∧ Change g f X

def Clear (g : Motion P) : Prop :=
  ∀ Y, P.H < g.angle Y → P.H + P.u < g.angle Y

/-- Preserve any two marked heavy angles, including whether they
belong to different orbits. -/
def Retains (g f : Motion P) : Prop :=
  ∀ Y Z, P.H+P.u < g.angle Y → P.H+P.u < g.angle Z →
    ∃ U V, f.angle U = g.angle Y ∧ f.angle V = g.angle Z ∧ (f.Rel U V → g.Rel Y Z)

theorem Retains.trans {h : Motion P} (b : g.Retains f) (d : f.Retains h) : g.Retains h := by
  intro Y Z y z
  obtain ⟨U,V,u,v,k⟩ := b Y Z y z
  obtain ⟨W,T,w,t,m⟩ := d U V (by omega) (by omega)
  exact ⟨W,T,w.trans u,t.trans v,fun r => k (m r)⟩

theorem Change.light (r : Change g f X) (l : g.angle X ≤ P.H+P.u) : g.Retains f := by
  have := P.pos;have := P.room;have := r.high;have := r.cost
  have a : 4*P.u < g.angle X := by omega
  have b : 4*P.u < f.angle X := by omega
  obtain ⟨m,i,_,j⟩ := r.move
  intro Y Z y z
  obtain ⟨U,u,h⟩ := direct (show P.H < g.angle Y by omega)
    (show ¬g.Rel X Y from fun k => by have := k.angle_eq;omega) a
  obtain ⟨V,v,k⟩ := direct (show P.H < g.angle Z by omega)
    (show ¬g.Rel X Z from fun k => by have := k.angle_eq;omega) a
  have p : P.H < f.Edge X (m U) := by rw [j];omega
  have q : P.H < f.Edge X (m V) := by rw [j];omega
  exact ⟨m U,m V,by rw [edge_angle b p,j,h],by rw [edge_angle b q,j,k],
    fun d => u.trans (by rw [i _ _ (edge_unique b p q d)];exact v.symm)⟩

theorem clear_aux (st : Stable F) (n : Nat) (m : Nat) (fg : F g)
    (k : g.Cap (P.H+P.u) n) (b : g.Cap P.H m) :
    ∃ f, F f ∧ f.Cap P.H n ∧ f.Clear ∧ g.Retains f := by
  induction m generalizing g with
  | zero =>
    exact ⟨g,fg,b.weak (by omega),fun Y h => by have := b.empty Y;omega,
      fun Y Z _ _ => ⟨Y,Z,rfl,rfl,id⟩⟩
  | succ m ih =>
    by_cases d : g.Clear
    · refine ⟨g,fg,?_,d,fun Y Z _ _ => ⟨Y,Z,rfl,rfl,id⟩⟩
      obtain ⟨xs,l,h⟩ := k
      exact ⟨xs,l,fun Y p => h Y (d Y p)⟩
    obtain ⟨Y,y,l⟩ : ∃ Y, P.H < g.angle Y ∧ g.angle Y ≤ P.H+P.u := by
      apply Classical.byContradiction;intro e
      exact d fun Y h => Int.lt_of_not_ge fun r => e ⟨Y,h,r⟩
    obtain ⟨f,p,r⟩ := st g fg Y y
    have := P.pos;have := P.room;have := r.cost;have := r.low
    have a : 4*P.u < f.angle Y := by omega
    have t := (r.book (b.book (Int.le_refl _) y)).cap (by omega) (Int.le_refl _) a
    have h := (r.book (k.bookAway (by omega) (show 4*P.u < g.angle Y by omega))).cap
      (by omega) (by omega) a
    obtain ⟨j,jf,jc,jl,tj⟩ := ih p h t
    exact ⟨j,jf,jc,jl,(r.light l).trans tj⟩

theorem Stable.clear (st : Stable F) (fg : F g) (k : g.Cap (P.H+P.u) n) :
    ∃ f, F f ∧ f.Cap P.H n ∧ f.Clear ∧ g.Retains f := by
  obtain ⟨m,b⟩ := cap_finite g (Int.le_refl P.H)
  exact clear_aux st n m fg k b

theorem Book.bound (b : g.Book X P.H 0) : g.Limit X P.H := by
  obtain ⟨xs,l,h⟩ := b
  intro Y
  apply Int.le_of_not_gt
  intro e
  have := List.length_pos_of_mem (h Y e)
  omega

theorem Limit.book (l : g.Limit X P.H) : g.Book X P.H 0 :=
  ⟨[],Nat.le_refl _,fun Y d => (Int.not_lt_of_ge (l Y) d).elim⟩

end Motion
end Ridge
