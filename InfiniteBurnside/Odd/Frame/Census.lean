import InfiniteBurnside.Odd.Frame.RidgeChange

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

variable {t v : Int} {n : Nat}

/-- At most n orbits have angle above t. Repetition and extra names
are harmless. -/
def Cap (g : Motion P) (t : Int) (n : Nat) : Prop :=
  ∃ xs : List α, xs.length ≤ n ∧ ∀ Y, t < g.angle Y → ∃ Z ∈ xs, g.Rel Y Z

/-- At most n observers measure above t on an edge. -/
def Book (g : Motion P) (X : α) (t : Int) (n : Nat) : Prop :=
  ∃ xs : List α, xs.length ≤ n ∧ ∀ Y, t < g.Edge X Y → Y ∈ xs

theorem rel_refl (g : Motion P) (Y : α) : g.Rel Y Y := ⟨0,g.zero _⟩
theorem Cap.weak (b : g.Cap t n) {m : Nat} (l : n ≤ m) : g.Cap t m := by
  obtain ⟨w,h,r⟩ := b; exact ⟨w,Nat.le_trans h l,r⟩

theorem Cap.empty (k : g.Cap t 0) (Y : α) : g.angle Y ≤ t := by
  obtain ⟨xs,b,h⟩ := k
  apply Int.le_of_not_gt
  intro e
  obtain ⟨z,j,_⟩ := h Y e
  have := List.length_pos_of_mem j
  omega

theorem Cap.nil (h : ∀ Y, g.angle Y ≤ t) : g.Cap t 0 := by
  exact ⟨[],Nat.le_refl _,fun Y b => False.elim ((Int.not_lt_of_ge (h Y)) b)⟩

theorem Cap.one (Y : α) (h : ∀ V, t < g.angle V → g.Rel Y V) : g.Cap t 1 :=
  ⟨[Y],by simp,fun V k => ⟨Y,List.mem_singleton.mpr rfl,(h V k).symm⟩⟩

theorem Cap.two (Y Z : α) (h : ∀ V, t < g.angle V → g.Rel Y V ∨ g.Rel Z V) :
    g.Cap t 2 := by
  refine ⟨[Y,Z],by simp,fun V k => ?_⟩
  rcases h V k with e|e
  · exact ⟨Y,by simp,e.symm⟩
  exact ⟨Z,by simp,e.symm⟩

theorem Book.cap (b : g.Book X t n) (l : g.angle X ≤ t)
    (w : P.H ≤ t) (a : 4*P.u < g.angle X) : g.Cap t n := by
  obtain ⟨xs,h,r⟩ := b
  refine ⟨xs,h,fun Y k => ?_⟩
  have ne : ¬g.Rel X Y := fun j => by rw [j.angle_eq] at l;omega
  obtain ⟨Z,i,e⟩ := direct (Int.lt_of_le_of_lt w k) ne a
  exact ⟨Z,r _ (e.symm ▸ k),i⟩

theorem cap_finite (g : Motion P) (w : P.H ≤ t) : ∃ n, g.Cap t n := by
  by_cases big : ∃ X, t < g.angle X
  · obtain ⟨X,r⟩ := big
    obtain ⟨xs,h⟩ := P.finite X (g.f 1 X)
    refine ⟨xs.length+1,X::xs,by simp,fun Y k => ?_⟩
    by_cases e : g.Rel X Y
    · exact ⟨X,List.mem_cons_self,e.symm⟩
    have := P.pos;have := P.room
    obtain ⟨Z,m,s⟩ := direct (Int.lt_of_le_of_lt w k) e (by omega)
    exact ⟨Z,List.mem_cons_of_mem _ (h Z (show P.H < g.Edge X Z by omega)),m⟩
  exact ⟨0,Cap.nil fun Y => Int.le_of_not_gt fun e => big ⟨Y,e⟩⟩

/-- Map orbit names to unique edge observers. Unused names can be sent
to the pivot, which never sees its own edge. -/
theorem flags (g : Motion P) (X : α) (a : 4*P.u < g.angle X) :
    ∃ r : α → α, ∀ Z Y, P.H < g.Edge X Y → g.Rel Y Z → r Z = Y := by
  apply (@Classical.skolem α (fun _ => α) (fun Z T => ∀ Y, P.H < g.Edge X Y → g.Rel Y Z → T = Y)).mp
  intro Z
  by_cases e : ∃ T, P.H < g.Edge X T ∧ g.Rel T Z
  · obtain ⟨T,h,r⟩ := e
    exact ⟨T,fun Y k q => edge_unique a h k (r.trans q.symm)⟩
  exact ⟨X,fun Y k q => (e ⟨Y,k,q⟩).elim⟩

theorem Cap.bookAway (b : g.Cap t n) (w : P.H ≤ t) (a : 4*P.u < g.angle X) :
    g.Book X t n := by
  obtain ⟨xs,l,h⟩ := b
  obtain ⟨r,j⟩ := flags g X a
  refine ⟨xs.map r,by rwa [List.length_map],fun Y k => ?_⟩
  have e := Int.lt_of_le_of_lt w k
  obtain ⟨Z,m,q⟩ := h Y (by rwa [edge_angle a e])
  exact List.mem_map.mpr ⟨Z,m,j _ _ e q⟩

open Classical in
theorem Cap.book (b : g.Cap t (n+1)) (w : P.H ≤ t) (a : t < g.angle X) :
    g.Book X t n := by
  have := P.pos;have := P.room
  have j : 4*P.u < g.angle X := by omega
  obtain ⟨xs,l,h⟩ := b
  obtain ⟨T,d,c⟩ := h _ a
  obtain ⟨r,u⟩ := flags g X j
  refine ⟨(xs.erase T).map r,by
    have := List.length_erase_of_mem d
    rw [List.length_map];omega,fun Y k => ?_⟩
  have e := Int.lt_of_le_of_lt w k
  obtain ⟨Z,m,q⟩ := h Y (by rwa [edge_angle j e])
  have ne : Z ≠ T := by rintro rfl;exact edge_apart j e (c.trans q.symm)
  exact List.mem_map.mpr ⟨Z,(List.mem_erase_of_ne ne).mpr m,u _ _ e q⟩

open Classical in
theorem Book.skip (b : g.Book X t (n+1)) (y : t < g.Edge X Y) (l : g.Edge X Y ≤ v) :
    g.Book X v n := by
  obtain ⟨xs,i,j⟩ := b
  have m := j Y y
  refine ⟨xs.erase Y,by have := List.length_erase_of_mem m;omega,fun Z k => ?_⟩
  exact (List.mem_erase_of_ne (show Z ≠ Y by rintro rfl;omega)).mpr (j _ (by omega))

theorem Change.book (p : Change g f X) (b : g.Book X t n) : f.Book X t n := by
  obtain ⟨r,_,sur,move⟩ := p.move
  obtain ⟨xs,l,h⟩ := b
  refine ⟨xs.map r,by rwa [List.length_map],fun Z k => ?_⟩
  obtain ⟨Y,rfl⟩ := sur Z
  exact List.mem_map.mpr ⟨Y,h _ (by rwa [←move]),rfl⟩

end Motion
end Ridge
