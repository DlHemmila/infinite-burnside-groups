import InfiniteBurnside.Odd.Frame.Ridge

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}

open Classical in
theorem listCap {s t : List α} (n : s.Nodup) (m : ∀ Y, Y ∈ s → Y ∈ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons y s ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp n
    have e := List.length_erase_of_mem (m y List.mem_cons_self)
    have k := ih (t := t.erase y) d fun z hz =>
      (List.mem_erase_of_ne (by rintro rfl;exact no hz)).mpr (m z (List.mem_cons_of_mem _ hz))
    have := List.length_pos_of_mem (m y List.mem_cons_self)
    simp only [List.length_cons]
    omega

theorem no_stream (s : List α) (v : Nat → α)
    (i : ∀ a b, v a = v b → a = b) (m : ∀ j, v j ∈ s) : False := by
  have nod : ((List.range (s.length+1)).map v).Nodup :=
    List.Pairwise.map _ (fun a b ne h => ne (i a b h)) List.nodup_range
  have c := listCap (t:=s) nod (by
    intro a h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact m j)
  simp only [List.length_map,List.length_range] at c
  omega
end Ridge

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

def rev (g : Motion P) : Motion P where
  f i := g.f (-i)
  add i j x := by rw [g.add,show -(i+j) = -i + -j by omega]
  zero x := g.zero x
  dist i := g.dist (-i)
theorem rev_angle (g : Motion P) (X : α) : g.rev.angle X = g.angle X := by
  unfold angle rev
  simp only [Int.neg_neg]
  exact P.sym _ _ _

theorem next_ne (h : 4*P.u < g.angle X) : X ≠ g.f 1 X ∧ X ≠ g.f (-1) X := by
  have := P.pos
  unfold angle at h
  have a := Space.ne (P:=P) (x:=X) (y:=g.f (-1) X) (z:=g.f 1 X) (by omega)
  exact ⟨a.2.1,a.1⟩

theorem straight (h : 4*P.u < g.angle X) (k : 0 < i) :
    X ≠ g.f i X ∧ P.D X (g.f 1 X) (g.f i X) = 0 := by
  have nx := next_ne h
  suffices ∀ m : Nat, X ≠ g.f (↑m+1) X ∧ P.D X (g.f 1 X) (g.f (↑m+1) X) = 0 by
    have e := this (i-1).toNat
    rwa [show ↑(i-1).toNat + (1:Int) = i by omega] at e
  intro m
  induction m with
  | zero => simpa using And.intro nx.1 (P.diag X (g.f 1 X))
  | succ m ih =>
    have w := Space.extL ih.2 nx.1 ih.1 (g.f (-1) X)
    change g.angle X = _ at w
    have hi := h
    rw [w, ←g.dist 1, g.add,g.add,show 1+(-1:Int) = 0 by omega,
        g.zero, show 1 + (↑m + (1:Int)) = ↑(m+1 : Nat)+1 by omega] at hi
    have ne : X ≠ g.f (↑(m+1 : Nat)+1) X := by
      intro e
      rw [←e,P.diag] at hi
      have := P.pos
      omega
    exact ⟨ne, P.pin _ _ _ hi⟩

theorem distinct (h : 4*P.u < g.angle X) (eq : g.f i X = g.f j X) : i = j := by
  suffices ∀ a b, g.f a X = g.f b X → b ≤ a by
    exact Int.le_antisymm (this _ _ eq.symm) (this _ _ eq)
  intro a b e
  by_cases q : a < b
  · have t := congrArg (g.f (-a)) e
    rw [g.cancel,g.add] at t
    exact ((straight h (show 0 < -a+b by omega)).1 t).elim
  omega

theorem one_side (h : 4*P.u < g.angle X) (k : i < 0) :
    X ≠ g.f i X ∧ P.D X (g.f (-1) X) (g.f i X) = 0 := by
  have e := straight (g:=g.rev) (X:=X) (by rw [g.rev_angle];exact h) (show 0 < -i by omega)
  simpa only [rev,Int.neg_neg] using e

end Motion
end Ridge
