import InfiniteBurnside.Odd.Frame.FiniteFlip

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}
namespace Scene.Measure
variable {u v t : G} {i j h : Nat} {r : Int}
variable {i' j' : Nat} {A₀ B₀ E₀ F₀ : α}

theorem Track.room {N : Nat} (hN : O.d + O.d ≤ N) (e : ℓ.p = m.p) (dm : ℓ.Differ m)
    (c : R.Cur ℓ.V) (c' : R.Cur m.V)
    (s : Track ℓ p N a b i j) (t : Track m q N a b i' j')
    (before : i ≤ i' + O.e*m.p) : i+O.d*ℓ.p ≤ i' := by
  have big := Nat.mul_le_mul_right ℓ.p hN
  rw [Nat.add_mul] at big
  have sE : O.e*ℓ.p = O.e*m.p := by rw [e]
  have sD : O.d*ℓ.p = O.d*m.p := by rw [e]
  have sN : N*ℓ.p = N*m.p := by rw [e]
  have dm1 : O.d*ℓ.p = O.e*ℓ.p+ℓ.p := Nat.succ_mul _ _
  obtain ⟨u,r,x⟩ := s.str
  obtain ⟨v,l,y⟩ := t.str
  by_cases k : i' ≤ i
  · exact ((x.mono (show O.d ≤ N by omega)).uncovered dm c c' y (by omega) (by omega)).elim
  apply Nat.le_of_not_gt;intro h
  exact (y.mono (show O.d ≤ N by omega)).uncovered dm.symm c' c x (by omega) (by omega)

theorem Track.after {N : Nat} (hN : O.d ≤ N) (s : Track ℓ p N a b i j)
    (t : Track m q N a b i' j') (gap : i+O.d*ℓ.p ≤ i') :
    Line.Shows ℓ.back m q N b := by
  obtain ⟨_,r,x⟩ := s.str
  obtain ⟨_,l,y⟩ := t.str
  exact (x.mono (show O.d ≤ N by omega)).afterMark y (by omega)

/-- In the shorter diagonal, the last `e + top` laps of the target-side
line start before the first `e + top` laps of the source-side line. Each
line reads the opposite endpoint at the price of the other line. -/
theorem shorter_diagonal (K : Policy C) (h : Framed O)
    (lx : C.line X) (lz : C.line Z) (xz : X ≠ Z)
    (wx : C.Way X ℓ) (wz : C.Way Z m) (sz : ℓ.p = m.p)
    (na : ¬C.line A₀) (nb : ¬C.line B₀)
    (x : Track ℓ p (O.e+K.top) (C.pt A₀) (C.pt B₀) i j)
    (z : Track m q (O.e+K.top) (C.pt A₀) (C.pt B₀) i' j')
    (short : len O (C.pt A₀) (C.pt B₀) ≤ i' + (O.e+(O.e+K.top))*m.p + j) :
    K.grid X Z = K.grid X B₀ ∧ K.grid Z X = K.grid Z A₀ := by
  have dm := ways_diff wx wz lx lz xz
  have c := wx.cur lx
  have c' := wz.cur lz
  have l₀ := K.low_ge
  have t₀ := K.top_ge
  have e₀ := O.e_pos
  have de : O.d = O.e+1 := rfl
  have sN : (O.e+K.top)*ℓ.p = (O.e+K.top)*m.p := by rw [sz]
  have sD : O.d*ℓ.p = O.d*m.p := by rw [sz]
  rw [Nat.add_mul O.e (O.e+K.top)] at short
  have gap := x.room (by omega) sz dm c c' z (by have := x.len_eq;omega)
  have opp : j'+O.d*m.rev.p ≤ j := by
    rw [Line.rev_p];have := x.len_eq;have := z.len_eq
    omega
  exact ⟨freeze_near K h lx lz xz nb wx wz (by omega) (x.after (by omega) z gap),
    freeze_near K h lz lx xz.symm na wz.rev wx.rev (by rw [Line.rev_p,Line.rev_p];omega)
      (z.rev.after (by omega) x.rev opp)⟩

/-- A full display and a translate with the same offsets force
the endpoint prices in one of the two orders. -/
theorem track_compare (K : Policy C) (h : Framed O)
    (lx : C.line X) (lz : C.line Z) (xz : X ≠ Z)
    (wx : C.Way X ℓ) (wz : C.Way Z m) (sz : ℓ.p = m.p)
    (na : ¬C.line A₀) (nb : ¬C.line B₀) (ne : ¬C.line E₀) (nf : ¬C.line F₀)
    (x : Track ℓ p (O.e+(O.e+K.top)) (C.pt A₀) (C.pt B₀) i j)
    (z : Track m q (O.e+(O.e+K.top)) (C.pt E₀) (C.pt F₀) i j)
    (xa : ¬OneOn C X (C.pt A₀) (C.pt E₀)) (xb : ¬OneOn C X (C.pt B₀) (C.pt F₀))
    (za : ¬OneOn C Z (C.pt E₀) (C.pt A₀)) (zb : ¬OneOn C Z (C.pt F₀) (C.pt B₀)) :
    (K.grid X Z = K.grid X B₀ ∧ K.grid Z X = K.grid Z E₀) ∨
    (K.grid Z X = K.grid Z F₀ ∧ K.grid X Z = K.grid X A₀) := by
  have d0 := O.d_pos
  have ht : O.d ≤ K.top := by have := K.low_ge; have := K.top_ge; have := O.d_pos; omega
  have sN : (O.e+(O.e+K.top))*ℓ.p = (O.e+(O.e+K.top))*m.p := by rw [sz]
  have sum := x.parallelogram ht h wx xa xb
  have := x.len_eq;have := z.len_eq
  by_cases small : len O (C.pt E₀) (C.pt B₀) ≤ i+(O.e+(O.e+K.top))*m.p+j
  · obtain ⟨_,a⟩ := x.trim (k:=O.e+K.top) h wx (by omega) xa
    obtain ⟨_,b⟩ := z.trimEnd (k:=O.e+K.top) h wz (by omega) zb
    exact .inl (shorter_diagonal K h lx lz xz wx wz sz ne nb a b small)
  obtain ⟨_,a⟩ := z.trim (k:=O.e+K.top) h wz (by omega) za
  obtain ⟨_,b⟩ := x.trimEnd (k:=O.e+K.top) h wx (by omega) xb
  exact .inr (shorter_diagonal K h lz lx xz.symm wz wx sz.symm na nf a b (by omega))

end Scene.Measure
end Paths
