import InfiniteBurnside.Odd.Frame.Row

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths.Scene.Policy
open Tight
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] {r₀ : Raw R} {d : 6 ≤ O.d}

variable {a z c : G} {B D : List A} {X : Obj R} {l : Line O} {q : Int}
    {w : Int → A} {v m : Nat}
local notation "C₀" => allScene r₀
local notation "K" => safePolicy (allScene r₀) d

theorem startsAfter (L : Late R w v) (lx : IsLine X) (way : (C₀).Way X l)
    {N : Nat} (hN : N = O.d + (K).top) (st : Str O a z l q N B)
    (az : Rch O a D w z (5*v)) (ac : Rch O a D w c (5*v))
    (ne : (K).grid X (.point c) ≠ (K).grid X (.point z)) :
    D.length < B.length := by
  have big : O.d*l.p ≤ N*l.p := Nat.mul_le_mul_right _ (by omega)
  apply Nat.lt_of_not_le
  intro h
  have endAt : B.length + N*l.p < D.length + v := by
    apply Nat.lt_of_not_le
    intro hc
    have h1 := st.letters az (x:=0) (l:=v) (by omega) (by omega) (by omega) (by omega)
    apply L.not_on (way.cur lx) 0 _
    rw [Int.zero_mul]
    exact h1
  obtain ⟨T,f⟩ := (st.mono (show O.d ≤ N by omega)).word
  obtain ⟨T',f'⟩ := az
  have eq : (B ++ wpow l.V O.d) ++ T = (D ++ seg w 0 (5*v)) ++ T' := by
    rw [List.append_assoc,List.append_assoc,←f,f']
  obtain ⟨M,hM,_⟩ := prefix_cut eq (by
    rw [List.length_append,List.length_append,length_wpow,l.length_V,length_seg];omega)
  rw [List.append_assoc] at hM
  apply ne
  refine five (C:=allScene r₀) (X:=X) (Y:=.point c) (Z:=.point z)
    d (allScene_full r₀) (fun t => ⟨_,act_moves r₀ t⟩) lx L.lap L.later L.occurs way
    (fun e => by subst X;exact lx) (fun e => by subst X;exact lx)
    (.inl ⟨fun e => e,rfl⟩) (.inl ⟨fun e => e,rfl⟩) (a*S.ev D) ?_ ?_
  · exact ⟨0,fun _ _ => five_of st.phase st.src h L hM.symm ac⟩
  · exact ⟨0,fun _ _ => five_of st.phase st.src h L hM.symm ⟨T',f'⟩⟩

/-- A displaced observer cannot finish before the penultimate seam.
Otherwise both targets share a translated copy that freezes it. -/
theorem endsAfter (L : Late R w v) (lx : IsLine X) (way : (C₀).Way X l)
    {N : Nat} (hN : N = O.d + (K).top) (st : Str O a z l q N B) (low : D.length < B.length)
    (az : Rch O a D w z (m*v+v)) (ac : Rch O a D w c (m*v+v))
    (ne : (K).grid X (.point c) ≠ (K).grid X (.point z)) :
    D.length + m*v < B.length + N*l.p := by
  have big : O.d*l.p ≤ N*l.p := Nat.mul_le_mul_right _ (by omega)
  apply Nat.lt_of_not_le
  intro early
  obtain ⟨i,len⟩ : ∃ i, B.length = D.length+i := ⟨B.length-D.length,by omega⟩
  have p := st.power az len (by omega)
  have sh := L.power_short (way.cur lx) (by have := O.e_pos; have : O.d = O.e+1 := rfl; omega) st.phase p
  have first := p.symm.trans (Vis.seg_power l st.phase N)
  have second : seg w ((i+v:Nat):Int) (N*l.V.length) = wpow l.V N := by
    have per := seg_per L.per i 1 (N*l.p)
    rw [Int.one_mul] at per
    rw [l.length_V,Int.natCast_add,per];exact first
  obtain ⟨M,r⟩ := az
  have ref : O.pref (a⁻¹*z) = D ++ (seg w 0 ((m+1)*v) ++ S.winv (S.winv M)) := by
    rw [Nat.add_mul,Nat.one_mul,S.winv_winv];exact r
  obtain ⟨Z,n',e,Q,T,lz,wz,vn,lenQ,_,ph,word,src⟩ :=
    nameBlock (allScene_full r₀) (by omega) (way.cur lx) second (j:=m*v+v-(i+v+N*l.V.length))
      (by rw [l.length_V,Nat.add_mul m 1 v,Nat.one_mul];omega) ref
  have sz : n'.p = l.p := by rw [← n'.length_V,vn,l.length_V]
  have szN : N*n'.p = N*l.p := by rw [sz]
  have szd : O.d*n'.p = O.d*l.p := by rw [sz]
  have block : Str O a z n' e N Q := ⟨ph,⟨T,word⟩,src⟩
  have diff : X ≠ Z := by
    rintro rfl
    have bp := st.prefix_eq ⟨M,r⟩ len (by omega) (w:=w) (y:=m*v+v)
    have qp : Q = B ++ seg w i v := by
      rw [block.prefix_eq (w:=w) (y:=m*v+v) ⟨M,r⟩ lenQ (by omega),bp,seg_add,Int.zero_add,List.append_assoc]
    obtain ⟨_,e1⟩ := (st.mono (show O.d ≤ N by omega)).word
    obtain ⟨_,e2⟩ := (block.mono (show O.d ≤ N by omega)).word
    rw [qp,vn] at e2
    rw [qp] at src
    apply copy_off L lx way wz vn st.phase ph e1 e2 st.src src (x:=i) (l:=v+O.d*l.p)
      _ (by have := O.two_le l.p; omega)
    rw [seg_add,← show ((i+v:Nat):Int) = (i:Int)+v by omega]
    have u := takePower second (by omega : O.d ≤ N)
    rw [l.length_V] at u
    rw [u]
  have mark := st.mono (show O.d ≤ N by omega)
  have see : Rch O a D w z (m*v+v) := ⟨M,r⟩
  have left := mark.afterMark block (by omega)
  have right := (mark.move see ac (by omega)).afterMark
    (block.move see ac (by omega)) (by omega)
  have h1 := (K).freeze_far lx lz diff (b:=.point z) (fun h => h) way wz (by omega) (hN ▸ left)
  have h2 := (K).freeze_far lx lz diff (b:=.point c) (fun h => h) way wz (by omega) (hN ▸ right)
  apply ne
  unfold grid;rw [←h1,←h2]
end Paths.Scene.Policy
