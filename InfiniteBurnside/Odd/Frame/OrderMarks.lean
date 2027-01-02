import InfiniteBurnside.Odd.Frame.ArmLost
import InfiniteBurnside.Odd.Frame.TwoPrices
import InfiniteBurnside.Odd.Frame.Trim
import InfiniteBurnside.Odd.Frame.BothEnds

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z U V : α}
    {ℓ m : Line O} {a b : G} {J K : List A} {p q : Int} {k : Nat}

theorem Str.interval (h : ℓ.Phase p) (k : Nat) :
    wpow ℓ.V k = seg ℓ.lab p (k*ℓ.p) := by
  rw [←ℓ.sg_phase h k rfl]
  unfold sg
  rw [show p+(k:Int)*ℓ.p-p=k*(ℓ.p:Int) by omega,← Int.natCast_mul,Int.toNat_natCast]

/-- The full mark of one line cannot be contained in another. -/
theorem Str.uncovered (d : ℓ.Differ m) (l : R.Cur ℓ.V) (r : R.Cur m.V)
    (x : Str O a b ℓ p O.d J) (z : Str O a b m q k K) (lo : K.length ≤ J.length)
    (hi : J.length + O.d*ℓ.p ≤ K.length + k*m.p) : False := by
  obtain ⟨T,t⟩ := z.word
  obtain ⟨D,u⟩ := x.word
  obtain ⟨i,y⟩ : ∃ i, J.length = K.length + i := ⟨J.length - K.length,by omega⟩
  obtain ⟨j,f⟩ : ∃ j, k*m.p = i + (O.d*ℓ.p+j) := ⟨k*m.p-i-O.d*ℓ.p,by omega⟩
  rw [Str.interval z.phase,f,seg_add,seg_add, List.append_assoc,
    ← List.append_assoc K] at t
  rw [Str.interval x.phase] at u
  have e := List.append_inj (u.symm.trans t) (by rw [List.length_append,length_seg,y])
  have g := (List.append_inj (e.2.trans (List.append_assoc _ _ _)) (by rw [length_seg,length_seg])).1
  apply R.no_mark_on (ℓ:=ℓ) (m:=m) l r d.1 x.phase (c':=q+i)
  exact ⟨by rw [m.vtx_seg,x.src,z.src,e.1,S.ev_append,mul_assoc],g⟩

/-- A starting phase gives a uniform threshold for redirection,
independent of the other endpoint and the length of its path. -/
theorem Str.uniform (ph : ℓ.Phase p) :
    ∃ j₀, ∀ j : Nat, j₀ ≤ j → ∀ {a b J}, Str O a b ℓ p O.d J →
      Str O a (ℓ.rev.back j) ℓ p O.d J := by
  obtain ⟨x,hx⟩ := id ph
  refine ⟨(x+O.d).toNat,fun j hj a b J h => ?_⟩
  obtain ⟨r,hr⟩ : ∃ r : Nat, (r:Int) = j-x := ⟨(j-x).toNat,by omega⟩
  have pos : -ℓ.pos j = p + r*(ℓ.p:Int) := by
    unfold Line.pos;rw [hr,hx,Int.sub_mul];omega
  obtain ⟨T,u⟩ := h.word
  have hp := O.pref_pref (a⁻¹*b)
  rw [u,←List.append_assoc] at hp
  apply Str.mono (k:=r) _ (by omega)
  refine ⟨ph,⟨ℓ.Z,?_⟩,h.src⟩
  rw [←List.append_assoc]
  apply (Old.Pref.splice ℓ.lapV hp ℓ.crossV (k:=r) (by omega)).eq_pref
  have hnn : (0 : Int) ≤ (r : Int) * ℓ.p := Int.mul_nonneg (by omega) (by omega)
  have s := ℓ.vtx_sg (by omega : p ≤ p + (r : Int)*ℓ.p)
  rw [ℓ.sg_phase ph r rfl] at s
  rw [ℓ.rev_back,pos,s,h.src,S.ev_append,S.ev_append]
  group

theorem Str.transfer (x : Str O a b ℓ p O.d J) (z : Str O a b m q k K)
    (le : K.length + k*m.p ≤ J.length + O.d*ℓ.p)
    {u : G} (v : Str O a u ℓ p O.d J) : m.Block a u q k := by
  obtain ⟨Q,r⟩ := v.word
  obtain ⟨T,e⟩ := x.word
  obtain ⟨D,f⟩ := z.word
  rw [← List.append_assoc] at e f
  obtain ⟨U,w,_⟩ := prefix_cut (f.symm.trans e) (by
    rw [List.length_append,List.length_append,length_wpow,length_wpow,ℓ.length_V,m.length_V]
    exact le)
  have t : O.pref (a⁻¹*u) = K ++ (wpow m.V k ++ (U++Q)) := by
    rw [r,←List.append_assoc,w];simp only [List.append_assoc]
  exact ⟨K,U++Q,by rw [List.append_assoc];exact t,Line.end_of z.phase t z.src⟩
end Paths
