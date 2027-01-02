import InfiniteBurnside.Even.Routes
/-! A common directed edge suffices for exchange. The fork
comes from cancelling a middle word in a product triangle. -/
set_option autoImplicit false
namespace EB.Base
open EPaths EPaths.Free EOdd
variable {a b c d : FG} {U V U' V' M : List Edge}

theorem firstVertex {w : Word} (ne : w ≠ []) (e : route a w = route b w) : a = b := by
  cases w with
  | nil => exact False.elim (ne rfl)
  | cons x xs =>
    rw [route,route] at e
    exact congrArg Prod.fst (List.cons.inj e).1

theorem exchange (ne : M ≠ []) (h : geod a b = U ++ M ++ V)
    (j : geod c d = U' ++ M ++ V') : geod a d = U ++ M ++ V' := by
  have long : M.map Prod.snd ≠ [] := by simpa using ne
  rw [List.append_assoc] at h j
  obtain ⟨l,m,_,hred⟩ := cut h
  obtain ⟨_,n,t,jred⟩ := cut j
  rw [List.map_append,append] at m n
  have u := List.append_inj_left m (by simp)
  have v := List.append_inj_left n (by simp)
  have same := firstVertex long (u.symm.trans v)
  rw [List.map_append,← List.append_assoc] at hred
  rw [List.map_append] at jred
  have good := hred.left.join jred.right long
  have stop : a * S.ev (U.map Prod.snd ++ M.map Prod.snd ++ V'.map Prod.snd) = d := by
    rw [List.append_assoc,S.ev_append,← EPaths.mul_assoc,same]
    rw [List.map_append] at t
    exact t
  rw [geod_eq good stop,List.append_assoc,append,← l,same,append,← n,List.append_assoc]

theorem tripod (a b z : FG) :
    ∃ X Y, geod a b = X ++ Y ∧ X <+: geod a z ∧ Y <:+ geod z b := by
  obtain ⟨L,T,I,J,w,left,right⟩ := triangle _ _ (a⁻¹*z).property (z⁻¹*b).property
  rw [S.ev_append,pref_ev,pref_ev,EPaths.mul_assoc,EPaths.mul_inv_left] at w
  have ha := endOf a b
  have hz := endOf z b
  rw [w,S.ev_append,← EPaths.mul_assoc] at ha
  rw [right,S.ev_append,← EPaths.mul_assoc] at hz
  have sam := EPaths.mul_right_cancel (ha.trans hz.symm)
  refine ⟨route a L,route (a*S.ev L) T,?_,?_,?_⟩
  · rw [geod,w,append]
  · rw [geod,left,append]; exact ⟨_,rfl⟩
  · rw [geod,right,append,sam]; exact ⟨_,rfl⟩

theorem fork (z : FG) (h : geod a b = U ++ M ++ V) :
    U <+: geod a z ∨ V <:+ geod z b := by
  obtain ⟨X,Y,e,l,r⟩ := tripod a b z
  by_cases len : U.length ≤ X.length
  · left
    have u : U <+: geod a b := ⟨M++V,by rw [h,List.append_assoc]⟩
    exact (List.prefix_of_prefix_length_le u ⟨Y,e.symm⟩ len).trans l
  · right
    have v : V <:+ geod a b := ⟨_,h.symm⟩
    have q := congrArg List.length (h.symm.trans e)
    simp only [List.length_append] at q
    exact (List.suffix_of_suffix_length_le v ⟨X,e.symm⟩ (by omega)).trans r

theorem freeEdge (e : graph.E) (u v : FG) (h : u • e = v • e) : u = v :=
  EPaths.mul_right_cancel (b := e.1) (congrArg Prod.fst h)

theorem rules (n : Nat) : Rules graph n where
  exch := by
    intro a b c d u v s t m h x y
    apply exchange _ x y
    obtain ⟨f,i,k,l,rfl,bound⟩ := h
    intro e
    have q := congrArg List.length e
    rw [length_seg,List.length_nil] at q
    have := l.pos
    omega
  cut := by
    intro a b z f _ c m i j l _ _ hj
    have h := (List.take_append_drop (i+j) (geod a b)).symm
    rw [← List.take_append_drop (l-j) ((geod a b).drop (i+j)),List.drop_drop,← List.append_assoc,
      show i + j + (l - j) = i + l by omega] at h
    exact fork z h
  six := by
    intro f h w c fixedAt i
    have pos := h.pos
    have eq := fixedAt c (Int.le_refl _) (by omega)
    have w1 := freeEdge (f c) w 1 (eq.trans (one_smul FG _).symm)
    rw [w1,one_smul]
  pow := by
    intro f h u j move
    apply freeEdge (f 0)
    rw [shift_pow move,h.sh_zpow,← Int.mul_assoc,Int.mul_comm (↑(n:Nat)) j]

end EB.Base
