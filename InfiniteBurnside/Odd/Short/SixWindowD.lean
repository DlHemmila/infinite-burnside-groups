import InfiniteBurnside.Odd.Frame.LostThree

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paths.Scene.Measure.SixWindow
variable {G : Type} [Grp G] {A : Type} {pref : G → List A}
    {g h : G} {P V D L N : List A} {m i j : Nat}

abbrev Both6 (pref : G → List A) (V : List A) : Prop :=
  ∀ g h P D, pref (g*h) = P ++ wpow V 6 ++ D → Flank V P D (pref g) (pref h)

def Head (P V L : List A) (i : Nat) := P ++ wpow V i <+: L
def Tail (V D N : List A) (j : Nat) := wpow V j ++ D <:+ N

theorem Head.less (h : Head P V L j) (le : i ≤ j) : Head P V L i := by
  obtain ⟨T,t⟩ := h
  refine ⟨wpow V (j-i) ++ T, ?_⟩
  rw [← t, show j = i+(j-i) by omega, wpow_add]
  simp only [List.append_assoc, Nat.add_sub_cancel_left]

theorem Tail.less (h : Tail V D N j) (le : i ≤ j) : Tail V D N i := by
  obtain ⟨T,t⟩ := h
  refine ⟨T ++ wpow V (j-i), ?_⟩
  have eq : wpow V j = wpow V (j-i) ++ wpow V i := by
    rw [← wpow_add, Nat.sub_add_cancel le]
  rw [← t, eq]
  simp only [List.append_assoc]

theorem cut (six : Both6 pref V) (word : pref (g*h) = P ++ wpow V m ++ D)
    (space : m = i + 6 + j) :
    Head P V (pref g) (i+1) ∨ Tail V D (pref h) (j+1) := by
  have f := six g h (P ++ wpow V i) (wpow V j ++ D)
    (by rw [word, space, wpow_add, wpow_add]; simp only [List.append_assoc])
  rcases f with ⟨x,W,T,_,e⟩ | ⟨W,y,T,_,e⟩
  · exact .inl ⟨x::T, by rw [e,wpow_succ']; simp only [List.append_assoc]⟩
  · exact .inr ⟨T ++ [y], by rw [e,wpow_succ]; simp only [List.append_assoc,
      List.cons_append,List.nil_append]⟩

/-- Either first contact or the tail count forced by the interior law.
A zero prefix is handled by the six-lap law, before using Keep3. -/
theorem outside (six : Both6 pref V) (three : Keep3 pref V)
    (word : pref (g*h) = P ++ wpow V m ++ D) (room : i + 3 + j ≤ m)
    (i2 : 2 ≤ i) (j2 : 2 ≤ j) :
    Head P V (pref g) i ∨ Tail V D (pref h) j := by
  by_cases left : Head P V (pref g) 1
  · by_cases right : Tail V D (pref h) 1
    · unfold Head at left
      unfold Tail at right
      simp only [wpow_succ,wpow_zero,List.append_nil] at left right
      rcases three _ _ _ _ _ word left right i (m-(i+3)) (by omega) with
        ⟨x,_,U,_,w⟩ | ⟨_,y,U,_,w⟩
      · exact .inl ⟨x::U,w.symm⟩
      · exact .inr (Tail.less (j:=m-(i+3)) ⟨U ++ [y],by
          rw [w,List.append_assoc,List.singleton_append]⟩ (by omega))
    · exact .inl (((cut (i:=m-6) (j:=0) six word (by omega)).resolve_right right).less (by omega))
  · exact .inr (((cut (i:=0) (j:=m-6) six word (by omega)).resolve_left left).less (by omega))

end Paths.Scene.Measure.SixWindow
