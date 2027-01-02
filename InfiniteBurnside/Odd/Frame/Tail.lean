import InfiniteBurnside.Odd.Frame.Burnside.Paths.Ranks
set_option autoImplicit false

namespace Paths.Scene.Terminal
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {P U T B Z : List A}

/-- The start of a common suffix cannot precede a full anchored mark.
Crossing at the mark would create a preferred nonempty identity word. -/
theorem anchor {D : List A} (hu : O.Lap U)
    (b : O.Pref (P ++ wpow U O.d ++ D)) (z : O.Pref Z)
    (tri : S.ev (P ++ wpow U O.d ++ T) = S.ev (P ++ wpow U O.d ++ D) * S.ev Z) :
    ¬ ((wpow U O.d ++ T) <:+ Z) := by
  rintro ⟨Q,rfl⟩
  rw [← List.append_assoc] at z tri
  have loop := Old.Pref.splice hu z b (Nat.le_refl _)
  have one : S.ev (Q ++ wpow U O.d ++ D) = 1 := by
    rw [S.ev_append, S.ev_append]
    simp only [S.ev_append,← mul_assoc] at tri
    have t := mul_right_cancel (mul_right_cancel tri)
    have s := mul_left_cancel (show S.ev P * 1 =
        S.ev P * (S.ev (wpow U O.d) * S.ev D * S.ev Q) by
      rw [mul_one,← mul_assoc,← mul_assoc]
      exact t)
    have u := congrArg (fun x => S.ev Q * x) s
    simp only [mul_one, ← mul_assoc] at u
    exact mul_right_cancel (b := S.ev Q) (by rw [one_mul]; exact u.symm)
  have ne := List.length_pos_iff.mpr (O.lap_ne U hu)
  have sz := Nat.mul_pos O.d_pos ne
  have k := congrArg List.length (loop.eq_nil one)
  rw [List.length_append,List.length_append,length_wpow,List.length_nil] at k
  omega

end Paths.Scene.Terminal
