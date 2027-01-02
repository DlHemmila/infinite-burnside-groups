import InfiniteBurnside.Odd.Frame.GateCut

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

open NoClock

/-- The sole inherited finite triangle rule used for the late entrance.
For a block of `2 d + 3` laps, the first or last `d` appear with their adjacent
tail. The two sides may both attain this. This follows from the rules of `d` laps and of three laps
(`Framed.clip` in `LostThree`). -/
def Clip (R : Ranks O) : Prop :=
  ∀ V, R.Cur V → ∀ P D Y Z, O.Pref (P ++ wpow V (O.e+4+O.d) ++ D) → O.Pref Y → O.Pref Z →
    S.ev (P ++ wpow V (O.e+4+O.d) ++ D) = S.ev Y * S.ev Z →
    (P ++ wpow V O.d <+: Y) ∨ (wpow V O.d ++ D <:+ Z)

/-- The route from the observer to b agrees with the reference
a → b from the indicated coordinate up to b. -/
def Common (ℓ : Line O) (a b : G) (k : Int) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P D,
    ℓ.far i b = P ++ D ∧ (P.length:Int) = ℓ.W.length+(k-ℓ.pos i) ∧
    D <:+ O.pref (a⁻¹*b)

/-- The prefix of `d` laps cannot go to a. It has already left the
observer whereas the route to a is still on the observer. -/
theorem missed_start {A₀ B₀ : G} {P D V : List A}
    (i : Nat) (lA : List A) (da db : Int) (sep : db < da)
    (a0 : ℓ.far i A₀ = ℓ.W ++ sg ℓ.lab (ℓ.pos i) da ++ lA)
    (b0 : ℓ.far i B₀ = P ++ V ++ D)
    {u : A} {lB : List A}
    (ray : ℓ.far i B₀ = ℓ.W ++ sg ℓ.lab (ℓ.pos i) db ++ u :: lB)
    (off : u ≠ ℓ.lab db)
    (early : ℓ.pos i ≤ db)
    (len : ℓ.W.length+(db-ℓ.pos i) < ((P++V).length:Int)) :
    ¬ (P ++ V <+: ℓ.far i A₀) := by
  rintro ⟨Q,h⟩
  have eql := take_same (T:=Q) (T':=D) (P:=P++V)
    (k:=(ℓ.W ++ sg ℓ.lab (ℓ.pos i) db ++ [u]).length)
    (by have := length_sg ℓ.lab early
        rw [List.length_append,List.length_append,List.length_singleton];omega)
  rw [h,←b0,a0,ray,sg_split ℓ.lab early (Int.le_of_lt sep),
    sg_cons ℓ.lab sep] at eql
  let Y := ℓ.W ++ sg ℓ.lab (ℓ.pos i) db
  have first : (Y ++ [ℓ.lab db] ++ (sg ℓ.lab (db+1) da ++ lA)).take (Y.length+1) =
      (Y ++ [u] ++ lB).take (Y.length+1) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
      List.length_singleton,Y] at eql ⊢
    exact eql
  rw [List.take_left' (by simp),List.take_left' (by simp)] at first
  exact off (List.cons.inj (List.append_cancel_left first)).1.symm

end Paths.Scene.Measure
