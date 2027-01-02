import InfiniteBurnside.Odd.Frame.Burnside.Reading.Splice

set_option autoImplicit false

/-!
# An obstruction repeated once per later lap

A current mark inside a later lap cannot extend on current lines round
both complementary gaps, even if the lines are chosen independently.
One endpoint of the mark therefore gives a forbidden cut at every turn.
-/

namespace Paths.Scene.Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
   {R : Ranks O} {w : Int → A} {v : Nat} {a b c : Int}

/-- The letters in [a,b) occur on one current line, in the given direction. -/
def Straight (R : Ranks O) (w : Int → A) (a b : Int) : Prop :=
  ∃ (ℓ : Line O) (t : Int), R.Cur ℓ.V ∧ ∀ i, a ≤ i → i < b → ℓ.lab (t+i) = w i

theorem Straight.sub (h : Straight R w a b) {l r : Int} (hl : a ≤ l) (hr : r ≤ b) :
    Straight R w l r := by
  obtain ⟨ℓ,t,hℓ,f⟩ := h
  exact ⟨ℓ,t,hℓ,fun i lo hi => f i (by omega) (by omega)⟩

theorem Straight.shift (h : Straight R w (a + c) (b + c)) (hw : ∀ i, w (i+c) = w i) :
    Straight R w a b := by
  obtain ⟨ℓ,t,hℓ,f⟩ := h
  refine ⟨ℓ,t+c,hℓ,fun i lo hi => ?_⟩
  rw [show t+c+i = t+(i+c) by omega, f (i+c) (by omega) (by omega), hw]

/-- A carrier of a full current mark has at most the period of that mark. -/
theorem period_le {ℓ : Line O} {U : List A} {s t : Int}
    (hℓ : R.Cur ℓ.V) (hU : R.Cur U)
    (hm : seg w s (O.d * U.length) = wpow U O.d)
    (f : ∀ i, s ≤ i → i < s + ↑(O.d * U.length) → ℓ.lab (t+i) = w i) :
    ℓ.p ≤ U.length := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨k,P,Q,e⟩ := ℓ.seg_in_pow (t+s) (O.d * U.length)
  have hs : seg ℓ.lab (t+s) (O.d * U.length) = seg w s (O.d * U.length) := by
    apply seg_congr
    intro i hi
    rw [Int.add_assoc]
    exact f _ (by omega) (by omega)
  rw [hs, hm] at e
  exact R.shorter _ _ hU hℓ (by rwa [ℓ.length_V]) k P Q e

/-- Two pieces sharing a mark can be joined as a single straight piece.
No common choice of vertices on the witnessing lines is assumed. -/
theorem weld {U : List A} {s e l r : Int} (hU : R.Cur U)
    (hm : seg w s (O.d * U.length) = wpow U O.d)
    (he : e = s + ↑(O.d * U.length)) (hl : l ≤ s) (hr : e ≤ r)
    (left : Straight R w l e) (right : Straight R w s r) : Straight R w l r := by
  obtain ⟨X,t,hX,f⟩ := left
  obtain ⟨Y,u,hY,g⟩ := right
  have px := period_le (t := t) hX hU hm (fun i lo hi => f i (by omega) (by omega))
  have py := period_le (t := u) hY hU hm (fun i lo hi => g i lo (by omega))
  have len := O.two_le U.length
  have same : ∀ i, X.lab (t+i) = Y.lab (u+i) := by
    apply period_bound (s := fun i => X.lab (t+i)) (t := fun i => Y.lab (u+i))
      X.p_pos Y.p_pos _ _ (a := s)
    · intro i lo hi
      exact (f _ (by omega) (by omega)).trans (g _ lo (by omega)).symm
    · intro i
      simpa only [← Int.add_assoc] using X.per (t+i)
    · intro i
      simpa only [← Int.add_assoc] using Y.per (u+i)
  refine ⟨X,t,hX,fun i lo hi => ?_⟩
  by_cases h : i < e
  · exact f i lo h
  · exact (same i).trans (g _ (by omega) hi)

theorem not_lap (L : Late R w v) : ¬ Straight R w 0 v := by
  rintro ⟨ℓ,t,hℓ,f⟩
  apply L.not_on hℓ 0 t
  rw [Int.zero_mul]
  apply seg_congr
  intro i hi
  rw [Int.zero_add]
  exact f _ (by omega) (by omega)

/-- Cut at the start or the end of the selected mark. At least one
choice forbids every whole turn between consecutive cuts. -/
def Barrier (R : Ranks O) (w : Int → A) (v : Nat) (x : Int) : Prop :=
  ∀ k : Int, ¬ Straight R w (x+k*v) (x+(k+1)*v)

theorem barrier {U : List A} {s e : Int} (L : Late R w v) (hU : R.Cur U)
    (hm : seg w s (O.d * U.length) = wpow U O.d)
    (he : e = s + ↑(O.d * U.length)) (hs : 0 ≤ s) (hv : e ≤ v) :
    Barrier R w v s ∨ Barrier R w v e := by
  by_cases h : Straight R w s (s+v)
  · right
    intro k H
    have l : Straight R w (e-v) e := by
      apply Straight.shift (c := (k+1)*v) _ (fun i => L.per.add_mul i (k+1))
      rw [Int.add_mul, Int.one_mul] at H ⊢
      rwa [show e-↑v+(k*↑v+↑v) = e+k*↑v by omega]
    exact not_lap L ((weld hU hm he (by omega) (by omega) l h).sub (by omega) (by omega))
  · left
    intro k H
    apply h
    apply Straight.shift (c := k*v) _ (fun i => L.per.add_mul i k)
    rw [Int.add_mul, Int.one_mul] at H
    rwa [show s+↑v+k*↑v = s+(k*↑v+↑v) by omega]

end Paths.Scene.Pin
