import InfiniteBurnside.Odd.Frame.PinShort

set_option autoImplicit false
namespace Paths.Scene.Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {w : Int → A} {v : Nat} {s e t : Int} {U : List A}

theorem matching_period {ℓ : Line O} (hℓ : R.Cur ℓ.V)
    (cu : R.Cur U) (m : seg w s (O.d * U.length) = wpow U O.d)
    (f : ∀ i, s ≤ i → i < s + ↑(O.d * U.length) → ℓ.lab (t+i) = w i) :
    Words.Per ℓ.lab (U.length : Int) := by
  have bound := period_le hℓ cu m f
  have segU : seg ℓ.lab (t+s) (O.d * U.length) = wpow U O.d := by
    rw [← m]
    apply seg_congr
    intro i hi
    rw [Int.add_assoc]
    exact f _ (by omega) (by omega)
  unfold Old.d at segU
  rw [wpow_succ, Nat.succ_mul,Nat.add_comm,seg_add] at segU
  have pe := lap_eq cu bound (List.append_inj segU (length_seg _ _ _)).1
  rw [← pe]
  exact ℓ.per

/-- A line already known to have the right period needs just the first
or last lap to acquire the whole mark. -/
private theorem complete_mark {ℓ : Line O} (p : Words.Per ℓ.lab (U.length : Int))
    (m : seg w s (O.d * U.length) = wpow U O.d)
    (f : (∀ i, s ≤ i → i < s+U.length → ℓ.lab (t+i) = w i) ∨
      (∀ i, s+↑(O.d*U.length)-U.length ≤ i → i < s+↑(O.d*U.length) → ℓ.lab (t+i) = w i)) :
    ∀ i, s ≤ i → i < s+↑(O.d*U.length) → ℓ.lab (t+i) = w i := by
  have lap : seg ℓ.lab (t+s) U.length = U := by
    unfold Old.d at m f
    rcases f with f|f
    · rw [wpow_succ, Nat.succ_mul,Nat.add_comm,seg_add] at m
      have h := (List.append_inj m (length_seg _ _ _)).1
      rw [← h,length_seg]
      apply seg_congr
      intro i hi
      rw [Int.add_assoc]
      exact f _ (by omega) (by omega)
    · rw [wpow_succ', Nat.succ_mul,seg_add] at m
      have h := (List.append_inj m (by rw [length_seg,length_wpow])).2
      rw [← seg_per p (t+s) O.e U.length, ← h,length_seg]
      apply seg_congr
      intro i hi
      rw [Int.add_assoc,Int.add_assoc,← Int.natCast_mul,← Int.add_assoc s]
      rw [Nat.succ_mul] at f
      exact f _ (by omega) (by omega)
  have block : seg ℓ.lab (t+s) (O.d * U.length) = seg w s (O.d * U.length) := by
    rw [seg_pow p,lap,m]
  intro i lo hi
  have letter := seg_get block (x := i-s) (by omega) (by omega)
  rwa [show t+s+(i-s) = t+i by omega, show s+(i-s) = i by omega] at letter

theorem no_complete_turn (L : Late R w v) (cu : R.Cur U)
    (m : seg w s (O.d * U.length) = wpow U O.d)
    (he : e = s + ↑(O.d * U.length)) (hs : 0 ≤ s) (hv : e ≤ v) :
    ¬ Straight R w s (e+v) := by
  intro H
  have se : s ≤ e := by omega
  rcases barrier L cu m he hs hv with B|B
  · apply B 0
    rw [Int.zero_mul,Int.add_zero,Int.zero_add,Int.one_mul]
    exact H.sub (by omega) (by omega)
  · apply B 0
    rw [Int.zero_mul,Int.add_zero,Int.zero_add,Int.one_mul]
    exact H.sub se (by omega)

/-- A full mark on one copy and a single adjacent lap of its translate
cannot belong to one current line, in either order. -/
theorem end_lap (L : Late R w v) (cu : R.Cur U)
    (m : seg w s (O.d * U.length) = wpow U O.d)
    (he : e = s + ↑(O.d * U.length)) (hs : 0 ≤ s) (hv : e ≤ v) :
    (¬ Straight R w s (s+v+U.length)) ∧ (¬ Straight R w (e-U.length) (e+v)) := by
  have mv : seg w (s+v) (O.d * U.length) = wpow U O.d := by
    have k := seg_per L.per s 1 (O.d*U.length)
    rwa [Int.one_mul,m] at k
  constructor
  · rintro ⟨ℓ,t,hℓ,f⟩
    have p := matching_period (t := t) hℓ cu m (fun i a b => f i a (by omega))
    have along := complete_mark (t := t) p mv (.inl (fun i a b => f i (by omega) b))
    apply no_complete_turn L cu m he hs hv
    exact ⟨ℓ,t,hℓ,fun i a b => if h : i < s+v then f i a (by omega)
      else along i (by omega) (by omega)⟩
  · rintro ⟨ℓ,t,hℓ,f⟩
    have p := matching_period (t := t) hℓ cu mv (fun i a b => f i (by omega) (by omega))
    have along := complete_mark (t := t) p m (.inr (fun i a b => f i (by omega) (by omega)))
    apply no_complete_turn L cu m he hs hv
    exact ⟨ℓ,t,hℓ,fun i a b => if h : i < e then along i a (by omega)
      else f i (by omega) b⟩

end Paths.Scene.Pin
