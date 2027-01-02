import InfiniteBurnside.Odd.Frame.PinBarrier
set_option autoImplicit false

namespace Paths.Scene.Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {w : Int → A} {v : Nat} {s e r t l u : Int}

theorem lap_eq {ℓ : Line O} {U : List A} {a : Int}
    (hu : R.Cur U) (le : ℓ.p ≤ U.length) (eq : seg ℓ.lab a U.length = U) :
    ℓ.p = U.length := by
  apply Classical.byContradiction
  intro h
  have hp := ℓ.p_pos
  let k := U.length - ℓ.p
  have hk : 0 < k := by unfold k; omega
  have head : U = seg ℓ.lab a k ++ seg ℓ.lab (a+k) ℓ.p := by
    rw [← seg_add, show k + ℓ.p = U.length by unfold k; omega, eq]
  have tail : U = seg ℓ.lab a ℓ.p ++ seg ℓ.lab a k := by
    have shift := seg_per ℓ.per a 1 k
    rw [Int.one_mul] at shift
    rw [← shift, ← seg_add, show ℓ.p + k = U.length by unfold k; omega, eq]
  exact R.unbordered U (R.cur_lap _ hu) _ _ _ (seg_ne_nil _ _ hk)
    (seg_ne_nil _ _ hp) head tail

end Paths.Scene.Pin
