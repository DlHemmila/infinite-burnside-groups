import InfiniteBurnside.Odd.Frame.TwoLaws.Laws

set_option autoImplicit false
set_option linter.unusedVariables false

/-!
# One turn at a violation

After a turn at `X` every violation is old, or new.  Old violations correspond to the
other violations before the turn.  A new violation sees both `o, X` and `X, z` within
half a turn.  If more than `a` is left at `X`, there is no new violation and no angle
changes.  In general a new violation with an angle above `H + lam` has a smaller angle
than the violation that was turned.
-/
namespace Sharp
namespace Rot
variable {α : Type} {P : Proj α} (R : Rot P) {o z u v X Y U V : α} {j k : Int}

theorem inj (lX : P.line X) (h : R.rot X k u = R.rot X k v) : u = v := by
  have h' := congrArg (R.rot X (-k)) h
  rw [R.add X (-k) k u lX, R.add X (-k) k v lX] at h'
  have e : -k + k = 0 := by omega
  rw [e, R.zero X u lX, R.zero X v lX] at h'
  exact h'

theorem rot_ne (lX : P.line X) (h : u ≠ X) : R.rot X k u ≠ X := by
  intro e
  exact h (R.inj lX (e.trans (R.fix X k lX).symm))

theorem back (lX : P.line X) (z : α) : R.rot X k (R.rot X (-k) z) = z := by
  rw [R.add X k (-k) z lX]
  have e : k + -k = 0 := by omega
  rw [e, R.zero X z lX]

theorem back' (lX : P.line X) (z : α) : R.rot X (-k) (R.rot X k z) = z := by
  rw [R.add X (-k) k z lX]
  have e : -k + k = 0 := by omega
  rw [e, R.zero X z lX]

/-- Distances are carried along by a rotation. -/
theorem d_equi (lX : P.line X) (lY : P.line Y) (hu : u ≠ Y) (hv : v ≠ Y) :
    P.d (R.rot X k Y) (R.rot X k u) (R.rot X k v) = P.d Y u v := by
  obtain ⟨c, hc⟩ := R.equi X k Y lX lY
  have h1 := hc u hu
  have h2 := hc v hv
  arith

/-- The same with the pivot as one of the two objects. -/
theorem d_pivot (lX : P.line X) (lY : P.line Y) (ne : Y ≠ X) (hv : v ≠ Y) :
    P.d (R.rot X k Y) X (R.rot X k v) = P.d Y X v := by
  have h := R.d_equi (k := k) lX lY ne.symm hv
  rwa [R.fix X k lX] at h

/-- Some rotation at `X` brings `z` within half a turn of `o`. -/
theorem exists_reduce (lX : P.line X) (oX : o ≠ X) (zX : z ≠ X) :
    ∃ k, P.d X o (R.rot X k z) < P.H := by
  have hH := P.sizes.2.2.2
  refine ⟨(P.p X o - P.p X z + P.H) / (2 * P.H), ?_⟩
  have sh := R.shift X ((P.p X o - P.p X z + P.H) / (2 * P.H)) z lX zX
  have h0 : 0 ≤ (P.p X o - P.p X z + P.H) % (2 * P.H) := Int.emod_nonneg _ (by omega)
  have h1 : (P.p X o - P.p X z + P.H) % (2 * P.H) < 2 * P.H := Int.emod_lt_of_pos _ (by omega)
  have hd := Int.emod_add_mul_ediv (P.p X o - P.p X z + P.H) (2 * P.H)
  have hc : 2 * P.H * ((P.p X o - P.p X z + P.H) / (2 * P.H))
      = (P.p X o - P.p X z + P.H) / (2 * P.H) * (2 * P.H) := Int.mul_comm _ _
  have od := R.odd X o (R.rot X ((P.p X o - P.p X z + P.H) / (2 * P.H)) z) (-1) lX oX
    (R.rot_ne lX zX)
  arith

/-- Before a turn that ends within half a turn the distance was at least `2 H - s`. -/
theorem far (lX : P.line X) (zX : z ≠ X) (big : P.H < P.d X o z)
    (small : P.d X o (R.rot X k z) < P.H) : 2 * P.H - P.d X o (R.rot X k z) ≤ P.d X o z := by
  have hH := P.sizes.2.2.2
  have sh := R.shift X k z lX zX
  by_cases c0 : k = 0
  · subst c0
    rw [Int.zero_mul] at sh
    arith
  · by_cases c1 : 1 ≤ k
    · have m := Int.mul_le_mul_of_nonneg_right c1 (show 0 ≤ 2 * P.H by omega)
      rw [Int.one_mul] at m
      arith
    · have m := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega)
        (show 0 ≤ 2 * P.H by omega)
      rw [Int.neg_mul, Int.one_mul] at m
      arith

include R in
/-- There are no ties. -/
theorem no_tie (lX : P.line X) (uX : u ≠ X) (vX : v ≠ X) : P.d X u v ≠ P.H := by
  have o1 := R.odd X u v 0 lX uX vX
  have o2 := R.odd X u v (-1) lX uX vX
  arith

/-- A line before `X` stays, a line after `X` is carried along by the turn. -/
def move (o X : α) (k : Int) (U : α) : α := if P.p X U = P.p X o then U else R.rot X k U

/-- A line that sees more than half a turn on one side of the pivot is an old violation. -/
theorem old (no : ¬ P.line o) (vX : P.Viol o z X) (lU : P.line U) (UX : U ≠ X)
    (Uz : U ≠ R.rot X k z)
    (h : P.H < P.d U o X ∨ P.H < P.d U X (R.rot X k z)) :
    ∃ U₀, P.Viol o z U₀ ∧ U₀ ≠ X ∧ R.move o X k U₀ = U ∧
      ((P.H < P.d U o X ∧ P.d U₀ o z = P.d U o X) ∨ P.d U₀ o z = P.d U X (R.rot X k z)) := by
  obtain ⟨lX, Xz, hX⟩ := vX
  have size := P.sizes
  have oX := P.line_ne no lX
  have oU := P.line_ne no lU
  rcases h with h | h
  · have s1 := P.S X U o lX lU UX.symm oX oU (by arith)
    have zU : z ≠ U := by
      rintro rfl
      arith
    have s2 := P.S U X z lU lX UX zU Xz.symm (by rw [s1]; arith)
    refine ⟨U, ⟨lU, zU.symm, by arith⟩, UX, ?_, .inl ⟨h, by arith⟩⟩
    unfold move
    rw [if_pos s1]
  · obtain ⟨U₀, e⟩ : ∃ U₀, U₀ = R.rot X (-k) U := ⟨_, rfl⟩
    have b : R.rot X k U₀ = U := by rw [e]; exact R.back lX U
    have l₀ : P.line U₀ := by rw [e]; exact (R.line_iff X (-k) U lX).mpr lU
    have n₀ : U₀ ≠ X := by rw [e]; exact R.rot_ne lX UX
    have z₀ : z ≠ U₀ := by
      rintro rfl
      exact Uz b.symm
    have same : P.d U X (R.rot X k z) = P.d U₀ X z := by
      rw [← b]
      exact R.d_pivot lX l₀ n₀ z₀
    have s1 := P.S X U₀ z lX l₀ n₀.symm Xz.symm z₀ (by arith)
    have s2 := P.S U₀ X o l₀ lX n₀ (P.line_ne no l₀) oX (by rw [s1]; arith)
    refine ⟨U₀, ⟨l₀, z₀.symm, by arith⟩, n₀, ?_, .inr (by arith)⟩
    unfold move
    rw [if_neg (by rw [s1]; arith)]
    exact b

/-- With more than `a` left at the pivot every violation is old, and its angle is the same. -/
theorem exact_old (no : ¬ P.line o) (vX : P.Viol o z X)
    (big : P.a < P.d X o (R.rot X k z)) (small : P.d X o (R.rot X k z) < P.H)
    (vU : P.Viol o (R.rot X k z) U) :
    ∃ U₀, P.Viol o z U₀ ∧ U₀ ≠ X ∧ R.move o X k U₀ = U ∧
      P.d U o (R.rot X k z) = P.d U₀ o z := by
  obtain ⟨lU, Uz, hU⟩ := vU
  have lX := vX.1
  have size := P.sizes
  have UX : U ≠ X := by
    rintro rfl
    omega
  have oX := P.line_ne no lX
  have oU := P.line_ne no lU
  have zX : R.rot X k z ≠ X := R.rot_ne lX vX.2.1.symm
  -- one of the two sides is above `a`
  have side : P.a < P.d U o X ∨ P.a < P.d U X (R.rot X k z) := by
    apply Classical.byContradiction
    intro no'
    have w1 := P.W U X o lU lX UX oU oX
    have w2 := P.W U X (R.rot X k z) lU lX UX Uz.symm zX
    have w3 := P.W X U o lX lU UX.symm oX oU
    have w4 := P.W X U (R.rot X k z) lX lU UX.symm zX Uz.symm
    arith
  rcases side with h | h
  · have s1 := P.S X U o lX lU UX.symm oX oU (by arith)
    have s2 := P.S U X (R.rot X k z) lU lX UX Uz.symm zX (by rw [s1]; arith)
    obtain ⟨U₀, v, n, m, e⟩ := R.old (k := k) no vX lU UX Uz (.inl (by arith))
    have t1 : U₀ = U := by
      rw [← m]
      unfold move
      split
      · rfl
      · rename_i bad
        exfalso
        -- the pivot reads `U₀` as it reads `o`, since `U` lies before `X`
        have r := R.shift X k U₀ lX n
        unfold move at m
        rw [if_neg bad] at m
        rw [m] at r
        rcases e with ⟨_, e⟩ | e <;>
        · have c := v.cmp no vX n
          have hv := v.2.2
          have hX := vX.2.2
          have sh := R.shift X k z lX vX.2.1.symm
          rcases c with c | c <;> arith
    subst t1
    refine ⟨_, v, n, m, ?_⟩
    have c := v.cmp no vX n
    have hX := vX.2.2
    rcases c with c | c <;> arith
  · have s1 := P.S X U (R.rot X k z) lX lU UX.symm zX Uz.symm (by arith)
    have s2 := P.S U X o lU lX UX oU oX (by rw [s1]; arith)
    obtain ⟨U₀, v, n, m, e⟩ := R.old (k := k) no vX lU UX Uz (.inr (by arith))
    refine ⟨U₀, v, n, m, ?_⟩
    rcases e with ⟨e, _⟩ | e
    · exfalso; arith
    · arith

/-- And no violation is lost. -/
theorem exact_new (no : ¬ P.line o) (vX : P.Viol o z X)
    (big : P.a < P.d X o (R.rot X k z)) (small : P.d X o (R.rot X k z) < P.H)
    (vU : P.Viol o z U) (UX : U ≠ X) :
    P.Viol o (R.rot X k z) (R.move o X k U) ∧
      P.d (R.move o X k U) o (R.rot X k z) = P.d U o z := by
  have lX := vX.1
  have lU := vU.1
  have size := P.sizes
  have hX := vX.2.2
  have hU := vU.2.2
  have oX := P.line_ne no lX
  have oU := P.line_ne no lU
  have zX : R.rot X k z ≠ X := R.rot_ne lX vX.2.1.symm
  rcases vU.cmp no vX UX with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · have m : R.move o X k U = U := by unfold move; rw [if_pos c2]
    have Uz : U ≠ R.rot X k z := by
      intro e
      rw [e] at c2
      arith
    have s := P.S U X (R.rot X k z) lU lX UX Uz.symm zX (by rw [c2]; arith)
    rw [m]
    exact ⟨⟨lU, Uz, by arith⟩, by arith⟩
  · have m : R.move o X k U = R.rot X k U := by
      unfold move
      rw [if_neg (by rw [c1]; arith)]
    have lU' : P.line (R.rot X k U) := (R.line_iff X k U lX).mpr lU
    have nU : R.rot X k U ≠ X := R.rot_ne lX UX
    have Uz : R.rot X k U ≠ R.rot X k z := fun e => vU.2.1 (R.inj lX e)
    have same := R.d_pivot (k := k) lX lU UX vU.2.1.symm
    have sh1 := R.shift X k U lX UX
    have sh2 := R.shift X k z lX vX.2.1.symm
    have s := P.S (R.rot X k U) X o lU' lX nU (P.line_ne no lU') oX (by arith)
    rw [m]
    exact ⟨⟨lU', Uz, by arith⟩, by arith⟩

end Rot
end Sharp
