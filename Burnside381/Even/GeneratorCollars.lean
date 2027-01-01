set_option autoImplicit false
namespace EvenBurnside.Collar

/-- Move backwards through the tower using any nested shorter block,
    without choosing a minimal block at any stage. -/
theorem growth (blocks : Nat → Nat → Prop)
    (pos : ∀ j r, blocks j r → 0 < r)
    (lift : ∀ j r, blocks (j+1) r → ∃ s, blocks j s ∧ 8*s < r)
    (k r : Nat) (has : blocks k r) : 8^k ≤ r := by
  induction k generalizing r with
  | zero =>
    have := pos 0 r has
    simpa using this
  | succ k ih =>
    obtain ⟨s,h,lt⟩ := lift k r has
    have := ih s h
    rw [Nat.pow_succ]
    omega

theorem stable (blocks : Nat → Nat → Prop) (L : Nat)
    (fit : ∀ j r, blocks j r → 15*r ≤ L)
    (pos : ∀ j r, blocks j r → 0 < r)
    (lift : ∀ j r, blocks (j+1) r → ∃ s, blocks j s ∧ 8*s < r)
    (k : Nat) (short : L < 15*8^k) : ∀ r, ¬ blocks k r := by
  intro r has
  have s := growth blocks pos lift k r has
  have t := fit k r has
  omega
end EvenBurnside.Collar
