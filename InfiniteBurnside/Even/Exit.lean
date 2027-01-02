import InfiniteBurnside.Even.Adjacent
import InfiniteBurnside.Even.Clearance
/-! Extend a tight pair of centres at its far end to a point,
without changing the reading at the near centre. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {g : G} {X : OO S}

theorem ticks (X : Ln S) (a : G) (k : ℤ) :
    (rot R hn).p (.inr X) (.inl (sh (rp X)^k*a)) =
    (rot R hn).p (.inr X) (.inl a) + 4*k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm _ (1:ℤ),zpow_add,zpow_one,mul_assoc,one_tick,ih]
    omega
  | pred k ih =>
    have t := one_tick R hn X (sh (rp X) ^ (-(k:ℤ)-1) * a)
    have dec := zpow_add (sh (rp X)) 1 (-(k:ℤ)-1)
    rw [show 1 + (-(k:ℤ)-1) = -↑k by omega,zpow_one] at dec
    rw [← mul_assoc,← dec] at t
    omega

theorem endpoint {X U : OO S} (hX : (rot R hn).L X) (hU : (rot R hn).L U)
    (ne : U ≠ X) (ht : (rot R hn).Tight X U) :
    ∃ b : G, (rot R hn).Tight X (.inl b) ∧ (rot R hn).p X (.inl b) = (rot R hn).p X U := by
  rw [show (rot R hn).L U ↔ ∃ V, U = .inr V from Iff.rfl] at hU
  obtain ⟨V,rfl⟩ := hU
  obtain ⟨Y,rfl⟩ := rot_L R hn hX
  have hv : (rot R hn).L (.inr V) := ⟨_,rfl⟩
  obtain ⟨a,_,ta,_⟩ := (rot R hn).exists_tight (.inr V) (.inl 1)
  have ta : (rot R hn).Tight (.inr V) (.inl a) := by
    have e : a • (Sum.inl 1 : OO S) = .inl a := congrArg Sum.inl (mul_one a)
    rwa [e] at ta
  let k : ℤ := ((rot R hn).p (.inr V) (.inr Y) - (rot R hn).p (.inr V) (.inl a) + 243) / 4
  let t := sh (rp V) ^ k
  have t0 : t • (Sum.inr V : OO S) = .inr V := by
    have y := mkL_shift (rp_cur V) 1
    rw [mkL_rp,pow_one] at y
    have f : sh (rp V) ∈ MulAction.stabilizer G V := y
    exact congrArg Sum.inr (show t • V = V from (MulAction.stabilizer G V).zpow_mem f k)
  have t1 := ta.smul _ t
  rw [t0] at t1
  have t2 : (rot R hn).Tight (.inr V) (.inl (t*a)) := t1
  have d : 239 < (rot R hn).d (.inr V) (.inr Y) (.inl (t*a)) ∧
      (rot R hn).d (.inr V) (.inr Y) (.inl (t*a)) ≤ 2 * n := by
    unfold Rot.d t
    rw [ticks]
    unfold k
    omega
  refine ⟨t*a,((rot R hn).glue_tight hv ne.symm (by simp) d.1 d.2).mpr ⟨ht,t2⟩,?_⟩
  exact (rot R hn).ps _ _ _ hv hX ne (by simp) (by simp) d.1

theorem end_ahead (red : (rot R hn).Reduced g) (hX : (rot R hn).L X)
    (big : 239 < (rot R hn).turn g X) :
    ∃ b : G, (rot R hn).Tight X (.inl b) ∧ (rot R hn).Ahead g X (.inl b) := by
  obtain ⟨b,hb,p⟩ := endpoint R hn hX ((rot R hn).L_smul g X hX)
    ((rot R hn).forward_ne big) ((rot R hn).adjacent red hX big)
  obtain ⟨_,rfl⟩ := rot_L R hn hX
  exact ⟨b,hb,by simp,p⟩
end EB
