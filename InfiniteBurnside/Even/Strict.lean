import InfiniteBurnside.Even.HalfAxis
namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {n : ℕ}
  (R : Rot G O n) {g : G} {X Z a b : O}

def Cln (a b : O) : Prop := ∀ V, R.L V → V ≠ a → V ≠ b → R.d V a b < n
def Strict (g : G) : Prop := ∀ V, R.L V → g • V ≠ V → R.turn g V < n

theorem Cln.tight (h : R.Cln a b) : R.Tight a b := fun V v e f => (h V v e f).le
theorem Cln.rev (h : R.Cln a b) : R.Cln b a := by
  intro V v e f
  rw [R.d_comm]; exact h _ v f e

theorem Strict.red (h : R.Strict g) : R.Reduced g := fun V v e => (h V v e).le
theorem Strict.inv (h : R.Strict g) : R.Strict g⁻¹ := by
  intro V v e
  rw [R.turn_inv]
  exact h _ v (by simpa using backward_ne e)

theorem join_clear (hX : R.L X) (haX : a ≠ X) (hbX : b ≠ X)
    (h : 239 < R.d X a b) (h' : R.d X a b < n) (h1 : R.Cln a X) (h2 : R.Cln X b) :
    R.Cln a b := by
  have hN := R.hN
  intro Z hZ h3 h4
  by_cases hZX : Z = X
  · subst hZX; exact h'
  by_cases c1 : 239 < R.d Z a X
  · have := R.glue_a hX hZ (Ne.symm hZX) haX hbX h3.symm h4.symm h c1
    have h5 := h1 Z hZ h3 hZX
    unfold d at *; rw [this]; exact h5
  by_cases c2 : 239 < R.d Z X b
  · have := R.glue_b hX hZ (Ne.symm hZX) haX hbX h3.symm h4.symm h c2
    have h5 := h2 Z hZ hZX h4
    unfold d at *; rw [this]; exact h5
  have := R.glue_c hX hZ (Ne.symm hZX) haX hbX h3.symm h4.symm h (by omega) (by omega)
  omega

theorem clear_adjacent (red : R.Strict g) (hx : R.L X) (big : 239 < R.turn g X) :
    R.Cln X (g • X) := by
  intro Z hz ne ne'
  by_contra! bad
  have h := R.hN
  obtain ⟨a,b⟩ := R.inner_read hx hz big ne ne' (by omega)
  have off : g • Z ≠ Z := by
    intro e
    have e' : g⁻¹ • Z = Z := by rw [inv_smul_eq_iff,e]
    rw [e] at a
    rw [e'] at b
    unfold d at bad; rw [← a,← b] at bad;omega
  have t := red Z hz off
  unfold turn d at t; rw [a,b] at t
  exact (not_le_of_gt t) bad

theorem Cln.move (h : R.Cln a b) (g : G) : R.Cln (g • a) (g • b) := by
  intro V hv ea eb
  have x : g⁻¹ • V ≠ a := fun e => ea (inv_smul_eq_iff.mp e)
  have y : g⁻¹ • V ≠ b := fun e => eb (inv_smul_eq_iff.mp e)
  have v := R.L_smul g⁻¹ _ hv
  have d := R.d_smul g v x.symm y.symm
  rw [smul_inv_smul] at d
  exact d.symm ▸ h _ v x y

theorem push_clear (h : R.Strict g) (hx : R.L X) (big : 239 < R.turn g X)
    (p : R.Ahead g X Z) (t : R.Cln X Z) : R.Ahead g X (g • Z) ∧ R.Cln X (g • Z) := by
  have ne := R.forward_ne big
  obtain ⟨a,_,e⟩ := R.extend_ahead (h.red R) hx big p (t.tight R)
  exact ⟨a,R.join_clear (R.L_smul g _ hx) ne.symm (fun q => p.1 (smul_left_cancel g q))
    (by rwa [e]) (by rw [e]; exact h X hx ne) (R.clear_adjacent h hx big) (t.move R g)⟩

end EB.Rot
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {X : OO S} {g : G}

theorem set_distance (V : Ln S) (X : OO S) (a : G) :
    ∃ t : G, t • (Sum.inr V : OO S) = .inr V ∧
      239 < (rot R hn).d (.inr V) X (.inl (t*a)) ∧ (rot R hn).d (.inr V) X (.inl (t*a)) ≤ 243 := by
  let k : ℤ := ((rot R hn).p (.inr V) X - (rot R hn).p (.inr V) (.inl a) + 243) / 4
  let t := sh (rp V) ^ k
  have t0 : t • (Sum.inr V : OO S) = .inr V := by
    have y := mkL_shift (rp_cur V) 1
    rw [mkL_rp,pow_one] at y
    have f : sh (rp V) ∈ MulAction.stabilizer G V := y
    exact congrArg Sum.inr (show t • V = V from (MulAction.stabilizer G V).zpow_mem f k)
  refine ⟨t,t0,?_⟩
  unfold Rot.d t
  rw [ticks]
  unfold k; omega

theorem clear_point (X : OO S) : ∃ a : G, (rot R hn).Cln X (.inl a) := by
  let P := fun i : ℕ => ∃ a : G, (rot R hn).E X (.inl a) = i
  obtain ⟨m,⟨a,rfl⟩,low⟩ := leastNat (P := P) ⟨_,1,rfl⟩
  refine ⟨a,?_⟩
  rintro _ ⟨V,rfl⟩ e _
  by_contra! gap
  obtain ⟨t,f,gt,lt⟩ := set_distance R hn V X a
  have hv : (rot R hn).L (.inr V) := ⟨_,rfl⟩
  have h1 := (rot R hn).E_split hv (Ne.symm e) (by simp : (Sum.inl a : OO S) ≠ .inr V) (by omega)
  have h2 := (rot R hn).E_split hv (Ne.symm e) (by simp) gt
  have h3 := (rot R hn).E_smul t (.inr V) (.inl a)
  rw [f] at h3
  change (rot R hn).E (.inr V) (.inl (t*a)) = _ at h3
  have h4 := low _ ⟨t*a,rfl⟩
  omega

theorem clear_end {U : OO S} (hX : (rot R hn).L X) (hU : (rot R hn).L U)
    (ne : U ≠ X) (ht : (rot R hn).Cln X U) :
    ∃ b : G, (rot R hn).Cln X (.inl b) ∧ (rot R hn).p X (.inl b) = (rot R hn).p X U := by
  obtain ⟨V,rfl⟩ := rot_L R hn hU
  obtain ⟨Y,rfl⟩ := rot_L R hn hX
  obtain ⟨a,ta⟩ := clear_point R hn (.inr V)
  obtain ⟨t,f,gt,lt⟩ := set_distance R hn V (.inr Y) a
  have tb := ta.move _ t
  rw [f] at tb
  refine ⟨t*a,(rot R hn).join_clear hU ne.symm (by simp) gt (by omega) ht tb,?_⟩
  exact (rot R hn).ps _ _ _ hU hX ne (by simp) (by simp) gt

theorem clear_front (red : (rot R hn).Strict g) (hX : (rot R hn).L X)
    (big : 239 < (rot R hn).turn g X) :
    ∃ b : G, (rot R hn).Cln X (.inl b) ∧ (rot R hn).Ahead g X (.inl b) := by
  obtain ⟨b,hb,p⟩ := clear_end R hn hX ((rot R hn).L_smul g X hX)
    ((rot R hn).forward_ne big) ((rot R hn).clear_adjacent red hX big)
  obtain ⟨_,rfl⟩ := rot_L R hn hX
  exact ⟨b,hb,by simp,p⟩
end EB
