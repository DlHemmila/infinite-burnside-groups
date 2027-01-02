import InfiniteBurnside.Even.Pivot
/-! Axes survive one quotient. This requires only the OLD rules
and the OLD existence of axes. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem Translates.inverse {g : G} (h : Translates S g) : Translates S g⁻¹ := by
  obtain ⟨f,hf,s,pos,e⟩ := h
  refine ⟨rvl f,hf.rvl,s,pos,?_⟩
  intro i
  rw [rvl_apply,rvl_apply,S.smul_inv,shift_inv e]
  congr 2
  omega

theorem reduced_axis {g : G} (red : (rot R hn).Reduced g) (ax : Axes S n)
    (live : (g : QQ R hn)^n ≠ 1) : Translates (newS R hn) (g : QQ R hn) := by
  by_cases tie : ∃ V, (rot R hn).L V ∧ (rot R hn).turn g V = 2 * n
  · obtain ⟨V,hV,t⟩ := tie
    exact half_axis R hn red hV t
  have strict : (rot R hn).Strict g :=
    fun V hV moved => lt_of_le_of_ne (red V hV moved) (fun e => tie ⟨V,hV,e⟩)
  obtain ⟨Y,hY,s,pos,move⟩ := later_lift R hn ax live
  by_contra bad
  have has := bad_lifts R hn bad (g := g) rfl hY.1 pos move
  obtain ⟨X,big⟩ := large_turn R hn live hY.1 pos move has
  unfold Rot.turn Rot.d at big
  by_cases gap : 239 < (rot R hn).p (.inr X) (g • Sum.inr X) -
      (rot R hn).p (.inr X) (g⁻¹ • Sum.inr X)
  · exact bad (forward_axis R hn strict X gap)
  have q := forward_axis R hn (strict.inv _) X (by rw [inv_inv]; omega)
  change Translates (newS R hn) (g : QQ R hn)⁻¹ at q
  exact bad (by simpa only [inv_inv] using q.inverse)

theorem axesAfter (ax : Axes S n) : Axes (newS R hn) n := by
  intro q live
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨δ,mem,red⟩ := (rot R hn).reduced_in_coset g
  have eq : (g : QQ R hn) = (↑(δ*g) : QQ R hn) := (Orb.qeq _).mpr ⟨δ,mem,rfl⟩
  rw [eq] at live ⊢
  exact reduced_axis R hn red ax live
end EB
