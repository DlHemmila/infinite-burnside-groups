import InfiniteBurnside.Even.Flank
namespace EB.Rot
variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] {R : Rot G O N τ θ err cut lap}
variable {a b z X Z : O} {A : R.Flank a b} {B : R.Flank b a}

theorem clear_right {y : O} (ha : ¬R.L a) (hy : ¬R.L y) (hX : R.L X)
    (far : τ < R.d X a y) (clean : R.Clear a y) (hZ : R.L Z) (ne : Z ≠ X) :
    R.d Z X y + τ < 2*N := by
  have := R.two_strong_lt
  by_cases h : τ < R.d Z X y
  · have eq := R.glue_b hX hZ ne.symm (R.off_pt ha hX) (R.off_pt hy hX)
      (R.off_pt ha hZ) (R.off_pt hy hZ) far h
    have c := clean Z hZ
    unfold d at c ⊢; rwa [eq] at c
  · omega

theorem Flank.missed {y : O} (ha : ¬R.L a) (hy : ¬R.L y) (hX : R.L X)
    (see : A.seen X) (far : τ < R.d X a y) (hZ : R.L Z)
    (miss : ¬A.seen Z) (big : (τ + θ) < R.d Z a y) :
    X ≠ Z ∧ τ < R.d Z a X ∧ R.p Z y = R.p Z X := by
  have ne : X ≠ Z := fun e => miss (e ▸ see)
  have aX := R.off_pt ha hX
  have aZ := R.off_pt ha hZ
  have yX := R.off_pt hy hX
  have yZ := R.off_pt hy hZ
  by_cases h : τ < R.d Z a X
  · exact ⟨ne, h, R.glue_a hX hZ ne aX yX aZ yZ far h⟩
  by_cases h' : τ < R.d Z X y
  · have eq := R.ps Z X y hZ hX ne.symm yZ yX h'
    exact False.elim (miss (A.transfer hX ne see (by unfold d at far ⊢; rw [←eq]; exact far)))
  · have := R.glue_c hX hZ ne aX yX aZ yZ far (by omega) (by omega)
    omega

theorem Flank.rotate (ha : ¬R.L a) (hz : ¬R.L z) (hX : R.L X)
    (keep : A.Keeps z) (clean : R.Clear a z)
    (big : N < R.d X a z) {r : G} (hr : r ∈ R.H X) (sm : R.d X a (r • z) ≤ N) :
    A.Keeps (r • z) ∧ R.Clear a (r • z) := by
  have hN := R.energy_lt
  have aX := R.off_pt ha hX
  have zX := R.off_pt hz hX
  have hw := R.pt_shift hz r
  have wX := R.off_pt hw hX
  have far : τ < R.d X a z := by omega
  have see : A.seen X := by
    rcases keep.2.2 X hX (by omega) with ho | hs
    · have t := (A.old_tie X ho).2.2.2
      have e := keep.2.1 X ho
      unfold d at big t; rw [e] at big; omega
    · exact hs
  have far' : τ < R.d X a (r • z) := by
    rcases R.orb_dich hX hr with rfl | d
    · simpa using far
    have := d a z zX
    have := clean X hX
    omega
  refine ⟨⟨A.transfer hX wX.symm see far', ?_, ?_⟩, ?_⟩
  · intro V old
    have tv := A.old_tie V old
    have ev := keep.2.1 V old
    have bd : R.d V a z = N := by unfold d; rw [ev]; exact tv.2.2.2
    obtain ⟨ne,hv,eq⟩ := Flank.missed ha hz hX see far tv.1 (A.old_misses V old) (by omega)
    have eq' := R.glue_a hX tv.1 ne aX wX (R.off_pt ha tv.1) (R.off_pt hw tv.1) far' hv
    exact eq'.trans (eq.symm.trans ev)
  · intro V hV hv
    by_cases h : A.seen V
    · exact Or.inr h
    obtain ⟨ne,head,eq⟩ := Flank.missed ha hw hX see far' hV h (by omega)
    have eq' := R.glue_a hX hV ne aX zX (R.off_pt ha hV) (R.off_pt hz hV) far head
    exact keep.2.2 V hV (by unfold d at hv ⊢; rw [eq] at hv; rw [eq']; exact hv)
  · intro V hV
    by_cases ne : V = X
    · subst V; omega
    have av := R.off_pt ha hV
    have wv := R.off_pt hw hV
    by_cases h : τ < R.d V a X
    · have e := R.glue_a hX hV (Ne.symm ne) aX zX av (R.off_pt hz hV) far h
      have f := R.glue_a hX hV (Ne.symm ne) aX wX av wv far' h
      have c := clean V hV
      unfold d at c ⊢; rw [f]; rwa [e] at c
    by_cases j : τ < R.d V X (r • z)
    · have f := R.glue_b hX hV (Ne.symm ne) aX wX av wv far' j
      have w := R.H_fix hX hr
      have v' := R.L_smul r⁻¹ V hV
      have nv : r⁻¹ • V ≠ X := by
        intro e; apply ne; rw [←w,←e,smul_inv_smul]
      have c := clear_right ha hz hX far clean v' nv
      have e := R.d_smul r v' nv.symm (R.off_pt hz v')
      rw [smul_inv_smul,w] at e
      unfold d; rw [f]; change R.d V X (r • z) + τ < 2*N
      rwa [e]
    have := R.glue_c hX hV (Ne.symm ne) aX wX av wv far' (by omega) (by omega)
    omega

theorem Flank.tighten (ha : ¬R.L a) (hz : ¬R.L z) (keep : A.Keeps z)
    (clean : R.Clear a z) : ∃ δ ∈ R.D, R.Tight a (δ • z) ∧ A.Keeps (δ • z) := by
  induction hE : R.E a z using Nat.strong_induction_on generalizing z with
  | _ m ih =>
  by_cases h : R.Tight a z
  · exact ⟨1, Subgroup.one_mem _, by simpa using h, by simpa using keep⟩
  · unfold Tight at h; push_neg at h
    obtain ⟨X, hx, h1, h2, hi⟩ := h
    obtain ⟨r, hr, sm⟩ := R.orb_exists (o := a) hx h2.symm
    have drop := R.orb_lt hx h1.symm h2.symm hr (by omega)
    obtain ⟨k,c⟩ := Flank.rotate ha hz hx keep clean hi hr sm
    obtain ⟨δ, d, t, f⟩ := ih _ (by omega) (R.pt_shift hz r) k c rfl
    exact ⟨δ*r, R.D.mul_mem d (R.H_le_D hx hr), by rwa [mul_smul], by rwa [mul_smul]⟩

/-- The group-theoretic conclusion of the fork argument, before reading
the decorated quotient paths. No condition on the third point's lift. -/
theorem Gates.tight_choice (g : Gates A B) (ha : ¬R.L a) (hb : ¬R.L b)
    (hz : ¬R.L z) (ht : R.Tight a b) :
    ∃ δ ∈ R.D, (R.Tight a (δ • z) ∧ A.Keeps (δ • z)) ∨
                 (R.Tight b (δ • z) ∧ B.Keeps (δ • z)) := by
  obtain ⟨r,hr,cl,cr⟩ := R.balanced_lift ha hb hz ht
  have hw := R.pt_shift hz r
  rcases g.choose ha hb hw with k | k
  · obtain ⟨δ,d,f⟩ := Flank.tighten ha hw k cl
    exact ⟨δ*r,R.D.mul_mem d hr, Or.inl (by rwa [mul_smul])⟩
  · obtain ⟨δ,d,f⟩ := Flank.tighten hb hw k cr
    exact ⟨δ*r,R.D.mul_mem d hr, Or.inr (by rwa [mul_smul])⟩
end EB.Rot
