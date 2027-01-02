import InfiniteBurnside.Even.Chain

/-! A representative with no nearly full turn to either endpoint.
All distances are quarter-laps, so N = 2 * n for the intended application. -/
namespace EB.Rot

variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

def Clear (a z : O) : Prop := ∀ X, R.L X → R.d X a z + τ < 2 * N

theorem pt_shift {z : O} (hz : ¬R.L z) (g : G) : ¬R.L (g • z) :=
  fun h => hz ((R.L_smul_iff g z).mp h)

theorem off_pt {a X : O} (ha : ¬R.L a) (hx : R.L X) : a ≠ X :=
  fun e => ha (e.symm ▸ hx)

theorem clear_of_cut {X u w : O} (hx : R.L X) (hu : ¬ R.L u) (hw : ¬ R.L w)
    (tu : R.Tight u X) (tw : R.Tight X w) (pos : 0 < R.d X u w)
    (sm : R.d X u w ≤ N + τ) : R.Clear u w := by
  intro Z hZ
  have hN := R.two_strong_lt
  by_cases h : Z = X
  · subst Z; omega
  have huX := R.off_pt hu hx
  have hwX := R.off_pt hw hx
  have huZ := R.off_pt hu hZ
  have hwZ := R.off_pt hw hZ
  have h1 := tu Z hZ huZ.symm h
  have h2 := tw Z hZ h hwZ.symm
  have tri := R.d_tri Z u X w
  by_contra hf
  have pu := R.ps Z X u hZ hx h huZ huX (by
    change τ < R.d Z X u; rw [d_comm]; omega)
  have pw := R.ps Z X w hZ hx h hwZ hwX (by change τ < R.d Z X w; omega)
  unfold d at pos; rw [pu,pw] at pos; omega

/-- One shift handles a threatening coordinate. If the old distance was
exactly a full turn, the shift is a flip on the b side. -/
theorem shift_near {X a b z : O} (hx : R.L X) (hz : z ≠ X)
    (ab : R.d X a b ≤ N) (bz : R.d X b z ≤ N)
    (bad : 2 * N ≤ R.d X a z + τ) :
    ∃ r ∈ R.H X, R.d X a (r • z) + R.d X a z = 2 * N ∧
        R.d X b (r • z) + R.d X b z = 2 * N := by
  have hN := R.two_strong_lt
  unfold d at *
  by_cases h : R.p X z ≤ R.p X a
  · refine ⟨R.ρ X ^ (1 : ℤ), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
    rw [R.p_pow hx hz]; omega
  · refine ⟨R.ρ X ^ (-1 : ℤ), Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _, ?_⟩
    rw [R.p_pow hx hz]; omega

theorem balanced_lift {a b z : O} (ha : ¬ R.L a) (hb : ¬ R.L b) (hz : ¬ R.L z)
    (ht : R.Tight a b) :
    ∃ δ ∈ R.D, R.Clear a (δ • z) ∧ R.Clear b (δ • z) := by
  classical
  have hx : ∃ k, ∃ δ ∈ R.D, R.Tight b (δ • z) ∧ R.E a (δ • z) = k := by
    obtain ⟨δ, hd, ht', _⟩ := R.exists_tight b z
    exact ⟨_, δ, hd, ht', rfl⟩
  obtain ⟨δ, hd, ht', he⟩ := Nat.find_spec hx
  have hN := R.two_strong_lt
  set y := δ • z
  have hy : ¬R.L y := R.pt_shift hz δ
  by_cases good : R.Clear a y
  · refine ⟨δ, hd, good, ?_⟩
    intro X hX
    have h := ht' X hX (R.off_pt hb hX).symm (R.off_pt hy hX).symm
    change R.d X b y + τ < 2 * N
    omega
  unfold Clear at good
  push_neg at good
  obtain ⟨X,hX,bad⟩ := good
  have aX := R.off_pt ha hX
  have bX := R.off_pt hb hX
  have yX := R.off_pt hy hX
  have ab := ht X hX aX.symm bX.symm
  have by' := ht' X hX bX.symm yX.symm
  have tri := R.d_tri X a b y
  obtain ⟨r,hr,ar,br⟩ := R.shift_near hX yX ab by' bad
  have split := (R.glue_tight hX aX bX (by omega) ab).mp ht
  have split' := (R.glue_tight hX bX yX (by omega) by').mp ht'
  have tw := split'.2.smul R r
  rw [R.H_fix hX hr] at tw
  have rd := R.D.mul_mem (R.H_le_D hX hr) hd
  have hw := R.pt_shift hy r
  have pos : 0 < R.d X a (r • y) := by
    by_contra h
    have tf := (R.glue_tight hX bX (R.off_pt hw hX) (by omega) (by omega)).mpr
      ⟨split.2.symm, tw⟩
    have minimal : Nat.find hx ≤ R.E a (r • y) := Nat.find_min' hx
      ⟨r*δ, rd, by rw [mul_smul]; exact tf, by rw [mul_smul]⟩
    have drop := R.orb_lt hX aX yX hr (by omega)
    omega
  refine ⟨r * δ, rd, ?_⟩
  rw [mul_smul]
  change R.Clear a (r • y) ∧ R.Clear b (r • y)
  exact ⟨R.clear_of_cut hX ha hw split.1 tw pos (by omega),
    R.clear_of_cut hX hb hw split'.1 tw (by omega) (by omega)⟩

end EB.Rot
