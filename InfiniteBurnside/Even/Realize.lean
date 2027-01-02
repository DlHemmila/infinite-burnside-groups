import InfiniteBurnside.Even.Fusion
/-! The normalizer model descends from the old group assuming only
the geometric half-turn law. No six-conjugate condition on the new
group is used here. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem finite_normal {F : Subgroup G} (fin : Finite F) (g : G)
    (h : ∀ w ∈ F, g*w*g⁻¹ ∈ F) : ∀ w, w ∈ F ↔ g*w*g⁻¹ ∈ F := by
  let p : F → F := fun x => ⟨g*x.val*g⁻¹,h x.val x.property⟩
  have inj : Function.Injective p := by
    intro a b e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e :
       g*a.val*g⁻¹ = g*b.val*g⁻¹)))
  refine fun w => ⟨h w,fun m => ?_⟩
  obtain ⟨a,e⟩ := Finite.surjective_of_injective inj ⟨_,m⟩
  have u : g*a.val*g⁻¹ = g*w*g⁻¹ := congrArg Subtype.val e
  exact (show a.val = w from mul_left_cancel (mul_right_cancel u)) ▸ a.property

theorem realize_after (hh : (rot R hn).Half) (sm : SmallOrbits S) (old : FiniteInput G n)
    (K : Subgroup (QQ R hn)) (fin : Finite K) (t : QQ R hn) (norm : ∀ k, k ∈ K ↔ t*k*t⁻¹ ∈ K) :
    ∃ c : QQ R hn, IsOfFinOrder c ∧ ∀ k ∈ K, t*k*t⁻¹ = c*k*c⁻¹ := by
  by_cases finite_t : IsOfFinOrder t
  · exact ⟨t,finite_t,fun _ _ => rfl⟩
  obtain ⟨F,hF⟩ := normalizer_lifts R hn fin finite_t norm
  let π := QuotientGroup.mk' (KD R hn)
  have exist (a : F) : ∃ b ∈ F, π b = t * π a.val * t⁻¹ :=
    hF.2.2.1 _ ((norm _).mp (hF.2.1 _ a.property))
  choose b mb eb using exist
  obtain ⟨g,move⟩ := partial_fusion R hn hh sm hF.1 (fun a : F => a.val) b
    (fun a => a.property) mb t (fun a => (eb a).symm)
  have incl (u : G) (mem : u ∈ F) : g*u*g⁻¹ ∈ F := by
    exact (move ⟨u,mem⟩).symm ▸ mb ⟨u,mem⟩
  obtain ⟨c,hc,act⟩ := old.model F hF.1 g (finite_normal hF.1 g incl)
  refine ⟨π c,isOfFinOrder_iff_pow_eq_one.mpr ⟨n,by omega,by rw [← map_pow,hc,map_one]⟩,?_⟩
  intro k m
  obtain ⟨u,mem,rfl⟩ := hF.2.2.1 _ m
  let a : F := ⟨u,mem⟩
  change t * π a.val * t⁻¹ = π c * π a.val * (π c)⁻¹
  rw [← eb a,← move a,(act _ a.property).2,map_mul,map_mul,map_inv]

def SixIn (G : Type) [Group G] : Prop :=
  ∀ K : Subgroup G, Finite K → ∀ t w : G, (∀ i : ℕ, i < 6 → (t ^ i)⁻¹ * w * t ^ i ∈ K) →
      ∀ j : ℤ, (t ^ j)⁻¹ * w * t ^ j ∈ K

theorem finite_after (hh : (rot R hn).Half) (sm : SmallOrbits S) (ax : Axes S n)
    (old : FiniteInput G n) (six : SixIn (QQ R hn)) : FiniteInput (QQ R hn) n :=
  LocalControl.to_input ⟨six,realize_after R hn hh sm old⟩ (fun _ f => torsion_after R hn ax f)

end EB
