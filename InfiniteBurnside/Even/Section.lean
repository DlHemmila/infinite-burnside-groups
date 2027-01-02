import InfiniteBurnside.Even.FiniteStep
/-! Interface to the actual quotient. For any finite subgroup, the
alternative about a finite transversal gives either an injective lift
or one circle for all its elements. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

def AtCircle (X : Ln S) (z : QQ R hn) : Prop :=
  ∃ g : G, (g : QQ R hn) = z ∧ g • X = X

def LiftOf (K : Subgroup (QQ R hn)) (F : Subgroup G) : Prop :=
  Finite F ∧ (∀ x ∈ F, (x : QQ R hn) ∈ K) ∧ (∀ z ∈ K, ∃ x ∈ F, (x : QQ R hn) = z) ∧
    ∀ x ∈ F, (x : QQ R hn) = 1 → x = 1

theorem kernel_one {u : G} : (u : QQ R hn) = 1 ↔ u ∈ KD R hn := by
  constructor
  · intro e
    obtain ⟨δ,d,r⟩ := (Orb.qeq (KD R hn) (g := 1) (g' := u)).mp e.symm
    rw [mul_one] at r
    exact r ▸ d
  · intro m
    exact ((Orb.qeq (KD R hn) (g := 1) (g' := u)).mpr ⟨u,m,mul_one u⟩).symm

theorem finite_or_circle (K : Subgroup (QQ R hn)) (fin : Finite K) :
    (∃ F : Subgroup G, LiftOf R hn K F) ∨ (∃ X : Ln S, ∀ z ∈ K, AtCircle R hn X z) := by
  classical
  let U := K.comap (QuotientGroup.mk' (KD R hn))
  have ker : (rot R hn).D ≤ U := by
    intro δ mem
    change (δ : QQ R hn) ∈ K
    rw [(kernel_one R hn).mpr (show δ ∈ KD R hn from mem)]
    exact K.one_mem
  letI := Fintype.ofFinite K
  choose p hp using fun k : K => QuotientGroup.mk_surjective k.val
  have cov : ∀ u ∈ U, ∃ g ∈ Finset.univ.image p, ∃ δ ∈ (rot R hn).D, u = δ * g := by
    intro u hu
    let k : K := ⟨u,hu⟩
    refine ⟨p k, Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,?_⟩
    obtain ⟨δ,mem,e⟩ := (Orb.qeq (KD R hn) (g := p k) (g' := u)).mp (hp k)
    exact ⟨δ,mem,e.symm⟩
  have free : ∀ g : G, g • (Sum.inl (1 : G) : OO S) = Sum.inl 1 → g = 1 := by
    intro g e
    have s : g * 1 = 1 := Sum.inl.inj e
    rwa [mul_one] at s
  rcases (rot R hn).sect ker _ cov free with ⟨F,sub,disj,h⟩|⟨_,⟨X,rfl⟩,h⟩
  · left
    have one : ∀ x ∈ F, (x : QQ R hn) = 1 → x = 1 :=
      fun x m e => disj x ((kernel_one R hn).mp e) m
    let incl : F → K := fun x => ⟨x.val,sub x.property⟩
    have inj : Function.Injective incl := by
      intro a b e
      have u : (a.val : QQ R hn) = b.val := congrArg Subtype.val e
      apply Subtype.ext
      apply mul_inv_eq_one.mp
      apply one _ (F.mul_mem a.property (F.inv_mem b.property))
      change QuotientGroup.mk' (KD R hn) _ = 1
      rw [map_mul,map_inv]
      exact mul_inv_eq_one.mpr u
    refine ⟨F,Finite.of_injective incl inj,fun _ m => sub m,?_,one⟩
    intro z hz
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨δ,d,e⟩ := h u hz
    exact ⟨δ*u,e,((Orb.qeq (KD R hn)).mpr ⟨δ,d,rfl⟩).symm⟩
  · right
    refine ⟨X,?_⟩
    intro z hz
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨δ,d,e⟩ := h u hz
    exact ⟨δ*u,((Orb.qeq (KD R hn)).mpr ⟨δ,d,rfl⟩).symm,Sum.inr.inj e⟩

end EB
