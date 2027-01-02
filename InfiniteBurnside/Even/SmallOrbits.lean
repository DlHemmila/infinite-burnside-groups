import InfiniteBurnside.Even.Small
import InfiniteBurnside.Even.Section
/-! The small-point condition persists on the actual sequence of groups,
independently of the induction on finite subgroups. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

def SmallOrbits (S : PathSys G) : Prop :=
  ∀ F : Subgroup G, Finite F → ∃ y : G, ∀ u ∈ F, NB S y (u*y)

theorem circle_small (X : Ln S) :
    ∃ y : QQ R hn, ∀ z, AtCircle R hn X z → NB (newS R hn) y (z*y) := by
  obtain ⟨y,best⟩ := exists_near R (rp_cur X).1
  refine ⟨y,?_⟩
  rintro _ ⟨u,rfl,fix⟩
  have hX : (rot R hn).L (.inr X) := ⟨X,rfl⟩
  obtain ⟨r,mem,d⟩ := (rot R hn).orb_exists (o := .inl y) (c := .inl (u*y)) hX (by simp)
  have f : (r*u) • X = X := by
    rw [mul_smul,fix]
    exact Sum.inr.inj ((rot R hn).H_fix hX mem)
  have e : (u : QQ R hn) = (↑(r*u) : QQ R hn) :=
    (Orb.qeq (KD R hn)).mpr ⟨r,(rot R hn).H_le_D hX mem,rfl⟩
  rw [e]
  exact nb_new R hn best f (by rw [mul_assoc];exact d)

theorem SmallOrbits.after (old : SmallOrbits S) : SmallOrbits (newS R hn) := by
  intro K fin
  rcases finite_or_circle R hn K fin with ⟨F,hF⟩|⟨X,hX⟩
  · obtain ⟨y,hy⟩ := old F hF.1
    refine ⟨y,?_⟩
    intro z mem
    obtain ⟨u,m,rfl⟩ := hF.2.2.1 _ mem
    exact nb_old R hn (hy _ m)
  · obtain ⟨y,hy⟩ := circle_small R hn X
    exact ⟨y,fun z m => hy z (hX z m)⟩

theorem Reach.small {A : Stage n} (r : Reach hn A) : SmallOrbits A.space.S := by
  induction r with
  | start =>
    intro K fin
    refine ⟨1,?_⟩
    intro u m f c k line long hit
    have e : u = 1 := Base.noFinite fin m
    rw [e,one_mul,PathSys.path_self] at hit
    have := line.pos
    have l := hit.length_le
    rw [List.length_nil,length_seg] at l
    omega
  | add h F X ih => exact ih.after _ hn

end EB
