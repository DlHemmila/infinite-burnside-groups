import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-! Orbits of a normal subgroup, with the action of the quotient. -/
namespace EB
variable {G : Type} [Group G] (D : Subgroup G) {α β : Type} [MulAction G α] [MulAction G β]

def orbSet (α : Type) [MulAction G α] : Setoid α where
  r x y := ∃ δ ∈ D, δ • x = y
  iseqv := ⟨fun x => ⟨1, D.one_mem, one_smul _ _⟩,
    fun ⟨δ, h, e⟩ => ⟨δ⁻¹, D.inv_mem h, by rw [← e, inv_smul_smul]⟩,
    fun ⟨δ, h, e⟩ ⟨δ', h', e'⟩ => ⟨δ' * δ, D.mul_mem h' h, by rw [mul_smul, e, e']⟩⟩

def Orb (α : Type) [MulAction G α] : Type := Quotient (orbSet D α)
def Orb.mk (x : α) : Orb D α := Quotient.mk (orbSet D α) x

theorem Orb.eq {x y : α} : Orb.mk D x = Orb.mk D y ↔ ∃ δ ∈ D, δ • x = y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem Orb.smul {δ : G} (h : δ ∈ D) (x : α) : Orb.mk D (δ • x) = Orb.mk D x := ((Orb.eq D).mpr ⟨δ, h, rfl⟩).symm
theorem Orb.ind {p : Orb D α → Prop} (h : ∀ x, p (Orb.mk D x)) (q : Orb D α) : p q := Quotient.ind h q

variable [hD : D.Normal]

instance : MulAction (G ⧸ D) (Orb D α) where
  smul := Quotient.map₂ (fun g x => g • x) (by
    rintro g g' h x x' ⟨δ, hδ, rfl⟩
    have h : g⁻¹ * g' ∈ D := QuotientGroup.leftRel_apply.mp h
    refine ⟨g * (g⁻¹ * g') * δ * g⁻¹, ?_, by simp only [mul_smul, inv_smul_smul, smul_inv_smul]⟩
    have := hD.conj_mem _ (D.mul_mem h hδ) g
    simpa [mul_assoc] using this)
  one_smul := by rintro ⟨x⟩; exact congrArg (Orb.mk D) (one_smul G x)
  mul_smul := by rintro ⟨g⟩ ⟨h⟩ ⟨x⟩; exact congrArg (Orb.mk D) (mul_smul g h x)

theorem Orb.act (g : G) (x : α) : ((g : G ⧸ D) • Orb.mk D x : Orb D α) = Orb.mk D (g • x) := rfl

/-- A map that commutes with the subgroup. -/
def Orb.map (f : α → β) (hf : ∀ δ ∈ D, ∀ x, f (δ • x) = δ • f x) : Orb D α → Orb D β :=
  Quotient.map f (by rintro x _ ⟨δ, h, rfl⟩; exact ⟨δ, h, (hf δ h x).symm⟩)

theorem Orb.qeq {g g' : G} : (g : G ⧸ D) = g' ↔ ∃ δ ∈ D, δ * g = g' := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    exact ⟨g * (g⁻¹ * g') * g⁻¹, hD.conj_mem _ h g, by group⟩
  · rintro ⟨δ, h, rfl⟩
    have := hD.conj_mem _ h g⁻¹; simpa [mul_assoc] using this

end EB
