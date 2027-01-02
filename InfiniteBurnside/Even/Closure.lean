import InfiniteBurnside.Even.Laps
import InfiniteBurnside.Even.LapRot
/-! The induction on the stages, with the structure `Brn` of the finite subgroups.
If this structure passes from each stage to the next one (`Inherits`, proved in `Final`)
and six conjugates behave well in every group that has it (`SixForStructures`, proved
in `Complete` for multiples of 8), then the group is infinite. -/
namespace EB
variable {n : ℕ}

noncomputable def TFree.structureOn {G : Type} [Group G] (tf : TFree G) (n : ℕ) :
    Brn G n := by
  classical
  exact {
    L := 1
    rk := fun x => if x = 1 then 0 else 1
    rk_le := by intro x; split <;> omega
    rk_conj := by intro g x; simp [mul_inv_eq_one]
    rk_zero := by intro x; simp
    Cp := fun _ _ _ => False
    cp_fin := fun h => h.elim
    cp_hom := fun h => h.elim
    cp_base := fun h => h.elim
    cp_top := fun h => h.elim
    cp_le := fun h => h.elim
    comp := by
      intro F fin ne
      exfalso; apply ne
      apply le_bot_iff.mp
      intro x m
      exact Subgroup.mem_bot.mpr (tf.finite fin m)
    ext := fun h => h.elim
    ext2 := fun h => h.elim
    cnj := fun h => h.elim
    exp := by intro x p; rw [tf x (isOfFinOrder_iff_pow_eq_one.mpr p),one_pow]
    law := by
      intro F fin x m w h
      rw [tf.finite fin m,tf.finite fin h]
      simp [Law]
    sep := fun _ fin _ m h => absurd (tf.finite fin m) h
  }

/-- A purely group-theoretic statement, with no path-system hypothesis. -/
def SixForStructures (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G], Brn G n → SixIn G

/-- The old finite structure is supplied. The new group, path system
and kernel are fixed. The statement is restricted to reachable groups. -/
def Inherits (hn : 311 < n) : Prop :=
  ∀ A : Stage n, Reach hn A → SmallOrbits A.space.S → Brn A.space.G n →
    Nonempty (Brn (QQ A.rules hn) n)

theorem Reach.structureOn {hn : 311 < n} (transfer : Inherits hn)
    {A : Stage n} (h : Reach hn A) : Nonempty (Brn A.space.G n) := by
  induction h with
  | start => exact ⟨Base.freeTF.structureOn n⟩
  | add r F X ih =>
    obtain ⟨B⟩ := ih
    exact transfer _ r (r.small hn) B

def LaterLaws (hn : 311 < n) : Prop :=
  ∀ A : Stage n, Reach hn A → ¬ TFree A.space.G →
    (rot A.rules hn).Half ∧ SixIn (QQ A.rules hn)

theorem LaterLaws.step {hn : 311 < n} (h : LaterLaws hn) : FiniteStep hn := by
  intro A r
  by_cases tf : TFree A.space.G
  · exact first_finite_input A.rules hn tf
  obtain ⟨half,six⟩ := h A r tf
  exact finite_after A.rules hn half (r.small hn) A.axes A.inputs six

theorem Inherits.laws {hn : 311 < n} (transfer : Inherits hn)
    (div : 4 ∣ n) (six : SixForStructures n) : LaterLaws hn := by
  intro A h _
  obtain ⟨B⟩ := h.structureOn transfer
  obtain ⟨B'⟩ := transfer A h (h.small hn) B
  exact ⟨concrete_half A.rules hn B div,six _ B'⟩

theorem infinite_from_structure {hn : 311 < n} (div : 4 ∣ n)
    (transfer : Inherits hn) (six : SixForStructures n) : Infinite (EOdd.Burnside n) :=
  (transfer.laws div six).step.infinite

end EB
