import InfiniteBurnside.Even.Balance

/-! Two-sided choice at an off-center fork. The path-specific inputs are
isolated in Flank and Gates. A point has one representative, a line has two
ends. "seen" means both ends reach a guard, "deep" means one reaches the
auxiliary cut. Projection values on both ends are equal. -/

namespace EB.Rot

variable {G O : Type} [Group G] [MulAction G O] {N τ θ err cut lap : ℕ}
  [cfg : RotParams τ θ err cut lap] (R : Rot G O N τ θ err cut lap)

structure Flank (a b : O) where
  seen : O → Prop
  deep : O → Prop
  old : O → Prop
  old_tie : ∀ X, old X → R.Tie a b X
  old_misses : ∀ X, old X → ¬seen X
  transfer : ∀ {X q}, R.L X → X ≠ q → seen X → τ < R.d X a q → seen q
  pt : ∀ {z}, ¬R.L z → deep z → seen z
  read : ∀ {X q}, old X → X ≠ q → deep q → R.p X q = R.p X b
  rigid : ∀ {X q}, R.L X → X ≠ q → deep q → N ≤ R.d X a q →
    ¬old X → ¬seen X → R.d X a b ≤ τ

variable {R}
structure Gates {a b : O} (A : R.Flank a b) (B : R.Flank b a) : Prop where
  cover : ∀ X, R.L X → A.seen X ∨ B.seen X
  fork : ∀ q, ¬R.L q → A.deep q ∨ B.deep q
  toRight : ∀ X, R.L X → ¬A.seen X → B.deep X
  toLeft : ∀ X, R.L X → ¬B.seen X → A.deep X

variable {a b z : O} {A : R.Flank a b} {B : R.Flank b a}

theorem Gates.symm (g : Gates A B) : Gates B A :=
  ⟨fun X l => (g.cover X l).symm, fun q h => (g.fork q h).symm, g.toLeft, g.toRight⟩

def Flank.Keeps (F : R.Flank a b) (q : O) : Prop :=
  F.seen q ∧ (∀ X, F.old X → R.p X q = R.p X b) ∧
    ∀ X, R.L X → N ≤ R.d X a q → F.old X ∨ F.seen X

/-- If the left alternative is blocked, every possible second
blocker is either after the first or forces the first to be seen. -/
theorem Gates.choose_left (g : Gates A B) (ha : ¬R.L a) (hb : ¬R.L b)
    (hz : ¬R.L z) (hit : A.deep z) : A.Keeps z ∨ B.Keeps z := by
  classical
  have hN := R.two_strong_lt
  have := cfg.separation
  by_cases ready : ∀ X, R.L X → N ≤ R.d X a z → A.old X ∨ A.seen X
  · exact Or.inl ⟨A.pt hz hit, fun _ t => A.read t (R.off_pt hz (A.old_tie _ t).1).symm hit, ready⟩
  push_neg at ready
  obtain ⟨X,hX,big,notold,miss⟩ := ready
  have xa := R.off_pt ha hX
  have xb := R.off_pt hb hX
  have xz := R.off_pt hz hX
  have sm := A.rigid hX xz.symm hit big notold miss
  have far : τ < R.d X b z := by have := R.d_tri X a b z; omega
  have right := (g.cover X hX).resolve_left miss
  have witness := g.toRight X hX miss
  right
  refine ⟨B.transfer hX xz.symm right far, ?_, ?_⟩
  · intro V old
    have tv := B.old_tie V old
    have ne : X ≠ V := fun e => B.old_misses V old (e ▸ right)
    have eq := B.read old ne.symm witness
    have bd : R.d V b X = N := by
      unfold d; rw [eq]; exact tv.2.2.2
    exact (R.glue_a hX tv.1 ne xb xz (R.off_pt hb tv.1) (R.off_pt hz tv.1)
      far (by omega)).trans eq
  · intro V hV dv
    by_cases old : B.old V
    · exact Or.inl old
    right
    by_contra mv
    have ne : X ≠ V := fun e => mv (e ▸ right)
    have vb := R.off_pt hb hV
    have vz := R.off_pt hz hV
    by_cases tail : τ < R.d V X z
    · have ex := R.ps V X z hV hX ne.symm vz xz tail
      exact mv (B.transfer hX ne right (by unfold d at *; rw [← ex]; exact far))
    have head : τ < R.d V b X := by
      by_contra small
      have := R.glue_c hX hV ne xb xz vb vz far (by omega) (by omega)
      omega
    have ev := R.glue_a hX hV ne xb xz vb vz far head
    have dv' : N ≤ R.d V b X := by unfold d at dv ⊢; rw [ev] at dv; exact dv
    have sm' := B.rigid hV ne.symm witness dv' old mv
    have left := (g.cover V hV).resolve_right mv
    exact miss (A.transfer hV ne.symm left (by have := R.d_tri V b a X; omega))

theorem Gates.choose (g : Gates A B) (ha : ¬R.L a) (hb : ¬R.L b)
    (hz : ¬R.L z) : A.Keeps z ∨ B.Keeps z := by
  rcases g.fork z hz with hit | hit
  · exact g.choose_left ha hb hz hit
  · exact (g.symm.choose_left hb ha hz hit).symm

end EB.Rot
