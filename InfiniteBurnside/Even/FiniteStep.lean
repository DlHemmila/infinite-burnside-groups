import InfiniteBurnside.Even.AxesAfter
import InfiniteBurnside.Even.Sect
/-! Axes pass to the next stage (`AxesAfter`). So the induction needs only one more
input, about the finite subgroups of the quotients. It is supplied in `Closure`. -/
namespace EB
variable {n : ℕ} {hn : 311 < n}

def FiniteStep (hn : 311 < n) : Prop :=
  ∀ A : Stage n, Reach hn A → FiniteInput (QQ A.rules hn) n

theorem FiniteStep.propagation (h : FiniteStep hn) : Propagation hn where
  finite := h
  axes A _ := axesAfter A.rules hn A.axes

theorem FiniteStep.infinite (h : FiniteStep hn) : Infinite (EOdd.Burnside n) :=
  h.propagation.infinite

end EB
