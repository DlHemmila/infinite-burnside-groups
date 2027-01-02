import InfiniteBurnside.Even.Closure
import InfiniteBurnside.Even.WindowLaw
import InfiniteBurnside.Even.Inh3
/-! The structure of the finite subgroups passes from stage to stage (`inheritance`).
So only the theorem on six conjugates is needed. It is supplied in `Complete`. -/
namespace EB
variable {n : ℕ} {hn : 311 < n}

theorem inheritance (div : 4 ∣ n) : Inherits hn := by
  intro A _ sm B
  exact ⟨brnQ A.rules hn div B sm⟩

theorem by_six (hn : 311 < n) (div : 4 ∣ n) (six : SixForStructures n) :
    Infinite (EOdd.Burnside n) :=
  infinite_from_structure (hn := hn) div (inheritance div) six

end EB
