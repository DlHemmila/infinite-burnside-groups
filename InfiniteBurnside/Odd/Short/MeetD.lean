import InfiniteBurnside.Odd.Short.RayContact
import InfiniteBurnside.Odd.Short.SixWindowD

/-! A short comparison at d = 6. Display the runs from a and b. The
two caps concern the paths to the opposite back ends. They are the
geometric input, together with the strip block separating the ends. -/
set_option autoImplicit false
namespace Paths.Scene.Measure.SixWindow
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z : α}
    {L M : Line O} {a b c : G} {P D U : List A} {q : Int} {m : Nat}

/-- The last six with their position on the actual line. -/
theorem crossMark (d : O.d = 6)
    (six : Both6 O.pref L.V) (three : Keep3 O.pref L.V)
    (length : 15 ≤ m) (ph : L.Phase q)
    (display : O.pref (a⁻¹ * c) = P ++ wpow L.V m ++ D)
    (addr : L.vtx (q + (m : Int) * L.p) * S.ev D = c)
    (cap : ∃ i₀, ∀ i : Nat, i₀ ≤ i → ¬ Head P L.V (O.pref (a⁻¹ * M.back i)) 6) :
    Line.Shows M.back L (q + ((m : Int) - 6) * L.p) O.d c := by
  obtain ⟨i₀,h⟩ := cap
  refine ⟨ph.add _, i₀, fun i hi => ?_⟩
  have word : O.pref ((a⁻¹ * M.back i) * ((M.back i)⁻¹ * c)) = P ++ wpow L.V m ++ D := by
    rwa [show a⁻¹ * M.back i * ((M.back i)⁻¹ * c) = a⁻¹ * c by group]
  obtain ⟨T,t⟩ := (outside (i:=6) (j:=6) six three word (by omega)
    (by decide) (by decide)).resolve_left (h i hi)
  refine ⟨T,D,?_,?_⟩
  · rw [d,List.append_assoc]
    exact t.symm
  · rwa [d, Int.sub_mul, show q + ((m:Int) * L.p - 6 * (L.p:Int)) +
      ((6:Nat):Int) * L.p = q + (m:Int) * L.p by omega]

/-- A geometric display for the crossed cut. The six-lap cap has
to hold on paths to the opposite back end, with the same prefix. -/
def Crossing (L M : Line O) (a c : G) : Prop :=
  ∃ (q : Int) (m : Nat) (P D : List A), 15 ≤ m ∧ L.Phase q ∧
    O.pref (a⁻¹ * c) = P ++ wpow L.V m ++ D ∧
    L.vtx (q + (m:Int) * L.p) * S.ev D = c ∧
    ∃ i₀, ∀ i : Nat, i₀ ≤ i → ¬ Head P L.V (O.pref (a⁻¹ * M.back i)) 6

end Paths.Scene.Measure.SixWindow
