import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.Tail

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
namespace Paths.Scene.Measure
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {a b u : G} {L : Line O} {q : Int} {P Q : List A}

/-- Two routes to u read the same mark, at the same phase. -/
def Shared (L : Line O) (a b u : G) : Prop :=
  ∃ q P Q, Str O a u L q O.d P ∧ Str O b u L q O.d Q

theorem Shared.swap (s : Shared L a b u) : Shared L b a u := by
  obtain ⟨q,P,Q,f,g⟩ := s
  exact ⟨q,Q,P,g,f⟩

/-- Sharing a marked segment, not just a point, identifies the
departing tails. -/
theorem tails {T V : List A} (x : Str O a u L q O.d P) (y : Str O b u L q O.d Q)
    (hx : O.pref (a⁻¹*u) = P ++ (wpow L.V O.d ++ T))
    (hy : O.pref (b⁻¹*u) = Q ++ (wpow L.V O.d ++ V)) : T = V := by
  obtain ⟨_,_,ray⟩ := L.exists_ray u
  have f := O.pref_pref (a⁻¹*u)
  have g := O.pref_pref (b⁻¹*u)
  rw [hx,← List.append_assoc] at f
  rw [hy,← List.append_assoc] at g
  exact (ray.of_mark f x.phase (Line.end_of x.phase hx x.src)).2.trans
    (ray.of_mark g y.phase (Line.end_of y.phase hy y.src)).2.symm

theorem base_avoids (x : Str O a u L q O.d P) (y : Str O b u L q O.d Q) :
    ¬ (P ++ wpow L.V O.d <+: O.pref (a⁻¹*b)) := by
  obtain ⟨T,hx⟩ := x.word
  obtain ⟨V,hy⟩ := y.word
  have e := tails x y hx hy
  subst V
  rintro ⟨D,ab⟩
  have path := O.pref_pref (a⁻¹*b)
  rw [← ab] at path
  have eq : S.ev (P ++ wpow L.V O.d ++ T) =
      S.ev (P ++ wpow L.V O.d ++ D) * S.ev (O.pref (b⁻¹*u)) := by
    rw [List.append_assoc,← hx,ab,O.ev_pref,O.ev_pref,O.ev_pref]
    group
  exact Terminal.anchor L.lapV path (O.pref_pref _) eq ⟨Q,hy.symm⟩

/-- All prefix tests along a → b have the same answer for u and
for all sufficiently remote points on the forward end of L. -/
def SameExit (O : Old S) (a b x y : G) : Prop :=
  ∀ D, D <+: O.pref (a⁻¹*b) →
    (D <+: O.pref (a⁻¹*x) ↔ D <+: O.pref (a⁻¹*y))

private theorem match_prefix {D B M U W : List A} (base : ¬ (M <+: B))
    (l : M <+: U) (r : M <+: W) (d : D <+: B) (f : D <+: U) : D <+: W := by
  rcases List.prefix_or_prefix_of_prefix f l with short|long
  · exact short.trans r
  · exact (base (long.trans d)).elim

theorem Shared.eventual (s : Shared L a b u) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → SameExit O a b u (L.rev.back j) := by
  obtain ⟨q,P,Q,x,y⟩ := s
  obtain ⟨T,f⟩ := x.word
  have avoid := base_avoids x y
  have real : P ++ wpow L.V O.d <+: O.pref (a⁻¹*u) :=
    ⟨T,by rw [List.append_assoc,f]⟩
  obtain ⟨j₀,h⟩ := Line.to_end x.phase f x.src 0
  refine ⟨j₀,fun j hj => ?_⟩
  obtain ⟨r,_,lo,_,e⟩ := h j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have remote : P ++ wpow L.V O.d <+: O.pref (a⁻¹*L.rev.back j) :=
    ⟨wpow L.V k ++ L.Z,by rw [e,wpow_add,List.append_assoc,List.append_assoc]⟩
  exact fun _ d => ⟨match_prefix avoid real remote d,match_prefix avoid remote real d⟩

end Paths.Scene.Measure
