import InfiniteBurnside.Odd.Frame.WindowFive
import InfiniteBurnside.Odd.Frame.Cut

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

/-- A window of the periodic word on paths from a fixed end. Positions
are counted in the periodic word, and o aligns its origin with the path. -/
def Strip (ℓ : Line O) (a : Nat → G) (w : Int → A) (o l r : Int) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P T,
    ℓ.far i (a j) = P ++ sg w l r ++ T ∧
    (P.length:Int) = ℓ.W.length + (o + l - ℓ.pos i)

theorem Strip.transfer (s : Strip ℓ a w o l r) (ag : ℓ.Agree a b t)
    {x y : Int} (h : l ≤ x) (xy : x ≤ y) (h' : y ≤ r) (far : o+y ≤ t) :
    Strip ℓ b w o x y := by
  obtain ⟨j₀,u⟩ := s
  obtain ⟨j₁,f⟩ := ag.symm
  refine ⟨j₀+j₁,fun j hj => ?_⟩
  obtain ⟨i₀,k⟩ := u j (by omega)
  obtain ⟨i₁,g⟩ := f j (by omega)
  refine ⟨i₀+i₁,fun i hi => ?_⟩
  obtain ⟨P,T,e,len⟩ := k i (by omega)
  have a1 := length_sg w h
  have a2 := length_sg w xy
  rw [sg_split w h (show x ≤ r by omega),sg_split w xy h'] at e
  have eq : ℓ.far i (a j) = (P ++ sg w l x) ++ sg w x y ++ (sg w y r ++ T) := by
    simp only [e,List.append_assoc]
  obtain ⟨U,c⟩ := take_prefix (g i (by omega)) eq (by
    rw [List.length_append,List.length_append]
    unfold Line.idx
    omega)
  exact ⟨_,U,c,by rw [List.length_append];omega⟩

theorem Strip.letters (s : Strip ℓ a w o l r) (ρ : ℓ.Run Y)
    (ag : ℓ.Agree a Y.rev.back t) {u : Int} {k : Nat}
    (h1 : ρ.s ≤ u) (h2 : ρ.at (u+k) ≤ t) (h3 : o+l ≤ ρ.at u) (h4 : ρ.at (u+k) ≤ o+r) :
    seg Y.lab u k = seg w (ρ.at u - o) k := by
  obtain ⟨j₀, hr⟩ := ρ.read (by omega : ρ.s ≤ u + k) ag h2
  obtain ⟨j₁, hq⟩ := s
  obtain ⟨i₀, hr⟩ := hr (j₀ + j₁) (by omega)
  obtain ⟨i₁, hq⟩ := hq (j₀ + j₁) (by omega)
  obtain ⟨T, f⟩ := hr (i₀ + i₁ + ρ.i₁) (by omega)
  obtain ⟨Q, U, g, len⟩ := hq (i₀ + i₁ + ρ.i₁) (by omega)
  have n := ρ.len (i₀ + i₁ + ρ.i₁) (by omega)
  unfold Line.Run.at at *
  exact mid (f.symm.trans g) h1 (Int.le_refl _) (by omega) (by omega) (by omega)

theorem Strip.carrier (s : Strip ℓ a w o l r) (ρ : ℓ.Run Y) (hy : R.Cur Y.V)
    (ag : ℓ.Agree a Y.rev.back t) {x y : Int}
    (h1 : ρ.σ ≤ o+x) (h2 : o+y ≤ t) (h3 : l ≤ x) (h4 : y ≤ r) :
    Straight R w x y := by
  refine ⟨Y,ρ.s + o - ρ.σ,hy,fun i lo hi => ?_⟩
  let j := ρ.s + o - ρ.σ + i
  have e : ρ.at j - o = i := by unfold j Line.Run.at;omega
  have eq := s.letters ρ ag (u:=j) (k:=1)
    (by unfold j;omega) (by unfold j Line.Run.at;omega) (by omega)
    (by unfold j Line.Run.at;omega)
  rw [e,seg_succ,seg_succ] at eq
  exact (List.cons.inj eq).1

end Paths.Scene.Measure
