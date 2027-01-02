import InfiniteBurnside.Odd.Frame.MeetArms
import InfiniteBurnside.Odd.Frame.Burnside.Projection.Order
import InfiniteBurnside.Odd.Frame.UnitCorridor
import InfiniteBurnside.Odd.Frame.SceneReadings
import InfiniteBurnside.Odd.Frame.PeriodicTrim

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {x y a b c t v z : G} {L N : Line O}
    {k m n p j i : Nat} {r q : Int} {U V J T P F H D : List A}

/-- A phased block on a finite preferred base, keeping both tails. -/
structure Tile (O : Old S) (a b : G) where
  L : Line O
  q : Int
  k : Nat
  P : List A
  T : List A
  phase : L.Phase q
  word : O.pref (a⁻¹*b) = P ++ (wpow L.V k ++ T)
  src : L.vtx q = a * S.ev P

namespace Tile
variable (f : Tile O a b)
def front (j : Nat) (x : G) := f.P ++ wpow f.L.V j <+: O.pref (a⁻¹*x)
def rear (j : Nat) (x : G) := wpow f.L.V j ++ f.T <:+ O.pref (x⁻¹*b)

def flip : Tile O b a where
  L := f.L.rev
  q := -(f.q+f.k*f.L.p)
  k := f.k
  P := S.winv f.T
  T := S.winv f.P
  phase := f.L.rev_phase (f.phase.add _)
  word := by
    rw [reflect O a b,f.word]
    simp only [S.winv_append,S.winv_wpow,f.L.rev_V,List.append_assoc]
  src := (Str.rev f.phase f.word f.src).src

theorem track : Track f.L f.q f.k a b f.P.length f.T.length :=
  ⟨_,_,rfl,rfl,f.phase,f.word,f.src⟩

theorem str : Str O a b f.L f.q f.k f.P :=
  ⟨f.phase,⟨_,f.word⟩,f.src⟩

theorem front_base : f.front f.k b := ⟨_,by rw [f.word,List.append_assoc]⟩
theorem rear_base : f.rear f.k a := ⟨_,f.word.symm⟩

theorem inv_pre : S.winv V <+: S.winv U ↔ V <:+ U := by
  constructor
  · rintro ⟨W,e⟩
    exact ⟨S.winv W,by have g := congrArg S.winv e; rwa [S.winv_append,S.winv_winv,S.winv_winv] at g⟩
  · rintro ⟨W,e⟩
    exact ⟨S.winv W,by rw [←S.winv_append,e]⟩

theorem inv_end : S.winv V <:+ S.winv U ↔ V <+: U := by
  rw [← inv_pre (S:=S),S.winv_winv,S.winv_winv]

theorem flip_front : f.flip.front i x ↔ f.rear i x := by
  unfold front rear flip
  simp only [Line.rev_V,←S.winv_wpow,←S.winv_append,reflect O x b,inv_pre]

theorem flip_rear : f.flip.rear i x ↔ f.front i x := by
  unfold front rear flip
  simp only [Line.rev_V,←S.winv_wpow,←S.winv_append,reflect O a x,inv_end]

theorem less (le : i ≤ j) (v : f.front j x) : f.front i x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  exact List.IsPrefix.trans ⟨wpow f.L.V r,by rw [List.append_assoc,wpow_add]⟩ v

theorem lessR (le : i ≤ j) (v : f.rear j x) : f.rear i x :=
  f.flip_front.mp (f.flip.less le (f.flip_front.mpr v))

/-- Two complementary tests on a single run. -/
theorem split (h : Framed O) (a1 : 1 ≤ i) (a2 : 1 ≤ j) (space : i+j+O.e ≤ f.k+1) (x : G) :
    f.front i x ∨ f.rear j x := by
  have de : O.d = O.e+1 := rfl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : l+O.d ≤ f.k)
  have e : O.pref ((a⁻¹*x)*(x⁻¹*b)) =
      (f.P ++ wpow f.L.V l) ++ wpow f.L.V O.d ++ (wpow f.L.V r ++ f.T) := by
    rw [show (a⁻¹*x)*(x⁻¹*b)=a⁻¹*b by group,f.word,hr,wpow_add,wpow_add]
    simp only [List.append_assoc]
  rcases h _ f.L.lapV _ _ _ _ e with ⟨y,B,D,_,q⟩|⟨B,y,D,_,q⟩
  · left
    exact ⟨y::D,by rw [q,wpow_succ'];simp only [List.append_assoc]⟩
  · right
    apply f.lessR (show j ≤ r+1 by omega)
    exact ⟨D ++ [y],by rw [q,wpow_succ];simp only [List.append_assoc,List.singleton_append]⟩

variable {f} {g H : Tile O a b}
def Before (f g : Tile O a b) := ∃ J, g.P = f.P ++ wpow f.L.V f.k ++ J ∧
    f.T = J ++ wpow g.L.V g.k ++ g.T

theorem Before.flip (s : f.Before g) : g.flip.Before f.flip := by
  obtain ⟨J,l,r⟩ := s
  refine ⟨S.winv J,?_,?_⟩ <;>
    simp only [Tile.flip,l,r,S.winv_append,S.winv_wpow,Line.rev_V,List.append_assoc]

theorem Before.fwd (s : f.Before g) (e : g.front j x) : f.front f.k x := by
  obtain ⟨J,l,_⟩ := s
  obtain ⟨B,h⟩ := e
  exact ⟨J ++ wpow g.L.V j ++ B,by simp only [←h,l,List.append_assoc]⟩

theorem Before.bwd (s : f.Before g) (e : f.rear j x) : g.rear g.k x :=
  g.flip_front.mp (s.flip.fwd (f.flip_front.mpr e))

end Tile
end Paths.Scene.Measure
