import InfiniteBurnside.Odd.Frame.BaseTile

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {x y a b c t v z : G} {L N : Line O}
    {k m n p j i : Nat} {r q : Int} {U V J T P F H D : List A}

theorem Str_as_block (s : Str O a b L q k P) : L.Block a b q k := by
  obtain ⟨T,h⟩ := s.word
  exact ⟨_,_,by rw [h,List.append_assoc],Line.end_of s.phase h s.src⟩

namespace Tile
variable (f : Tile O a b)

theorem front_bound (p : f.front i x) (hi : O.d ≤ i) (ray : f.L.IsRay x r U) :
    f.q + i*f.L.p ≤ r := by
  obtain ⟨D,w⟩ := p
  have e : O.pref (a⁻¹*x) = f.P ++ (wpow f.L.V i ++ D) := by rw [←w,List.append_assoc]
  have z := (Str.rev f.phase e f.src).mono hi
  obtain ⟨_,_,h⟩ := f.L.rev.exists_ray a
  have ray' : f.L.rev.rev.IsRay x r U := by rw [Line.rev_rev];exact ray
  have := ((Line.block_iff ray' h z.phase).mp (Str_as_block z)).1
  omega

theorem rear_bound (p : f.rear j y) (hj : O.d ≤ j) (ray : f.L.rev.IsRay y r U) :
    -r ≤ f.q + ((f.k:Int)-j)*f.L.p := by
  have := f.flip.front_bound (f.flip_front.mpr p) hj ray
  change -(f.q+f.k*f.L.p) + j*f.L.rev.p ≤ r at this
  rw [f.L.rev_p] at this
  rw [Int.sub_mul]
  omega

def offset (j : Nat) : Int := f.q + ((f.k:Int)-j)*f.L.p

theorem cross (r1 : f.rear j y) (l : f.front i x) (hi : i ≤ f.k) (hj : j ≤ f.k)
    (space : f.k + m ≤ i+j) (mark : O.d ≤ m) :
    f.L.Block y x (f.offset j) m := by
  obtain ⟨_,_,g⟩ := f.L.rev.exists_ray y
  obtain ⟨_,_,h⟩ := f.L.exists_ray x
  have low := f.rear_bound r1 (by omega) g
  have high := f.front_bound l (by omega) h
  have le := Int.mul_le_mul_of_nonneg_right
    (show (f.k:Int) - j + m ≤ i by omega) (show (0:Int) ≤ f.L.p by omega)
  rw [Int.add_mul] at le
  exact Line.bridge g h (f.phase.add _) low (by unfold Tile.offset; omega : f.offset j + m*f.L.p ≤ _) mark

def opens (s : Nat → G) (i : Nat) := ∃ p, ∀ j, p ≤ j → f.front i (s j)
def closes (s : Nat → G) (j : Nat) := ∃ p, ∀ i, p ≤ i → f.rear j (s i)

theorem opens_flip (s : Nat → G) : f.flip.opens s i ↔ f.closes s i := by
  simp only [opens,closes,f.flip_front]

theorem closes_flip (s : Nat → G) : f.flip.closes s i ↔ f.opens s i := by
  simp only [opens,closes,f.flip_rear]

theorem through {s : Nat → G} (r : f.closes s j) (l : f.front i x)
    (hi : i ≤ f.k) (hj : j ≤ f.k) (space : f.k + m ≤ i+j) (mark : O.d ≤ m) :
    Line.Shows s f.L (f.offset j) m x := by
  obtain ⟨p,g⟩ := r
  exact ⟨f.phase.add _,p,fun t h => f.cross (g t h) l hi hj space mark⟩

end Tile
end Paths.Scene.Measure
