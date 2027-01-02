import InfiniteBurnside.Odd.Medium.Right93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

variable {n : Line O} {a₀ c₀ : G} {q : Int}

/-- A full lap cannot occur backwards anywhere on the same line, even off phase. -/
theorem no_reversed_lap (R : Ranks O) (n : Line O) {l r : Int} (lr : l ≤ r)
    (h : sg n.lab l r = L ++ S.winv n.V ++ M) : False := by
  let j := l + L.length
  have len := length_sg n.lab lr
  rw [h,List.length_append,List.length_append,S.length_winv,n.length_V] at len
  have e : seg n.rev.lab 0 n.p = seg n.lab j n.p := by
    rw [sg_split _ (show l ≤ j by unfold j;omega) (show j ≤ r by unfold j;omega),
      sg_split _ (show j ≤ j+n.p by omega) (show j+(n.p:Int) ≤ r by unfold j;omega),
      sg_eq_seg n.lab j n.p,←List.append_assoc] at h
    have f := length_sg n.lab (show l ≤ j by unfold j;omega)
    have b := (List.append_inj h (by
      rw [List.length_append,List.length_append,length_seg,S.length_winv,n.length_V];unfold j at *;omega)).1
    have a := (List.append_inj b (by unfold j at *;omega)).2
    change n.rev.V = _
    rw [n.rev_V,a]
  have labels : ∀ i, n.rev.lab i = n.lab (i+j) := by
    intro i
    obtain ⟨y,t,yl,yu,rfl⟩ := window (by have := n.p_pos;omega : 0 < (n.p:Int)) 0 i
    have m := seg_get e (x:=y) yl (by omega)
    have u := n.rev.per.add_mul y t
    rw [n.rev_p] at u
    rw [u, show y+t*(n.p:Int)+j = j+y+t*(n.p:Int) by omega,n.per.add_mul]
    rwa [Int.zero_add] at m
  obtain ⟨hp,u,hu⟩ := R.letters_phase labels
  have v : n.rev.V = n.V := by
    unfold Line.V
    rw [hp]
    apply seg_congr
    intro i _
    rw [labels,hu,n.per.add_mul]
  rw [n.rev_V] at v
  exact n.crossV.winv_ne n.lapV v

/-- Read a mark from the back, starting an arbitrary number of laps earlier. -/
theorem far_laps (d : O.d = 6) (ph : n.Phase q) (src : n.vtx q = a₀ * S.ev L)
    (w : O.pref (a₀⁻¹*c₀) = L ++ wpow n.V (6+k) ++ N) (r : Nat) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → n.pos i ≤ q + -(r:Int)*n.p ∧
      O.pref ((n.back i)⁻¹*c₀) =
        n.W ++ sg n.lab (n.pos i) (q + -(r:Int)*n.p) ++ wpow n.V (r+6+k) ++ N := by
  have g : O.pref (a₀⁻¹*c₀) = L ++ (wpow n.V O.d ++ (wpow n.V k ++ N)) := by
    rw [w,wpow_add,d];simp only [List.append_assoc]
  have pref := O.pref_pref (a₀⁻¹*c₀)
  rw [g,←List.append_assoc L] at pref
  obtain ⟨i₀,far⟩ := Line.far_of_mark pref ph (Line.end_of ph g src)
  let p := q + -(r:Int)*n.p
  refine ⟨i₀+(-p).toNat,fun i hi => ?_⟩
  have hp : n.pos i ≤ p := by have := n.pos_le i;omega
  have hx : p ≤ q + (O.d:Int)*n.p := by
    unfold p;rw [Int.neg_mul,d];have := Int.mul_nonneg (show 0 ≤ (r:Int) by omega) (show 0 ≤ (n.p:Int) by omega);omega
  refine ⟨hp,?_⟩
  have eq := (far i (by omega)).2
  unfold Line.far at eq
  rw [sg_split _ hp hx,n.sg_phase (ph.add (-(r:Int))) (r+6)
    (by rw [d,Int.neg_mul,Int.natCast_add,Int.add_mul];omega)] at eq
  rw [eq, wpow_add n.V (r+6) k]
  simp only [p,List.append_assoc]

theorem far_length (n : Line O) (a₀ : G) (m : Nat) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → n.W.length + m ≤ (O.pref ((n.back i)⁻¹*a₀)).length := by
  obtain ⟨e,V,ray⟩ := n.exists_ray a₀
  obtain ⟨i₀,reads⟩ := ray.reads
  refine ⟨i₀ + m + (-e).toNat,fun i hi => ?_⟩
  obtain ⟨le,eq⟩ := reads i (by omega)
  unfold Line.far at eq
  rw [eq,List.length_append,List.length_append]
  have := n.pos_le i
  have len := length_sg n.lab le
  omega
end Paths.Scene.Measure.Lap15
