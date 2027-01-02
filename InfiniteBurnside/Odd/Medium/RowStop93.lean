import InfiniteBurnside.Odd.Medium.RowBase93

/-! A successor of P before the next copy would repeat the same gate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Gates.L15
open Clock
local notation "G" => law97.law
variable {N Z : Type} {T : Tree N Z} {z u : Z} {B E v s p : Int} {h : N → N} {J P H R : N}
  {k i j : Nat} {f : Nat → State N}

theorem diff (a b : Nat) (h : b = a+1) : ThreeGates.amended a ≠ ThreeGates.amended b := by
  intro e
  apply ThreeGates.amended_free a 1 (by decide)
  intro j hj
  obtain rfl : j=0 := by omega
  rwa [h] at e

theorem which (l : List Int) (p : Int) : law97.law.g l p = 15 ∨ law97.law.g l p = 20 ∨ law97.law.g l p = 25 := by
  simp only [law97,Three.law,three]
  split
  · exact .inl rfl
  · split <;> decide

namespace Row
variable [Good3 T law97] (D : Row T z s p v B E h H P)
include D

theorem following (C : Chain T G z k f) (ej : (f j).line = P) (hj : j ≤ k)
    (ei : (f i).line = H) (_ij : i < j) {l : Nat} (il : i < l) (lj : l ≤ j) :
    Good T G z B E v (f l).line ∧ s-v+15*p < low T (f l).line := by
  have pre := C.mono il (Nat.le_trans lj hj)
  rw [ei] at pre
  have le : low T (f l).line ≤ s+15*p := by
    rw [← D.lp,← ej]; by_cases e : l=j
    · rw [e];omega
    · exact Int.le_of_lt (C.mono (by omega) hj)
  have on := C.on (i:=l) (by omega)
  have vis : B < T.σ (f l).line := by
    rcases D.ordinary with ⟨g,_⟩|⟨V,_⟩
    · have := C.sigma il (Nat.le_trans lj hj)
      rw [ei] at this; exact Int.lt_trans g.1 this
    · exact V.only _ on (by change low T _ ≤ _;have := D.room;have := D.pos;have := D.fit;omega)
        (fun e => by rw [e] at pre;omega)
  have g : Good T G z B E v (f l).line := ⟨vis,on,by change low T _ + v ≤ _;have := D.room;omega⟩
  refine ⟨g,?_⟩
  rcases D.ordinary with ⟨g',e⟩|⟨V,_⟩
  · have := D.shift.lo g'
    rw [e] at this; change low T P = low T H + v at this
    rw [D.lp] at this; change low T H < low T (f l).line at pre;omega
  · apply Int.lt_of_not_ge;intro lt
    refine T.only (f l).line H (low T (f l).line) 0 (fun e => by rw [e] at pre;omega)
      (swap on (down D.first lt)) (by decide) ?_ ?_
    · have := T.start (f l).line;have := T.start H;have := V.lo;omega
    · rw [D.six,low_eq];have := T.p_pos (f l).line;omega

theorem adjacent (C : Chain T G z k f) (ej : (f j).line = P) (hj : j ≤ k)
    (ei : (f i).line = H) (ij : i < j) :
    cnt (f j).past p = cnt (f i).past p + 1 := by
  have aux : ∀ l, i < l → l ≤ j → cnt (f l).past p = cnt (f i).past p + 1 := by
    intro l
    induction l with
    | zero => intro;omega
    | succ m ih =>
      intro im mj
      have ex : (f (m+1)).past = T.p (f m).line :: (f m).past := by rw [C.next m (by omega)];rfl
      rw [ex]
      by_cases eq : m=i
      · rw [eq,ei,D.hp,cnt_step (Int.le_refl _),if_pos rfl]
      have a := (D.following C ej hj ei ij (l:=m) (by omega) (by omega)).2
      have b := C.mono (i:=m) (j:=j) (by omega) hj
      rw [ej] at b
      have lt := D.small _ (C.on (i:=m) (by omega)) a (by rw [←D.lp];exact b)
      rw [cnt_step (Int.le_of_lt lt),if_neg (by omega),Nat.add_zero];exact ih (by omega) (by omega)
  exact aux j ij (Nat.le_refl _)

theorem high_back (V : Veiled T law97 z B E v h H P)
    (C : Chain T G z k f) (e0 : (f 0).line = H) (lk : 0 < k)
    (g : Good T G z B E v (f 1).line) :
    T.agree (T.e (T.rev (h (f 1).line))) (T.e P) (T.cut P 20) := by
  have gg : gate T G (f 0) = T.cut H 25 := by rw [C.first,e0];unfold gate;exact congrArg _ (three_first _)
  have b := (C.step 0 lk).back.2 (by unfold behind;rw [gg,e0];exact D.endH)
  rw [e0,gg] at b
  exact down (V.back _ g b) (by change T.cut P 20 ≤ T.cut H 25+v;unfold Tree.cut;rw [D.pa,D.pp,D.hp];have := D.lowH;omega)

/-- Even in the partly hidden case, the first successor and the successor of
P correspond. The full row need not occur a second time. -/
theorem stop_next (C : Chain T G z k f) (ej : (f j).line = P) (hj : j < k)
    (le : low T (f (j+1)).line < s+15*p+v) : False := by
  obtain ⟨i,ij,ei,_⟩ := D.index C ej (by omega)
  have c := C.on (i:=j+1) (by omega)
  have lt : s+15*p < low T (f (j+1)).line := by
    rw [←D.lp,← ej];exact C.mono (by omega) (by omega)
  have vs : B+v < T.σ (f (j+1)).line := by
    apply Int.lt_of_not_ge;intro x
    exact T.only P (f (j+1)).line (low T P) 9 (fun e => by rw [←e,D.lp] at lt;omega)
      (swap D.gp.2.1 (down c (by rw [D.lp];exact Int.le_of_lt lt))) (by decide)
      (by rw [D.pa,D.pp];have := D.clear;omega) (by rw [low_eq,D.six];omega)
  obtain ⟨m,r,g⟩ := D.shift.back _ vs c (by change low T _ ≤ _;have := D.room;omega)
  have mm : low T (f (j+1)).line = low T m + v := by rw [←r];exact D.shift.lo g
  have mn : m ≠ H := by
    intro e
    rcases D.ordinary with ⟨_,e'⟩|⟨V,_⟩
    · rw [e,e'] at r;rw [←r,D.lp] at lt;omega
    · have := g.1;rw [e] at this;have := V.lo;have := T.start H;omega
  have sm := D.small m g.2.1 (by omega) (by omega)
  obtain ⟨l,lj,el⟩ := C.initial D.lag g.2.1 j (by omega) (by rw [ej];change low T m ≤ low T P;rw [D.lp];omega)
  have il : i < l := by
    apply Nat.lt_of_not_ge;intro li
    by_cases e : i=l
    · exact mn (by rw [←el,←ei,e])
    have pre := C.mono (i:=l) (j:=i) (by omega) (by omega)
    rw [el,ei] at pre
    rcases D.ordinary with ⟨g',e'⟩|⟨V,_⟩
    · have := D.shift.lo g';rw [e'] at this; change low T P = low T H + v at this
      rw [D.lp] at this; change low T m < low T H at pre;omega
    · have := C.sigma (i:=l) (j:=i) (by omega) (by omega)
      rw [el,ei] at this;have := g.1;have := V.lo;have := T.start H;omega
  obtain ⟨g',gt⟩ := D.following C ej (by omega) ei ij (l:=i+1) (by omega) (by omega)
  have same : i+1=l := by
    apply Classical.byContradiction;intro ne
    have lt' := C.mono (i:=i+1) (j:=l) (by omega) (by omega)
    rw [el] at lt';change low T (f (i+1)).line < low T m at lt'
    have b : low T (h (f (i+1)).line) = low T (f (i+1)).line+v := D.shift.lo g'
    obtain ⟨y,hy,ey⟩ := C.initial D.lag (K:=h (f (i+1)).line)
      (by change T.agree _ _ (low T _);rw [b];exact (D.shift.move _ g').2.2.2)
      (j+1) (by omega) (show low T _ ≤ low T _ by omega)
    have jy : j<y := C.lt_of (by omega) (by rw [ey,ej];change low T _ < low T _;rw [D.lp];omega)
    obtain rfl : y=j+1 := by omega
    rw [ey] at mm;omega
  rw [←same] at el
  have rr : h (f (i+1)).line = (f (j+1)).line := by rw [el,r]
  have adj := D.adjacent C ej (by omega) ei ij
  rcases D.ordinary with ⟨gH,eH⟩|⟨V,_⟩
  · have same' := C.pair D.lag D.sh D.twin (i:=i) (j:=j) (by omega) hj (by rw [ei];exact gH) g'
      (by rw [ei,ej];exact eH) rr (r:=p) (by rw [ei,D.hp]) (by rw [ej,D.pp])
      (by rw [←r,(D.shift.move _ g).2.2.1];omega)
    exact diff _ _ adj same'
  · have i0 : i=0 := by
      have on0 := C.root.on
      have h0 := D.hidden_root V _ on0 (by rw [←D.lp,←ej];exact Int.le_of_lt (C.mono (by omega) (by omega))) C.root.root
      by_cases e : i=0
      · exact e
      · have := C.mono (i:=0) (j:=i) (by omega) (by omega)
        rw [ei,h0] at this;omega
    subst i
    have b := D.high_back V C ei (by omega) g'
    rw [rr] at b
    rw [C.first] at adj
    have lo : law97.law.g (f j).past p = 15 := gate_two (A:=law97) adj
    refine (C.step j hj).back.1 ?_ ?_
    · unfold behind gate;rw [ej,D.pp,lo]; exact D.gp.2.1
    · rw [ej];exact down b (T.cut_mono _ (by decide : (15:Int) ≤ 20))

end Row
end Gates.L15
