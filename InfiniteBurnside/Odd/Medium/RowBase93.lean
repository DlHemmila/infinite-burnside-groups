import InfiniteBurnside.Odd.Medium.Part97

/-! Two consecutive longest runs in a row. All coordinates except the first
numbered cut on H are in the original numbering of the later period. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Gates.L15
open Clock
local notation "G" => law97.law
variable {N Z : Type} {T : Tree N Z} {z u : Z} {B E v s p : Int} {h : N → N} {J P H R : N}
  {k i j : Nat} {f : Nat → State N}

abbrev low (T : Tree N Z) (n : N) := L T G n
abbrev counted (T : Tree N Z) (z : Z) (n : N) := T.agree z (T.e n) (low T n)
theorem low_eq (T : Tree N Z) (n : N) : low T n = T.a n + 15 * T.p n := rfl

structure Row (T : Tree N Z) (z : Z) (s p v B E : Int) (h : N → N) (H P : N) : Prop where
  six : T.d = 6
  lag : Lag T G
  sh : Sharp T 5
  shift : Shift T G z B E v h
  twin : Twin T law97 z B E v h
  fit : 15*p ≤ v
  room : s + 15*p + v ≤ E
  clear : B ≤ s-v+9*p
  pa : T.a P = s
  pp : T.p P = p
  gp : Good T G z B E v P
  stop : ¬ T.agree z (T.e P) (s+16*p)
  hp : T.p H = p
  endH : ¬ T.agree z (T.e H) (T.cut H 25)
  first : T.agree z (T.e H) (s-v+15*p)
  start : ∃ r : Int, 0 ≤ r ∧ T.cut H r = s-v+9*p
  dep : T.D z ≤ s-v+10*p
  ordinary : (Good T G z B E v H ∧ h H = P) ∨
    (Veiled T law97 z B E v h H P ∧ s-v-5*p ≤ T.a H)
  small : ∀ m, counted T z m → s-v+15*p < low T m → low T m < s+15*p → T.p m < p

namespace Row
variable (D : Row T z s p v B E h H P)
include D
theorem pos : 0 < p := D.pp ▸ T.p_pos P
theorem lp : low T P = s+15*p := by rw [low_eq,D.pa,D.pp]
theorem top : T.a H ≤ s-v+9*p := by
  obtain ⟨r,a,b⟩ := D.start
  have := T.cut_mono H a
  rw [b] at this; unfold Tree.cut at this; omega
theorem lowH : T.a H ≥ s-v-5*p := by
  rcases D.ordinary with ⟨g,e⟩|d
  · have m := (D.shift.move _ g).2.1
    rw [e,D.pa] at m; have := D.pos; omega
  · exact d.2

theorem visible_after (m : N) (on : counted T z m) (gt : s-v+15*p < low T m) :
    s-v+9*p < T.σ m ∨ H = m := by
  by_cases e : H = m
  · exact .inr e
  obtain ⟨r,a,b⟩ := D.start
  left
  apply Int.lt_of_not_ge; intro le
  refine T.only H m (s-v+15*p) r e (swap D.first (down on (by exact Int.le_of_lt gt))) a ?_ ?_
  · rw [← b] at le; exact le
  · rw [D.six,Int.add_mul];unfold Tree.cut at b;rw [D.hp] at b ⊢;omega

theorem hidden_root (V : Veiled T law97 z B E v h H P)
    (m : N) (on : counted T z m) (le : low T m ≤ s+15*p) (root : Root T m) : m = H := by
  apply Classical.byContradiction;intro ne
  have hs := V.only _ on (by change low T m ≤ E;have := D.room;have := D.fit;have := D.pos;omega) ne
  have ha := V.lo
  have sm := T.start m
  have gt : s-v+15*p < low T m := by
    apply Int.lt_of_not_ge; intro l
    exact T.only m H (low T m) 0 ne (swap on (down D.first l)) (by decide)
      (by have := T.start H; omega) (by rw [low_eq,D.six];have := T.p_pos m;omega)
  have pm : T.p m ≤ p := by
    by_cases e : low T m < s+15*p
    · exact Int.le_of_lt (D.small m on gt e)
    have lp := D.lp
    have em : P = m := Classical.byContradiction fun h => by
      have sp := T.start P
      have sm := T.start m
      by_cases q : T.σ m ≤ T.σ P
      · exact T.only P m (low T P) 0 h (swap D.gp.2.1 (down on (show low T P ≤ low T m by omega)))
          (by decide) (by omega) (by rw [low_eq,D.six];have := T.p_pos P;omega)
      · exact T.only m P (low T m) 0 (Ne.symm h) (swap on (down D.gp.2.1 (show low T m ≤ low T P by omega)))
          (by decide) (by omega) (by rw [low_eq,D.six];have := T.p_pos m;omega)
    rw [← em,D.pp];omega
  have dep := D.dep
  have p0 := D.pos
  have eq := T.dep _ _ _ on (show T.D z < low T m by omega)
  unfold Root at root
  obtain ⟨r,a,b⟩ := D.start
  have ag := swap D.first (down on (Int.le_of_lt gt))
  have r1 := D.sh H m _ (r+1) ag (by omega)
  unfold Tree.cut at b r1
  rw [D.hp] at b
  simp only [D.hp,Int.add_mul,Int.sub_mul,Int.one_mul] at r1
  have r2 := r1 (by omega) (by omega)
  exact T.one H m _ (r+5) (Ne.symm ne) (by rw [D.hp];exact pm) ag (by omega)
    (by rw [Int.add_mul,D.hp];omega) (by rw [Int.add_mul,Int.add_mul,D.hp];omega)

theorem index [Good3 T law97] (C : Chain T G z k f) (ej : (f j).line = P) (hj : j ≤ k) :
    ∃ i, i < j ∧ (f i).line = H ∧ (T.a H = s-v ∨ i=0) := by
  have := D.fit;have := D.pos
  rcases D.ordinary with ⟨g,e⟩|⟨V,_⟩
  · have ha := (D.shift.move _ g).2.1
    rw [e,D.pa] at ha
    have lt : low T H < low T (f j).line := by rw [low_eq,D.hp,ej,D.lp];omega
    obtain ⟨i,hi,eq⟩ := C.initial D.lag g.2.1 j hj (Int.le_of_lt lt)
    exact ⟨i,C.lt_of (by omega) (by rw [eq];exact lt),eq,.inl (by omega)⟩
  · have le : low T (f 0).line ≤ s+15*p := by
      rw [← D.lp,← ej];by_cases e : j=0
      · rw [e];omega
      · exact Int.le_of_lt (C.mono (by omega) hj)
    have h0 := D.hidden_root V _ C.root.on le C.root.root
    exact ⟨0,Nat.pos_of_ne_zero fun e => V.ne (ej.symm.trans (by rw [e,h0])),h0,.inr rfl⟩

end Row
end Gates.L15
