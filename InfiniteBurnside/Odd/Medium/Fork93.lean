import InfiniteBurnside.Odd.Medium.Decision93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
namespace Gates.L15
open Clock
local notation "G" => law97.law
variable {N Z : Type} {T : Tree N Z} {z u : Z} {B E v s p : Int} {h : N → N} {J P H R : N}
  {k i j : Nat} {f : Nat → State N}

variable [Good3 T law97] {φ : Int → Int}
structure EarlySplit (T : Tree N Z) (z u : Z) (s p : Int) (n : N) : Prop where
  on : counted T u n
  common : T.agree z (T.e n) (s+10*p)
  born : T.b n < s+p
  visible : s+4*p < T.σ n
  miss : ¬ T.agree z (T.e n) (T.cut n 6)
  off : ¬ T.agree z u (s+11*p)

/-- A competing line which shares the tenth lap and parts before the first
has to start strictly inside the fifth lap. -/
theorem early_split (six : T.d=6) (sh : Sharp T 5)
    (a : T.agree z u (s+10*p)) (pc : T.p P=p) (pa : T.a P=s)
    (on : counted T z P) (diff : R ≠ P) (birth : T.b R < s+p)
    (through : T.agree z (T.e R) (s+10*p)) (yes : counted T u R) :
    EarlySplit T z u s p R := by
  have pos : 0 < p := pc ▸ T.p_pos P
  have lp : low T P = s+15*p := by rw [low_eq,pc,pa]
  have ag := swap (down on (show s+10*p ≤ low T P by omega)) through
  have bot : s+4*p < T.σ R := by
    apply Int.lt_of_not_ge; intro le
    exact T.only P R _ 4 (Ne.symm diff) ag (by decide) (by rw [pa,pc];exact le)
      (by rw [six,pa,pc];omega)
  have top : T.σ R < s+5*p := by
    have g := sh P R _ 1 ag (by decide) (by unfold Tree.cut;rw [pa,pc];omega)
      (by unfold Tree.cut;rw [pa,pc];omega)
    unfold Tree.cut at g;rw [pa,pc] at g;omega
  have big : p < T.p R := by
    apply Int.lt_of_not_ge;intro le
    exact T.one P R _ 5 (Ne.symm diff) (by rw [pc];exact le) ag (by decide)
      (by rw [pa,pc];omega) (by rw [pa,pc];omega)
  have sl := T.start R
  have large : s+11*p ≤ low T R := by rw [low_eq];omega
  have banned : ¬ T.agree z (T.e R) (s+11*p) := fun h =>
    T.only P R _ 5 (Ne.symm diff) (swap (down on (show s+11*p ≤ low T P by omega)) h)
      (by decide) (by rw [pa,pc];omega) (by rw [pa,pc,six];omega)
  refine ⟨yes,through,birth,bot,?_,fun h => banned (T.trans _ _ _ _ h (down yes large))⟩
  intro h
  by_cases l : s+11*p ≤ T.cut R 6
  · exact banned (down h l)
  · exact T.only R P _ 0 diff (swap h (down on (show T.cut R 6 ≤ low T P by omega))) (by decide)
      (by rw [Int.zero_mul];have := T.start P;omega) (by rw [six,Int.zero_add];exact Int.le_refl _)

namespace Row
variable (D : Row T z s p v B E h H P)
include D
theorem off_H (stop : ¬ T.agree z (T.e H) (s-v+16*p)) :
    ¬ T.agree z (T.e H) (s+p) :=
  fun on => stop (down on (by have := D.fit;omega))

theorem near (stop : ¬ T.agree z (T.e H) (s-v+16*p)) (on : counted T z R)
    (le : low T R ≤ s+10*p) : ¬ T.agree z (T.e R) (s+p) := by
  intro hit
  have pos := D.pos;have fit := D.fit
  have ne : H ≠ R := fun e => D.off_H stop (by rwa [e])
  have gt : s-v+15*p < low T R := by
    apply Int.lt_of_not_ge;intro bad
    obtain ⟨i,ip,ic⟩ := D.start
    have hs : s-v+9*p < T.σ R := by
      apply Int.lt_of_not_ge;intro l
      exact T.only H R _ i ne (swap D.first (down hit (by omega))) ip
        (by change _ ≤ T.cut H i;omega)
        (by rw [D.six,Int.add_mul];unfold Tree.cut at ic;rw [D.hp] at ic ⊢;omega)
    exact T.only R H _ 0 (Ne.symm ne) (swap on (down D.first bad)) (by decide)
      (by have := D.top;have := T.start H;have := T.start R;omega)
      (by rw [low_eq,D.six];have := T.p_pos R;omega)
  have pm := D.small _ on gt (by omega)
  have np : P ≠ R := fun e => by rw [←e,D.pp] at pm;omega
  by_cases l : T.σ R ≤ s
  · exact T.one P R _ 0 np (by rw [D.pp];omega)
      (swap (down D.gp.2.1 (show s+p ≤ low T P by rw [D.lp];omega)) hit)
      (by decide) (by rw [D.pa];omega) (by rw [D.pa,D.pp];omega)
  · exact T.only R P _ 0 (Ne.symm np)
      (swap on (down D.gp.2.1 (show low T R ≤ low T P by rw [D.lp];omega))) (by decide)
      (by have := D.pa;have := T.start P;have := T.start R;omega)
      (by rw [low_eq,D.six];have := T.p_pos R;omega)

theorem without (stop : ¬ T.agree z (T.e H) (s-v+16*p))
    (a : T.agree z u (s+10*p)) (ne : value T G φ z ≠ value T G φ u) (no : ¬ Hit T z P) :
    ∃ n, EarlySplit T z u s p n := by
  have pos := D.pos;have fit := D.fit;have dep := D.dep
  obtain ⟨n,x,mem,on,yes,birth,chain⟩ := fork_line D.lag a (by omega) ne
  have zx : T.agree z x (s+10*p) := mem.elim (fun e => by rw [e];exact T.refl _ _) (fun e => by rw [e];exact a)
  have through := T.trans _ _ _ _ zx on
  have diff : n≠P := by rintro rfl;exact no (chain D.gp.2.1)
  have born : T.b n < s+p := by
    rcases birth with r|⟨m,h,l,_,q⟩
    · have eq := T.dep _ _ _ through (by omega)
      unfold Root at r;omega
    · exact Int.lt_of_not_ge fun y => D.near stop h l (down q y)
  rcases mem with e|e
  · rw [e] at yes
    have g := early_split (u:=z) D.six D.sh (T.refl _ _) D.pp D.pa D.gp.2.1 diff born through yes
    exact (g.off (T.refl _ _)).elim
  · rw [e] at yes
    exact ⟨n,early_split D.six D.sh a D.pp D.pa D.gp.2.1 diff born through yes⟩

/-- A lone last gate above both readings is invisible. The chain to u
must step elsewhere from H, or take a further step after P. -/
theorem skip (stop : ¬ T.agree z (T.e H) (s-v+16*p))
    (a : T.agree z u (s+10*p)) (ne : value T G φ z ≠ value T G φ u)
    (C : Chain T G z k f) (ek : (f k).line=P) (last : ¬ Hit T z (h P))
    (cl : ∀ m, counted T z m → s-v+15*p < low T m → low T m < s+15*p → False)
    (high : 20 ≤ law97.law.g (f k).past p) (off : ¬ counted T u P) :
    ∃ n, EarlySplit T z u s p n := by
  obtain ⟨i,ik,ei,_⟩ := D.index C ek (Nat.le_refl _)
  have e : i+1=k := by
    apply Classical.byContradiction;intro e
    have g := D.following C ek (Nat.le_refl _) ei ik (l:=i+1) (by omega) (by omega)
    exact cl _ g.1.2.1 g.2 (by rw [←D.lp,←ek]; exact C.mono (by omega) (Nat.le_refl _))
  subst k
  have pos := D.pos
  have t0 : L T G (f i).line < s+10*p := by
    have l := C.rise (i:=i) (by omega);rw [ek,D.six] at l
    unfold Tree.cut at l; rw [D.pa,D.pp] at l;omega
  have miss : ¬ T.agree z (T.e (f i).line) (s+10*p) := by
    rw [ei];exact fun t => D.off_H stop (down t (by omega))
  have ex := same_exit miss a
  have F := (truncate C (Nat.le_succ i)).congr a (Int.le_of_lt t0)
  have b : ¬ behind T G z (f (i+1)) := by
    unfold behind gate;rw [ek,D.pp]
    exact fun g => D.stop (down g (by
      unfold Tree.cut;rw [D.pa,D.pp]
      have := Int.mul_le_mul_of_nonneg_right high (Int.le_of_lt pos);omega))
  obtain ⟨n,st⟩ := fork_prev D.lag C F ne (D.halt C ek last) (ex _) b
  have nn : n≠P := by rintro rfl;exact off st.on
  have lt : s+10*p < low T n := by
    apply Int.lt_of_not_ge;intro l
    have h := st.congr (fun y => miss ((ex _).mpr y)) (T.symm _ _ _ a) (F.on (Nat.le_refl _)) l
    exact nn ((h.leave.unique D.lag (C.step i (by omega)).leave (C.on (by omega))).trans ek)
  have bt : T.b n < s+p := by
    apply Int.lt_of_not_ge;intro l
    have h := (ex (s+p)).mpr (down st.leave.born l)
    rw [ei] at h;exact D.off_H stop h
  exact ⟨n,early_split D.six D.sh a D.pp D.pa D.gp.2.1 nn bt (T.trans _ _ _ _ a (down st.on (Int.le_of_lt lt))) st.on⟩

end Row
end Gates.L15
