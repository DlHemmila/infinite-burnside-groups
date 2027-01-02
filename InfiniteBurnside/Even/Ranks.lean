import InfiniteBurnside.Even.Axis

/-! A rank extracted from paths of an actual marked group.
No product, axis-block, or stabilization fields in the input. -/
namespace EB
open EPaths EOdd EvenBurnside.Limit
set_option autoImplicit false
variable {G : Type} [Group G] {S : PathSys G} {n : Nat}

def ContainsLaps (S : PathSys G) (w : List S.E) (k r : Nat) : Prop :=
  ∃ (f : Int → S.E) (c : Int), Lin S f ∧ per f = r ∧ seg f c (k*r) <:+: w

theorem ContainsLaps.fit {w : List S.E} {k r : Nat} (p : ContainsLaps S w k r) :
    0 < r ∧ k*r ≤ w.length := by
  obtain ⟨f,c,h,rfl,U,V,eq⟩ := p
  refine ⟨h.pos,?_⟩
  rw [← eq, List.length_append,List.length_append,length_seg]
  omega

theorem ContainsLaps.smul {a b : G} {k r : Nat} (p : ContainsLaps S (S.path a b) k r) (g : G) :
    ContainsLaps S (S.path (g*a) (g*b)) k r := by
  obtain ⟨f,c,h,rfl,U,V,eq⟩ := p
  refine ⟨g • f,c,h.smul _,per_smul _ _,U.map (fun e => g • e),V.map (fun e => g • e),?_⟩
  rw [S.smul_path,← eq]; simp [seg,Pi.smul_apply]

theorem ContainsLaps.weaken {l : List S.E} {k r k' : Nat} (p : ContainsLaps S l k r) (bound : k' ≤ k) :
    ContainsLaps S l k' r := by
  obtain ⟨f,c,h,rfl,U,V,eq⟩ := p
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le bound
  refine ⟨f,c,h,rfl,U,seg f (c+↑(k'*per f)) (m*per f) ++ V,?_⟩
  rw [← eq,Nat.add_mul,seg_add]; simp [List.append_assoc]

/-- The fork rule without a movable gap. -/
theorem Rules.fork (R : Rules S n) {a b : G} {U V : List S.E} (z : G) {f : ℤ → S.E} (hf : Lin S f) {c : ℤ} {m : ℕ} (hm : 15 * per f ≤ m)
    (h : S.path a b = U ++ seg f c m ++ V) : U <+: S.path a z ∨ V <:+ S.path z b := by
  rcases R.cut z hf hm (at_of_split h) (j := 0) (l := m) (by omega) with h1 | h1
  · left
    refine List.IsPrefix.trans ?_ h1
    rw [h, List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
    exact List.prefix_append _ _
  · right
    refine List.IsSuffix.trans ?_ h1
    rw [h, List.drop_append_of_le_length (by simp)]
    exact List.suffix_append _ _

/-- Split 45 laps into three genuine segments and fork at the middle one. -/
theorem Rules.split45 (R : Rules S n) {a b : G} (z : G) {r : Nat}
    (block : ContainsLaps S (S.path a b) 45 r) :
    ContainsLaps S (S.path a z) 15 r ∨ ContainsLaps S (S.path z b) 15 r := by
  obtain ⟨f,c,h,rfl,U,V,eq⟩ := block
  let d := 15*per f
  have e : S.path a b = (U ++ seg f c d) ++ seg f (c+d) d ++
      (seg f (c+d+d) d ++ V) := by
    rw [← eq, show 45*per f = d+(d+d) by unfold d; omega, seg_add,seg_add]
    simp [List.append_assoc]
  rcases R.fork z h (Nat.le_refl d) e with ⟨v,t⟩|⟨u,t⟩
  · exact .inl ⟨f,c,h,rfl,U,v,t⟩
  · exact .inr ⟨f,_,h,rfl,u,V,by rw [← t,List.append_assoc]⟩

/-- Interpret the word quotient's small group interface in Mathlib. -/
scoped instance (priority := low) wordGroup (U : Type) [Group U] : EPaths.Grp U where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc' := _root_.mul_assoc
  one_mul' := _root_.one_mul
  inv_mul' := inv_mul_cancel

theorem gpow_eq (u : G) (k : Nat) : gpow u k = u ^ k := by
  induction k with
  | zero => exact (pow_zero u).symm
  | succ k ih => rw [gpow,ih,pow_succ']

def Axes (S : PathSys G) (n : Nat) : Prop := ∀ u : G, u ^ n ≠ 1 →
    ∃ f : Int → S.E, Lin S f ∧ ∃ s : Int, 0 < s ∧ ∀ i, u • f i = f (i+s)

structure Space where
  G : Type
  groupLaw : Group G
  S : PathSys G
  gen : Bool → G
attribute [instance] Space.groupLaw

namespace Space
variable (A : Space)
def ev := (signs A.gen).ev
def trail (w : Word) := A.S.path 1 (A.ev w)

theorem congr : Congruence (fun u v => A.ev u = A.ev v) where
  eqv := ⟨fun _ => rfl,fun e => Eq.symm e,fun p q => Eq.trans p q⟩
  mul := by
    intro u v w x a b
    unfold ev at *
    rw [Gens.ev_append,Gens.ev_append,a,b]
  cancel := by
    intro a
    let sig := signs A.gen
    change sig.gen a * (sig.gen (sig.bar a) * 1) = 1
    rw [EPaths.mul_one,sig.gen_bar,EPaths.mul_inv]

variable (R : Rules A.S n) (axisLaw : Axes A.S n)

include R axisLaw in
theorem testPower (w : Word) (survives : A.ev (copies w n) ≠ A.ev []) :
    ∃ r, ContainsLaps A.S (A.trail (copies w 31)) 15 r := by
  have bad : gpow (A.ev w) n ≠ 1 := by
    unfold ev copies at *
    rw [Gens.ev_wpow,Gens.ev_nil] at survives
    exact survives
  obtain ⟨f,h,s,pos,move⟩ := axisLaw _ (by rwa [← gpow_eq])
  obtain ⟨c,i,atC⟩ := detect31 R h 1 _ move pos
  rw [_root_.mul_one,← gpow_eq] at atC
  have e : A.trail (copies w 31) = A.S.path 1 (gpow (A.ev w) 31) := by
    unfold trail ev copies
    rw [Gens.ev_wpow]
  rw [e]
  have l := atC.len (by have := h.pos; omega)
  exact ⟨_,f,c,h,rfl,_,_,(atC.split (by omega)).symm⟩

def rank (R : Rules A.S n) (axisLaw : Axes A.S n) : Rank n where
  eqn u v := A.ev u = A.ev v
  group := A.congr
  len w := (A.trail w).length
  vanish w h := by
    change A.ev w = (1 : A.G) at h
    rw [trail,h,A.S.path_self]; rfl
  block w := ContainsLaps A.S (A.trail w) 15
  fit _ _ p := p.fit
  triple w := ContainsLaps A.S (A.trail w) 45
  contains _ _ p := p.weaken (by decide)
  product u v r p := by
    unfold trail at p
    have e : A.ev (u++v) = A.ev u * A.ev v := Gens.ev_append _ _ _
    rw [e] at p
    rcases R.split45 (A.ev u) p with l|r
    · exact .inl l
    · have t := r.smul (A.ev u)⁻¹
      rw [inv_mul_cancel,inv_mul_cancel_left] at t
      exact .inr t
  axis w h := by
    obtain ⟨r,block⟩ := A.testPower R axisLaw w h
    exact ⟨r,block.fit.1,31*r,Nat.le_refl _,fun _ _ => .inr fun _ => block⟩
end Space
end EB
