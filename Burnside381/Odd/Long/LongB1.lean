import Burnside381.Odd.Long.LongCircle

/-! Long runs, B1: the copies of a maximal run on the strip. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {w : Int → A} {v k m j i l : Nat} {s t : Int}
    {U V W P D Y J : List A} {a b x y : G}

/-- The word lying between two prefix lengths in a longer display. -/
theorem within_strip {P₀ P₁ T₀ T₁ : List A} {n : Nat} (h :
    P₀ ++ seg w 0 n ++ T₀ = P₁ ++ (W ++ T₁))
    (lo : P₀.length ≤ P₁.length) (hi : P₁.length+W.length ≤ P₀.length+n) :
    seg w ((P₁.length:Int)-P₀.length) W.length = W := by
  obtain ⟨l,r,le,p⟩ := seg_between w 0 ((P₁.length:Int)-P₀.length) n W.length
    (by omega) (by omega)
  rw [p,←List.append_assoc P₀ l,List.append_assoc _ _ T₀,List.append_assoc _ _ T₀] at h
  have t := (List.append_inj h (by rw [List.length_append];omega)).2
  exact (List.append_inj t (length_seg _ _ _)).1

structure Mounted (C : Scene R α) (a b : G) where
  B : Tile O a b
  X : Observer C
  way : C.Way X.1 B.L

structure Placed (P : List A) (s : Int) (v : Nat) (U : List A) (k i : Nat)
    (f : Mounted C a b) : Prop where
  name : f.B.L.V = U
  count : f.B.k = k
  start : (f.B.P.length:Int) = P.length + (s + i*v)

variable {f g : Mounted C a b}

theorem mount (full : C.Full) (size : O.d ≤ k) (cur : R.Cur U)
    (word : O.pref (a⁻¹*b) = P ++ (wpow U k ++ D)) :
    ∃ f : Mounted C a b, f.B.L.V=U ∧ f.B.k=k ∧ f.B.P=P ∧ f.B.T=D := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le size
  have hp := O.pref_pref (a⁻¹*b)
  rw [word,hj,wpow_add,List.append_assoc,←List.append_assoc P] at hp
  obtain ⟨X,L,q,ox,way,ph,n,src⟩ := full _ _ _ cur hp (a*S.ev P)
  exact ⟨⟨⟨L,q,k,P,D,ph,by rw [n,word],src⟩,⟨X,ox⟩,way⟩,n,rfl,rfl,rfl⟩

theorem Placed.period (x : Placed P s v U k i f) : f.B.L.p = U.length := by
  rw [←f.B.L.length_V,x.name]

theorem Placed.gap (x : Placed P s v U k i f) (y : Placed P s v U k (i+1) g) :
    g.B.P.length = f.B.P.length + v := by
  have := x.start
  have t := y.start
  rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul] at t
  omega

theorem Placed.before (x : Placed P s v U k i f) (y : Placed P s v U k (i+1) g)
    (fit : k*U.length ≤ v) : f.B.Before g.B := by
  have h := f.B.word.symm.trans g.B.word
  rw [←List.append_assoc f.B.P] at h
  obtain ⟨J,l,r⟩ := prefix_cut h (by
    rw [List.length_append,length_wpow,x.name,x.count,x.gap y];omega)
  exact ⟨J,l,by rw [List.append_assoc];exact r⟩

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {x y a b c t v z : G} {L N : Line O}
    {k m n p j i : Nat} {r q : Int} {U V J T P F H D : List A}

namespace Tile
variable (f : Tile O a b)

theorem tail_path (size : O.d ≤ f.k) (e : f.L.IsRay b r U) :
    f.q + f.k*f.L.p ≤ r ∧ f.T = sg f.L.lab (f.q+f.k*f.L.p) r ++ U := by
  have stop := f.front_bound f.front_base size e
  refine ⟨stop,?_⟩
  obtain ⟨t,v⟩ := Nat.exists_eq_add_of_le size
  have eq : O.pref (a⁻¹*b) = f.P ++ (wpow f.L.V O.d ++ (wpow f.L.V t ++ f.T)) := by
    rw [f.word,v,wpow_add,List.append_assoc]
  have hp := O.pref_pref (a⁻¹*b)
  rw [eq,←List.append_assoc] at hp
  have w := (e.of_mark hp f.phase (Line.end_of f.phase eq f.src)).2
  have add : f.q+f.k*f.L.p = f.q+O.d*f.L.p + t*f.L.p := by
    rw [v,Int.natCast_add,Int.add_mul];omega
  have le : f.q+O.d*f.L.p ≤ f.q+f.k*f.L.p := by
    have := Int.mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg f.L.p)
    omega
  rw [sg_split _ le stop, f.L.sg_phase (f.phase.add _) _ add, List.append_assoc] at w
  exact List.append_cancel_left w

theorem extend (size : O.d ≤ f.k) (e : f.L.IsRay b r U)
    (hi : f.q+f.k*f.L.p + i*f.L.p ≤ r) : wpow f.L.V i <+: f.T := by
  have j := Int.mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg f.L.p)
  rw [(f.tail_path size e).2,sg_split _ (by omega) hi,
    f.L.sg_phase (f.phase.add _) i rfl,List.append_assoc]
  exact List.prefix_append _ _

theorem extendL (size : O.d ≤ f.k) (e : f.L.rev.IsRay a r U)
    (lo : -r + i*f.L.p ≤ f.q) : wpow f.L.V i <:+ f.P := by
  apply (inv_pre (S:=S)).mp
  rw [S.winv_wpow,← f.L.rev_V]
  apply f.flip.extend size e
  change -(f.q+f.k*f.L.p)+f.k*f.L.rev.p + i*f.L.rev.p ≤ _
  rw [Line.rev_p]
  omega

theorem address (size : O.d ≤ f.k) (e : f.L.IsRay b r U) :
    (len O a b:Int) + f.q = ↑f.P.length + r + U.length := by
  obtain ⟨lo,p⟩ := f.tail_path size e
  have t := f.track.len_eq
  rw [p,List.length_append] at t
  have := length_sg f.L.lab lo
  rw [t,Int.natCast_add,Int.natCast_add,Int.natCast_mul]
  omega

/-- An n-lap power straddling this particular position is forbidden. -/
def bounded (n : Nat) : Prop :=
  ∀ i j : Nat, i+f.k+j=n → wpow f.L.V i <:+ f.P → wpow f.L.V j <+: f.T → False

theorem bounded.flip {f : Tile O a b} (cap : f.bounded n) : f.flip.bounded n := by
  intro i j l g h
  apply cap j i (by change i+f.k+j=n at l;omega)
  · apply (inv_pre (S:=S)).mp
    rw [S.winv_wpow,← f.L.rev_V]
    exact h
  · apply (inv_end (S:=S)).mp
    rw [S.winv_wpow,← f.L.rev_V]
    exact g

end Tile

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {w : Int → A} {v k m j i l : Nat} {s t : Int}
    {U V W P D Y J : List A} {a b x y : G}

variable {f g : Mounted C a b}

theorem opposed (R : Ranks O) (L : Line O) : L.V ≠ S.winv L.V := by
  intro eq
  have h := L.crossV
  unfold Old.d at h
  rw [wpow_succ,←List.append_assoc,List.append_assoc (L.W ++ L.V)] at h
  exact O.lap_ne _ L.lapV (R.clean _ _ _ h eq)

theorem oneFace {X : Observer C} {L N : Line O}
    (l : C.Way X.1 L) (n : C.Way X.1 N) (e : L.V = N.V) : L=N := by
  rcases l with rfl|rfl <;> rcases n with rfl|rfl
  · rfl
  · exact (opposed R _ (e.trans (Line.rev_V _))).elim
  · exact (opposed R _ (e.symm.trans (Line.rev_V _))).elim
  · rfl

theorem no_full_shift (late : Late R w v) {L : Line O} (c : R.Cur L.V)
    (h : seg w s v = seg L.lab 0 v) (len : (v:Int) = t * L.p) : False := by
  have per : Words.Per L.lab v := by
    intro a
    rw [len,L.per.add_mul]
  apply late.not_on c 0 (-s)
  rw [Int.zero_mul]
  apply seg_congr
  intro i hi
  obtain ⟨j,lo,hh⟩ := nextTurn (s-i) v late.v_pos
  have step := seg_get h (x:= -s+i+j*v) (by omega) (by omega)
  rw [Int.zero_add,show s+(-s+i+j*v) = i+j*v by omega,late.per.add_mul,per.add_mul] at step
  rw [Int.zero_add]
  exact step.symm

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {w : Int → A} {v k i M : Nat} {s : Int} {U P D : List A} {a b : G} {f g : Mounted C a b}

/-- The `i`-th copy of a run lies in the stretch of `M` copies, for `1 ≤ i ≤ M - 2`. -/
theorem RoundRun.offsetM (r : RoundRun R w v U k s) (lo : 1 ≤ i) (hi : i + 2 ≤ M) :
    (v:Int)-U.length < s+i*v ∧ s+i*v + ((k*U.length : Nat) : Int) < ((M * v : Nat) : Int) - v + U.length := by
  have := r.start
  have := r.stop
  have h1 := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ i by omega) (Int.natCast_nonneg v)
  have h2 := Int.mul_le_mul_of_nonneg_right (show (i:Int) + 2 ≤ M by omega) (Int.natCast_nonneg v)
  rw [Int.add_mul] at h2
  rw [Int.natCast_mul M v]
  omega

theorem RoundRun.placeM (r : RoundRun R w v U k s) (full : C.Full)
    (size : O.d ≤ k) (pow : O.pref (a⁻¹*b) = P ++ seg w 0 (M*v) ++ D)
    (lo : 1 ≤ i) (hi : i + 2 ≤ M) : ∃ f : Mounted C a b, Placed P s v U k i f := by
  have g := O.two_le U.length
  have := Nat.mul_le_mul_right U.length size
  have := r.fits
  obtain ⟨l,h⟩ := r.offsetM lo hi
  obtain ⟨p,t,le,cut⟩ := seg_between w 0 (s+i*v) (M*v) (k*U.length) (by omega) (by omega)
  rw [r.copies i] at cut
  have word : O.pref (a⁻¹*b) = P ++ p ++ (wpow U k ++ (t ++ D)) := by
    rw [pow,cut];simp only [List.append_assoc]
  obtain ⟨f,n,ct,place,_⟩ := mount full size r.cur word
  exact ⟨f,n,ct,by rw [place,List.length_append];omega⟩

theorem Placed.insideM (x : Placed P s v U k i f)
    (pow : O.pref (a⁻¹*b) = P ++ seg w 0 (M*v) ++ D)
    {m n : Nat} (left : wpow U m <:+ f.B.P) (right : wpow U n <+: f.B.T)
    (lo : ↑(m*U.length) ≤ s+i*v) (hi : s+i*v+↑(k*U.length)+↑(n*U.length) ≤ M*v) :
    seg w (s+i*v-↑(m*U.length)) ((m+k+n)*U.length) = wpow U (m+k+n) := by
  obtain ⟨l,hl⟩ := left
  obtain ⟨t,ht⟩ := right
  have h : P ++ seg w 0 (M*v) ++ D = l ++ (wpow U (m+k+n) ++ t) := by
    rw [←pow,f.B.word,←hl,←ht,x.count,x.name,wpow_add,wpow_add]
    simp only [List.append_assoc]
  have pos := x.start
  rw [←hl,List.length_append,length_wpow] at pos
  have addr : s+i*v-↑(m*U.length) = (l.length:Int)-P.length := by omega
  rw [addr,←length_wpow U (m+k+n)]
  apply within_strip h (by omega)
  rw [length_wpow,Nat.add_mul,Nat.add_mul]
  omega

theorem Placed.apartM (r : RoundRun R w v U k s) (size : O.d ≤ k)
    (x : Placed P s v U k i f) (y : Placed P s v U k (i+1) g)
    (lo : 1 ≤ i) (hi : i + 3 ≤ M) (pow : O.pref (a⁻¹*b) = P ++ seg w 0 (M*v) ++ D) :
    f.X ≠ g.X := by
  intro eq
  have dir := f.way
  rw [eq] at dir
  have same := oneFace dir g.way (x.name.trans y.name.symm)
  obtain ⟨e,T,h⟩ := f.B.L.exists_ray b
  have h' : g.B.L.IsRay b e T := same ▸ h
  have gap := x.gap y
  have a₁ := f.B.address (by rw [x.count];omega) h
  have a₂ := g.B.address (by rw [y.count];omega) h'
  have dist : g.B.q = f.B.q + v := by omega
  have enough := g.B.front_bound g.B.front_base (by rw [y.count];omega) h'
  rw [←same,y.count,dist] at enough
  obtain ⟨l,left⟩ := f.B.phase
  obtain ⟨n,right⟩ := g.B.phase
  rw [←same] at right
  have mul : (v:Int) = (n-l)*f.B.L.p := by rw [Int.sub_mul,←left,←right];omega
  have fit := r.fits
  have sz : (k:Int) ≤ n-l := by
    apply Int.le_of_mul_le_mul_right _ (show 0 < (f.B.L.p:Int) by have := f.B.L.p_pos;omega)
    rw [←mul,x.period,←Int.natCast_mul];omega
  let j := (n-l-k).toNat
  have width : k+j = n-l := by unfold j;omega
  have bound : (k+j) * U.length = v := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.natCast_add,width,←x.period,mul]
  have ext : wpow U j <+: f.B.T := by
    rw [←x.name]
    apply f.B.extend (by rw [x.count];omega) h
    have eq' : (v:Int) = (k:Int)*f.B.L.p + (j:Int)*f.B.L.p := by
      rw [←Int.add_mul,width,mul]
    have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg f.B.L.p)
    rw [x.count];omega
  obtain ⟨start,stop⟩ := r.offsetM lo (by omega : i + 2 ≤ M)
  have len := r.fits
  have m₁ := O.two_le U.length
  have := Nat.mul_le_mul_right U.length size
  have m₃ := r.stop
  have v' := bound
  rw [Nat.add_mul] at v'
  have step := x.insideM pow (m:=0) ⟨_,List.append_nil _⟩ ext (by simp;omega) (by omega)
  rw [Nat.zero_add,bound,Nat.zero_mul,Int.natCast_zero,Int.sub_zero] at step
  apply no_full_shift r.late (f.way.cur f.X.2) (s:=s+i*v) _ mul
  rw [step,←bound,←x.name,f.B.L.length_V,seg_pow f.B.L.per]
  rfl

variable {r m : Nat} {V W : List A}
/-- A copy of a maximal run in the stretch is maximal there. -/
theorem LongRun.bounded (T : LongRun R w v U k s) (strip : O.pref (a⁻¹*b) = P ++ seg w 0 (M*v) ++ D) (pf : Placed P s v U k r f)
    (r1 : 1 ≤ r) (rm : r + 2 ≤ M) {n : Nat} (n1 : k + 1 ≤ n) : f.B.bounded n := by
  intro x y eq left right
  rw [pf.count] at eq
  rw [pf.name] at left right
  have U0 := cur_pos R T.run.cur
  have h1 := T.run.start
  have h2 := T.run.stop
  have fits := T.run.fits
  have U2 := Nat.mul_le_mul_right U.length (show 2 ≤ k by have := T.size; omega)
  obtain ⟨o1, o2⟩ := T.run.offsetM (M := M) r1 rm
  have per : ∀ (y : Int) (l : Nat), seg w (y + r * v) l = seg w y l := fun y l => seg_per T.run.late.per y r l
  by_cases x0 : x = 0
  · have : 1 ≤ y := by omega
    have one : wpow U 1 <+: f.B.T := by
      obtain ⟨y', rfl⟩ := Nat.exists_eq_add_of_le this
      rw [wpow_add] at right
      exact (List.prefix_append _ _).trans right
    have h := pf.insideM (M := M) (m := 0) (n := 1) strip (by simp [wpow]) one (by simp; omega) (by rw [Nat.one_mul]; omega)
    rw [Nat.zero_add, Nat.zero_mul, Int.natCast_zero, Int.sub_zero, Nat.add_mul, Nat.one_mul, seg_add, wpow_add] at h
    have h := (List.append_inj h (by rw [length_seg, length_wpow])).2
    apply T.right
    rw [← per, show s + ((k * U.length : Nat) : Int) + r * v = s + r * v + ((k * U.length : Nat) : Int) by omega, h]
    simp [wpow]
  · have one : wpow U 1 <:+ f.B.P := by
      obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ x by omega)
      rw [Nat.add_comm, wpow_add] at left
      exact (List.suffix_append _ _).trans left
    have h := pf.insideM (M := M) (m := 1) (n := 0) strip one (by simp [wpow]) (by rw [Nat.one_mul]; omega) (by simp; omega)
    rw [Nat.add_zero, Nat.add_mul, Nat.one_mul, seg_add, wpow_add] at h
    have h := (List.append_inj h (by rw [length_seg, length_wpow, Nat.one_mul])).1
    apply T.left
    rw [← per, show s - (U.length : Int) + r * v = s + r * v - U.length by omega, h]
    simp [wpow]

def Oriented (C : Scene R α) : Prop :=
  ∀ X Z : Observer C, (C.ln X.1).V ≠ S.winv (C.ln Z.1).V

theorem all_oriented (r₀ : Raw R) : Oriented (allScene r₀) := by
  have pos (X : Observer (allScene r₀)) : StrongPos O ((allScene r₀).ln X.1).V := by
    obtain ⟨X,h⟩ := X
    obtain ⟨q,rfl⟩ := (isLine_iff X).mp h
    change StrongPos O (pickRep q).ln.V
    rw [Raw.ln_V]
    exact (pickRep q).1.2.2.2
  intro X Z eq
  have a₁ := pos X
  have a₂ := pos Z
  rw [eq] at a₁
  have p := a₁.2 (by rw [S.winv_winv];exact a₂.1)
  have q := a₂.2 a₁.1
  unfold Pos at p q
  rw [pick_winv,q] at p
  exact opposed R _ p

theorem before_take {W' : List A} (p : W <+: V) (q : W' <+: V)
    (o : W.length ≤ W'.length) : W <+: W' := by
  rcases List.prefix_or_prefix_of_prefix p q with h | h
  · exact h
  · rw [h.eq_of_length (by have := h.length_le;omega)];simp

theorem after_take {W' : List A} (p : W <:+ V) (q : W' <:+ V)
    (o : W.length ≤ W'.length) : W <:+ W' := by
  rcases List.suffix_or_suffix_of_suffix p q with h | h
  · exact h
  · rw [h.eq_of_length (by have := h.length_le;omega)];simp

theorem ways {X : Observer C} {L₁ L₂ : Line O} (h1 : C.Way X.1 L₁) (h2 : C.Way X.1 L₂) : L₁ = L₂ ∨ L₁ = L₂.rev := by
  rcases h1 with e | e <;> rcases h2 with e' | e' <;> rw [e, e']
  · exact .inl rfl
  · exact .inr (Line.rev_rev _).symm
  · exact .inr rfl
  · exact .inl rfl

/-- The reversed tile. -/
def Mounted.flip {x y : G} (f : Mounted C x y) : Mounted C y x := ⟨f.B.flip, f.X, f.way.rev⟩

theorem LongRun.flip (T : LongRun R w v U k s) :
    LongRun R (rv S.bar w) v (S.winv U) k (v - s - ((k * U.length : Nat) : Int)) := by
  have lU := S.length_winv U
  have per := T.run.late.per
  have h1 := T.run.start
  have h2 := T.run.stop
  have inv : ∀ {l : List A}, S.winv l = S.winv U → l = U := by
    intro l h; have := congrArg S.winv h; rwa [S.winv_winv, S.winv_winv] at this
  refine ⟨⟨reversed_late T.run.late, R.cur_inv _ T.run.cur, ?_, by rw [lU]; exact T.run.fits, by rw [lU]; omega, by rw [lU]; omega⟩, T.size, ?_, ?_⟩
  · rw [lU, seg_rv, ← S.winv_wpow, ← T.run.pow]
    congr 1
    have := seg_per per (-(v - s - ((k * U.length : Nat) : Int)) - ((k * U.length : Nat) : Int)) 1 (k * U.length)
    rw [← this]; congr 1; omega
  · rw [lU, seg_rv]
    intro h
    apply T.right
    have := seg_per per (-(v - s - ((k * U.length : Nat) : Int) - (U.length : Int)) - (U.length : Int)) 1 U.length
    refine Eq.trans ?_ (this.trans (inv h))
    congr 1; omega
  · rw [lU, seg_rv]
    intro h
    apply T.left
    have := seg_per per (-(v - s - ((k * U.length : Nat) : Int) + ((k * U.length : Nat) : Int)) - (U.length : Int)) 1 U.length
    refine Eq.trans ?_ (this.trans (inv h))
    congr 1; omega

theorem Placed.flip (base : O.pref (a⁻¹*b) = P ++ (seg w 0 (m*v) ++ D)) (pf : Placed P s v U k r f) (rm : r + 1 ≤ m) :
    Placed (S.winv D) (v - s - ((k * U.length : Nat) : Int)) v (S.winv U) k (m - 1 - r) f.flip := by
  have total := congrArg List.length (base.symm.trans f.B.word)
  simp only [List.length_append, length_seg, length_wpow, pf.name, pf.count] at total
  have sf := pf.start
  refine ⟨by show f.B.L.rev.V = _; rw [Line.rev_V, pf.name], pf.count, ?_⟩
  show ((S.winv f.B.T).length : Int) = _
  rw [S.length_winv, S.length_winv]
  have e : ((m - 1 - r : Nat) : Int) * v = (m : Int) * v - v - r * v := by
    rw [show ((m - 1 - r : Nat) : Int) = m - 1 - r by omega, Int.sub_mul, Int.sub_mul, Int.one_mul]
  have cm : ((m * v : Nat) : Int) = (m : Int) * v := Int.natCast_mul _ _
  omega

/-- All copies are read from the same side. -/
theorem turned_same (orient : Oriented C) (df : f.B.L.rev = C.ln f.X.1) (eV : f.B.L.V = g.B.L.V) : g.B.L.rev = C.ln g.X.1 := by
  rcases g.way with e | e
  · exfalso
    apply orient f.X g.X
    rw [← df, Line.rev_V, eV, e]
  · rw [e, Line.rev_rev]

/-- A missed letter at a cut excludes the first whole lap of the placement,
even when the placement starts before the cut. Reverse for the right flank. -/
theorem Placed.miss {u : G} (T : RoundRun R w v U k s) (sz : 2 ≤ k)
    (pf : Placed P s v U k i f)
    (base : O.pref (a⁻¹*b) = P ++ (seg w 0 (M*v) ++ D))
    (im : i < M) (miss : ¬ Rch O a P w u (i*v+1)) :
    ¬ f.B.front 1 u := by
  intro front
  apply miss
  have h1 := T.start
  have sf := pf.start
  have vp := T.late.v_pos
  have mv := Nat.mul_le_mul_right v (show i+1 ≤ M by omega)
  rw [Nat.add_mul, Nat.one_mul] at mv
  have ci : ((i * v : Nat) : Int) = (i : Int) * v := Int.natCast_mul _ _
  have pre : P ++ seg w 0 (i * v + 1) <+: O.pref (a⁻¹*b) := by
    refine ⟨seg w (0 + ((i * v + 1 : Nat) : Int)) (M * v - (i * v + 1)) ++ D, ?_⟩
    have cut : seg w 0 (M * v) = seg w 0 (i * v + 1) ++ seg w (0 + ((i * v + 1 : Nat) : Int)) (M * v - (i * v + 1)) := by
      rw [← seg_add]; congr 1; omega
    rw [base, cut]; simp only [List.append_assoc]
  obtain ⟨E, h⟩ := (before_take pre (f.B.less (show 1 ≤ f.B.k by rw [pf.count]; omega) f.B.front_base) (by
    rw [List.length_append, List.length_append, length_wpow, length_seg, pf.name]; omega)).trans front
  exact ⟨E, by rw [← h, List.append_assoc]⟩

/-- The cut is unique for a specified occurrence, modulo the period v.
Two different occurrences need not coincide. -/
theorem RoundRun.unique_cut {t q : Int} (T : RoundRun R w v U k s)
    (T' : RoundRun R w v U k t) (k2 : 2 ≤ k) (eq : t = s + q*v) : t = s := by
  have := Nat.mul_le_mul_right U.length k2
  have := T.start
  have := T.stop
  have := T'.start
  have := T'.stop
  have vp := T.late.v_pos
  by_cases qp : 0 < q
  · have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ q by omega) (Int.natCast_nonneg v)
    omega
  by_cases qn : q < 0
  · have := Int.mul_le_mul_of_nonneg_right (show q ≤ (-1:Int) by omega) (Int.natCast_nonneg v)
    omega
  rw [eq,show q = 0 by omega,Int.zero_mul,Int.add_zero]

/-- Non-neighboring copies are distinct too. Only the earlier one has
to be maximal. A later placement with the same name would extend its ray. -/
theorem LongRun.apart {j : Nat} (T : LongRun R w v U k s) (size : O.d ≤ k)
    (strip : O.pref (a⁻¹*b) = P ++ seg w 0 (M*v) ++ D)
    (x : Placed P s v U k i f) (y : Placed P s v U k j g)
    (lo : 1 ≤ i) (hi : i+2 ≤ M) (lt : i < j) : f.X ≠ g.X := by
  intro eq
  have dir := f.way
  rw [eq] at dir
  have same := oneFace dir g.way (x.name.trans y.name.symm)
  obtain ⟨e,V,h⟩ := f.B.L.exists_ray b
  have h' : g.B.L.IsRay b e V := by rw [←same]; exact h
  have fk : O.d ≤ f.B.k := by rw [x.count];exact size
  have gk : O.d ≤ g.B.k := by rw [y.count];exact size
  have a₁ := f.B.address fk h
  have a₂ := g.B.address gk h'
  have endG := g.B.front_bound g.B.front_base gk h'
  have step := Int.mul_le_mul_of_nonneg_right (show (i:Int)+1 ≤ j by omega) (Int.natCast_nonneg v)
  rw [Int.add_mul,Int.one_mul] at step
  have := x.start
  have := y.start
  have Uv : f.B.L.p ≤ v := by
    rw [x.period]
    have := T.run.fits
    have := Nat.mul_le_mul_right U.length T.size
    omega
  rw [←same,y.count] at endG
  have ex : wpow f.B.L.V 1 <+: f.B.T :=
    f.B.extend fk h (by rw [x.count];omega)
  exact T.bounded strip x lo hi (n:=k+1) (by omega) 0 1 (by rw [x.count];omega)
    (by simp [wpow]) ex

/-- Trimming the initial lap leaves k−1 complete laps in the strip,
before placement one. This statement applies for any strip of at least
two copies. Reverse the strip for the terminal occurrence. -/
theorem LongRun.clipped (T : LongRun R w v U k s) (full : C.Full)
    (sz : O.d ≤ k-1) (many : 2 ≤ m)
    (base : O.pref (a⁻¹*b) = P ++ (seg w 0 (m*v) ++ D)) (first : Placed P s v U k 1 f) :
    ∃ e : Mounted C a b, e.B.L.V = U ∧ e.B.k = k-1 ∧
      P.length ≤ e.B.P.length ∧ e.B.Before f.B := by
  have size := T.size
  have lo := T.run.start
  have hi := T.run.stop
  have fits := T.run.fits
  have := Nat.mul_le_mul_right v many
  have := Nat.mul_le_mul_right U.length size
  have len : k*U.length = U.length + (k-1)*U.length := by
    rw [Nat.add_comm, ← Nat.succ_mul, show (k-1).succ = k by omega]
  have pow : seg w (s + U.length) ((k-1)*U.length) = wpow U (k-1) := by
    have h := T.run.pow
    rw [len,seg_add] at h
    have h' : wpow U k = U ++ wpow U (k-1) := by
      have e := wpow_succ U (k-1)
      rwa [Nat.sub_add_cancel (by omega)] at e
    rw [h'] at h
    exact (List.append_inj h (length_seg _ _ _)).2
  obtain ⟨p,t,lp,cut⟩ := seg_between w 0 (s + U.length) (m*v) ((k-1)*U.length)
    (by omega) (by omega)
  have word : O.pref (a⁻¹*b) = (P ++ p) ++ (wpow U (k-1) ++ (t ++ D)) := by
    rw [base,cut,pow];simp only [List.append_assoc]
  obtain ⟨e,nam,ct,st,_⟩ := mount full sz T.run.cur word
  refine ⟨e,nam,ct,by rw [st,List.length_append];omega,?_⟩
  have h := e.B.word.symm.trans f.B.word
  rw [←List.append_assoc e.B.P] at h
  have pos := first.start
  norm_cast at pos
  obtain ⟨J,l,r⟩ := prefix_cut h (by
    rw [List.length_append,length_wpow,st,List.length_append,nam,ct];omega)
  exact ⟨J,l,by rw [List.append_assoc];exact r⟩

end Paths.Scene.Measure
