import InfiniteBurnside.Odd.ThreeLaps.CopyShift
import InfiniteBurnside.Odd.Long.LongRow

/-! The boundary cap for 34 laps. Separation at the last retained lap
bounds the sight of the previous copy, via the high gate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Paths.Scene.Measure
open Tight (dst)
variable [ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b u z c : Point C}
    {K : Policy C} {h : Int} {k v m i j : Nat} {P D U : List A} {w : Int → A} {s : Int}
    {f g t : Mounted C (C.pt a.1) (C.pt b.1)}

/-- The source of a displayed lap cannot be reached from behind
along the entire lap. -/
theorem departure95 {x y : G} {L : Line O} {q e : Int} {V : List A}
    (sep : NoReturn.Separated O) (st : Str O x y L q (k+1) P) (ray : L.IsRay x e V) :
    e < q + L.p := by
  apply Int.lt_of_not_ge
  intro le
  obtain ⟨T, path⟩ := st.word
  rw [wpow_succ, ← List.append_assoc, ← List.append_assoc] at path
  obtain ⟨i₀, rd⟩ := ray.reads
  let i := i₀ + (-q).toNat
  obtain ⟨_, word⟩ := rd i (by unfold i; omega)
  have jl : L.pos i ≤ q := by have := L.pos_le i; unfold i at *; omega
  have p : sg L.lab q (q + L.p) = L.V := by
    rw [L.sg_phase st.phase 1 (by simp), wpow_succ, wpow_zero, List.append_nil]
  rw [sg_split L.lab jl (by omega : q ≤ e), sg_split L.lab (by omega : q ≤ q + L.p) le, p] at word
  have far : O.pref ((L.back i)⁻¹ * x) =
      (L.W ++ sg L.lab (L.pos i) q) ++ L.V ++ (sg L.lab (q + L.p) e ++ V) := by
    simpa only [Line.far, List.append_assoc] using word
  apply sep (o := L.back i) L.lapV (X := P) (Q := wpow L.V k ++ T) (by simpa only [List.append_assoc] using path) far
  rw [← st.src, Line.back, S.ev_append, L.vtx_sg jl]
  group

theorem Faced.front29 (F : Faced g) (sep : NoReturn.Separated O) (kg : g.B.k = 34)
    (op : g.B.front 29 (C.pt c.1)) : raw g.X c ≤ g.zero + 6 := by
  obtain ⟨T, word⟩ := op
  rw [List.append_assoc] at word
  have st := Str.rev g.B.phase word.symm g.B.src
  obtain ⟨_, dep⟩ := point_dep g.X c
  obtain ⟨V, ray⟩ := dep _ (Nat.le_refl _)
  have le := departure95 (k:=28) sep st (by rw [F]; exact ray : g.B.L.rev.IsRay _ (atPoint g.X c) V)
  have e := F.zero_mul
  change g.zero * _ = -(g.B.q + g.B.k * g.B.L.p) at e
  rw [kg] at e
  rw [Line.rev_p] at le
  apply Line.up_iff.mpr
  rw [Int.add_mul,e,← F.p_eq]
  omega

structure Window95 (K : Policy C) (h : Int) (P : List A) (w : Int → A) (v : Nat) (D U : List A)
    (k : Nat) (s : Int) (m i : Nat) (f₁ f₂ : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  range : Range97 K h
  run : LongRun R w v U k s
  base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)
  i1 : 1 ≤ i
  room : i + 3 ≤ m
  first : Placed P s v U k i f₁
  second : Placed P s v U k (i+1) f₂

namespace Window95
variable {f₁ f₂ : Mounted C (C.pt a.1) (C.pt b.1)}
    (Q : Window95 K h P w v D U k s m i f₁ f₂)
include Q
theorem ends (c : Nat) (f : Mounted C (C.pt a.1) (C.pt b.1)) (pf : Placed P s v U k c f) (F : Faced f) : EndsAt P (s + c * v + ((k * U.length : Nat) : Int)).toNat f := by
  refine ⟨?_, F⟩
  have h1 := pf.start
  have h2 := Q.run.run.start
  have big := Nat.mul_le_mul_right U.length Q.run.size
  have cv : (0 : Int) ≤ c * v := Int.mul_nonneg (by omega) (by omega)
  unfold Tile.en
  rw [pf.name, pf.count]; omega

/-- The last `k - 1` laps of the copy before the first missed one. -/
theorem previous (face : Faced f₁) {e : Nat} (ie : i = e + 1) : ∃ f₀ : Mounted C (C.pt a.1) (C.pt b.1), Neighbors P s v U k m e 1 f₀ f₁ ∧ Faced f₀ ∧ f₀.B.Before f₁.B ∧
    EndsAt P (s + e * v + ((k * U.length : Nat) : Int)).toNat f₀ := by
  subst ie
  have size := Q.run.size
  have T := Q.run.run
  have h2 := T.start
  have U0 := cur_pos R T.cur
  have fits := T.fits
  have big := Nat.mul_le_mul_right U.length size
  have cv : (0 : Int) ≤ e * v := Int.mul_nonneg (by omega) (by omega)
  have st := Q.first.start
  have off := T.offsetM (M := m) (i := e + 1) (by omega) (by have := Q.room; omega)
  rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at st off
  have ksum : k * U.length = U.length + (k - 1) * U.length := by
    conv => lhs; rw [show k = 1 + (k - 1) by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have cut : seg w (s + e * v + (U.length : Int)) ((k - 1) * U.length) = wpow U (k - 1) := by
    have c := T.copies e
    rw [ksum, seg_add, show k = 1 + (k - 1) by omega, wpow_add, show 1 + (k - 1) - 1 = k - 1 by omega] at c
    exact (List.append_inj c (by rw [length_seg, length_wpow, Nat.one_mul])).2
  obtain ⟨p, t, le, sg⟩ := seg_between w 0 (s + e * v + (U.length : Int)) (m * v) ((k - 1) * U.length) (by omega) (by omega)
  rw [cut] at sg
  have word : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ p ++ (wpow U (k - 1) ++ (t ++ D)) := by
    rw [Q.base, sg]; simp only [List.append_assoc]
  obtain ⟨f₀, n₀, c₀, p₀, _⟩ := mount Q.range.full (by have := Q.range.six; omega) T.cur word
  have F₀ : Faced f₀ := turned_same Q.range.orient face (Q.first.name.trans n₀.symm)
  have len : (f₀.B.P.length : Int) = P.length + (s + e * v) + U.length := by rw [p₀, List.length_append]; omega
  have en : (f₀.B.en : Int) = P.length + (s + e * v) + ((k * U.length : Nat) : Int) := by
    unfold Tile.en; rw [n₀, c₀]; omega
  refine ⟨f₀, ⟨n₀, by rw [c₀]; omega, by rw [Nat.one_mul]; exact len, Q.first, .inr rfl, by have := Q.room; omega, by decide⟩, F₀, Tile.before_of_le ?_, ⟨by omega, F₀⟩⟩
  unfold Tile.st; omega

/-- A sight relative to the right boundary is the same one copy further. -/
theorem shift [Ungapped O] {e : Nat} (ie : i = e + 1) {f₀ : Mounted C (C.pt a.1) (C.pt b.1)}
    (N : Neighbors P s v U k m e 1 f₀ f₁)
    (E₀ : EndsAt P (s + e * v + ((k * U.length : Nat) : Int)).toNat f₀)
    (F₁ : Faced f₁) (F₂ : Faced f₂) (ne : f₁.X ≠ f₂.X) :
    sight f₂.X f₁.X - f₂.zero = sight f₁.X f₀.X - f₁.zero := by
  have ab := (N.facts Q.run Q.base Q.range.six).1
  have E₁ := Q.ends i f₁ Q.first F₁
  have E₂ := Q.ends (i + 1) f₂ Q.second F₂
  have size := Q.run.size
  have start := Q.run.run.start
  have big := Nat.mul_le_mul_right U.length size
  have ev : (0 : Int) ≤ e * v := Int.mul_nonneg (by omega) (by omega)
  have y1 : (s + (i : Int) * v + ((k * U.length : Nat) : Int)).toNat = (s + (e : Int) * v + ((k * U.length : Nat) : Int)).toNat + v := by
    rw [ie, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
  have y2 : (s + ((i + 1 : Nat) : Int) * v + ((k * U.length : Nat) : Int)).toNat = (s + (e : Int) * v + ((k * U.length : Nat) : Int)).toNat + v + v := by
    rw [ie, Int.natCast_add, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.add_mul, Int.one_mul]; omega
  have off := Q.run.run.offsetM (M := m) (i := i + 1) (by omega) (by have := Q.room; omega)
  have U1 : U.length ≤ v := by have := Nat.le_mul_of_pos_left U.length (show 0 < k by omega); have := Q.run.run.fits; omega
  obtain ⟨F, M⟩ := Q.range.mv (lapStep S w v (C.pt a.1 * S.ev P))
  rw [y1] at E₁
  rw [y2] at E₂
  obtain ⟨m₁, _⟩ := EndsAt.moves Q.run.run.late.per Q.base (by omega) M (N.name.trans Q.first.name.symm) E₀ E₁
  obtain ⟨m₂, _, tr, eq⟩ := EndsAt.moves Q.run.run.late.per Q.base (by omega) M (Q.first.name.trans Q.second.name.symm) E₁ E₂
  have := Moved.sight M ab.symm ne.symm m₂ m₁ tr
  omega

variable [Ungapped O] [Narrow O]

/-- In matched coordinates the finish price forces the previous
sight to be at least 35. A prefix of 29 gives at most 6 + 28. -/
theorem cap34 (eq : k = 34) (spent : (views111 K).Spent h a b f₁.X c)
    (op : f₂.B.front 29 (C.pt c.1)) : False := by
  have H := Q.range
  have d := H.six
  have top := H.top
  have half := H.half
  have fk := Q.first.count
  have gk := Q.second.count
  have strip := Q.base
  rw [← List.append_assoc] at strip
  have room := Q.room
  have lo := Q.i1
  have ne := Placed.apartM Q.run.run (by omega) Q.first Q.second lo room strip
  have bef := Q.first.before Q.second Q.run.run.fits
  have diff : K.lap f₁.X.1 c.1 ≠ K.lap f₁.X.1 b.1 := spent.price_far.2
  have F₁ : Faced f₁ := by
    rcases f₁.way with e | e
    · have cl := Mounted.sees_all (f:=f₁) (g:=f₂) (by omega) bef.starts97
      rw [e] at cl
      exact False.elim (diff (f₂.B.lock K (by omega) f₂.way ne.symm cl op (by omega) (by omega) (by omega)).symm)
    · unfold Faced; rw [e, Line.rev_rev]
  have F₂ : Faced f₂ := turned_same H.orient F₁ (Q.first.name.trans Q.second.name.symm)
  have pair : Pair k f₁ f₂ :=
    ⟨Q.run.size, fk, gk, ne, Q.first.period.trans Q.second.period.symm, bef, F₁, F₂,
     Q.run.bounded strip Q.first lo (by omega) (by omega), Q.run.bounded strip Q.second (by omega) room (by omega)⟩
  have rawc := F₂.front29 H.sep (by omega) op
  have near : ¬ K.top + 4 ≤ dst (sight f₂.X f₁.X) (raw f₂.X c) := fun far =>
    diff ((fixed35 K ne.symm far).symm.trans (pair.price_next H (by omega)))
  have sY : sight f₂.X f₁.X ≤ f₂.zero + 34 := by unfold dst at near; omega
  obtain ⟨e, ie⟩ : ∃ e, i = e + 1 := ⟨i - 1, by omega⟩
  obtain ⟨f₀, N, _, before, E₀⟩ := Q.previous F₁ ie
  have ab := (N.facts Q.run Q.base d).1
  have k0 := N.size
  have price : K.lap f₁.X.1 f₀.X.1 = K.lap f₁.X.1 a.1 :=
    f₀.B.flip.charge K (by omega) f₀.way.rev ab ((f₀.B.closes_flip _).mpr (before.front (F₁.home (by omega))))
      (f₀.B.flip_front.mpr f₀.B.rear_base) (Nat.le_refl _) (Nat.le_refl _) (by show f₀.B.k + K.top ≤ f₀.B.k + f₀.B.k; omega)
  have shift := Q.shift ie N E₀ F₁ F₂ ne
  have cost := line_cost10 K ab.symm
  have low := F₁.low (by omega) pair.capF
  have dep := congrArg (C.ln f₁.X.1).up (f₂.B.depLock f₂.way ne.symm (pair.look H) op (by omega) (by omega) (by omega))
  change raw f₁.X c = raw f₁.X b at dep
  have cc := point_cost10 K f₁.X c
  have pr := F₁.prices K (by omega)
  have far : h < dst (K.lap f₁.X.1 a.1) (K.lap f₁.X.1 c.1) := spent.far
  have close : dst (K.lap f₁.X.1 b.1) (K.lap f₁.X.1 c.1) ≤ h := spent.near
  unfold dst at far close
  omega

theorem cut30 {X : Observer C} (F : Flank97 u k f₁ f₂) (E : Screen97 K h X a b u c)
    (big : 30 ≤ k) : ¬ f₂.B.front (k-5) (C.pt c.1) := by
  intro op
  by_cases e : f₁.X = X
  · have := E.own Q.range F e (f₂.B.less (by omega) op)
    by_cases eq : k = 34
    · subst X
      exact Q.cap34 eq E.spent (f₂.B.less (by omega) op)
    exact E.cap30 Q.range F (f₂.B.less (by omega) op)
  · exact E.cap25 Q.range F e (f₂.B.less (by omega) op)
end Window95
end Paths.Scene.Measure
