import InfiniteBurnside.Odd.Long.LongB2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Long runs, E2: eleven laps on the strip lie on a translate of the long run

`runs_inside`: `a → b` shows `i + 3 + j` copies of `W` with `i, j ≥ 1`, and the three copies behind the first `i` ones are missed. `S` is a maximal long run of the
periodic word. The point `u` leaves the base like an end of the line of the first missed copy of `S`, and `z` like an end of the line of the third one. Then **every interval of
eleven laps of a current line in the periodic word is a part of a translate of `S`**.

`between`: so eleven laps on `a → b` between the beginning of one copy of `S` and the end of the next one lie on one of these two lines.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {a b u z : Point C} {w : Int → A} {v k m i j c x : Nat} {s t : Int} {U U' P D : List A} {n₁ n₃ : Line O}

theorem RoundRun.flip (T : RoundRun R w v U k s) : RoundRun R (rv S.bar w) v (S.winv U) k (v - s - ((k * U.length : Nat) : Int)) := by
  have lU := S.length_winv U
  have h1 := T.start
  have h2 := T.stop
  refine ⟨reversed_late T.late, R.cur_inv _ T.cur, ?_, by rw [lU]; exact T.fits, by rw [lU]; omega, by rw [lU]; omega⟩
  rw [lU, seg_rv, ← S.winv_wpow, ← T.pow]
  congr 1
  have := seg_per T.late.per (-(v - s - ((k * U.length : Nat) : Int)) - ((k * U.length : Nat) : Int)) 1 (k * U.length)
  rw [← this]; congr 1; omega

theorem base_flip (L : Late R w v) {x y : G} (base : O.pref (x⁻¹ * y) = P ++ (seg w 0 (m * v) ++ D)) :
    O.pref (y⁻¹ * x) = S.winv D ++ (seg (rv S.bar w) 0 (m * v) ++ S.winv P) := by
  rw [reflect O, base, S.winv_append, S.winv_append, List.append_assoc]
  congr 2
  rw [← rv_copies (S := S) (m := m) L.per (m * v)]; congr 2; omega

/-- A third point with the cut of an end keeps the same laps of every run on the base. -/
theorem LikeEnd.front {x y t : G} {n : Line O} (e : LikeEnd O n x y t) {f : Tile O x y} {l : Nat} (le : l ≤ f.k) (op : f.opens n.rev.back l) : f.front l t := by
  obtain ⟨l₀, e⟩ := e
  obtain ⟨l₁, r⟩ := op
  exact ((e (l₀ + l₁) (by omega)).1 _ (f.less le f.front_base)).mpr (r _ (by omega))

theorem LikeEnd.swap {x y t : G} {n : Line O} (e : LikeEnd O n x y t) : LikeEnd O n y x t := by
  obtain ⟨l₀, e⟩ := e
  exact ⟨l₀, fun l hl => ⟨(e l hl).2, (e l hl).1⟩⟩

/-- The strip with three missed copies and the cuts of `u` and `z`. -/
structure ThreeMissed (a b u z : Point C) (P : List A) (w : Int → A) (v : Nat) (D : List A) (U : List A) (k : Nat) (s : Int) (m i j : Nat)
    (f₁ f₃ : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  run : LongRun R w v U k s
  base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)
  count : m = i + 3 + j
  i1 : 1 ≤ i
  j1 : 1 ≤ j
  first : Placed P s v U k i f₁
  third : Placed P s v U k (i + 2) f₃
  cutU : ∃ n, C.Way f₁.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt u.1)
  cutZ : ∃ n, C.Way f₃.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt z.1)
  missU : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (i * v + 1)
  missZ : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j * v + 1)

variable {f₁ f₃ : Mounted C (C.pt a.1) (C.pt b.1)}

theorem ThreeMissed.runs_inside (H : ThreeMissed a b u z P w v D U k s m i j f₁ f₃) (fr : Framed O) (loss : Lost3 O) (d : O.d = 6) (full : C.Full)
    (cur : R.Cur U') (pow : seg w t (11 * U'.length) = wpow U' 11) :
    U' = U ∧ ∃ (l : Nat) (q : Int), t = s + ((l * U.length : Nat) : Int) + q * v ∧ l + 11 ≤ k := by
  have size := H.run.size
  have cm := H.count
  have i1 := H.i1
  have j1 := H.j1
  have strip := H.base
  rw [← List.append_assoc] at strip
  obtain ⟨s', q', r, hs⟩ := roundRunAt H.run.run.late cur (by decide) pow
  -- a copy on the line of a copy of `S` is a part of it
  have same : ∀ {f g : Mounted C (C.pt a.1) (C.pt b.1)} {c : Nat}, 1 ≤ c → c + 2 ≤ m → Placed P s v U k c f → Placed P s' v U' 11 c g → f.X = g.X →
      U' = U ∧ ∃ (l : Nat) (q : Int), t = s + ((l * U.length : Nat) : Int) + q * v ∧ l + 11 ≤ k := by
    intro f g c c1 cm pf pg e
    obtain ⟨dir, l, hl, le⟩ := Mounted.most d f g e (by rw [pf.count]; omega) (by rw [pg.count]; omega)
      (H.run.bounded strip pf c1 cm (by rw [pf.count]; omega))
    have name : U' = U := by rw [← pg.name, ← pf.name, dir]
    rw [pg.count, pf.count] at le
    have h1 := pf.start
    have h2 := pg.start
    rw [pf.name] at hl
    refine ⟨name, l, -q', ?_, le⟩
    rw [Int.neg_mul]; omega
  by_cases lt : s' < s
  · obtain ⟨g, pg⟩ := r.placeM full (by omega) strip i1 (by omega)
    by_cases e : f₁.X = g.X
    · exact same i1 (by omega) H.first pg e
    exfalso
    have h1 := H.first.start
    have h2 := pg.start
    have o := Mounted.ordered d (f := g) (g := f₁) (Ne.symm e) (by rw [pg.count]; omega) (by rw [H.first.count]; omega)
      (by unfold Tile.st; omega)
    obtain ⟨n, way, like⟩ := H.cutU
    have op := Mounted.sees_before fr loss d (f := g) (g := f₁) (Ne.symm e) (by rw [pg.count]; omega) (by rw [H.first.count]; omega) (Nat.le_of_lt o.2) way.rev
    have fu := like.front (by omega) op
    exact pg.miss r (by decide) H.base (by omega) H.missU (g.B.less (by rw [pg.count]; omega) fu)
  · obtain ⟨g, pg⟩ := r.placeM full (by omega) strip (i := i + 2) (by omega) (by omega)
    by_cases e : f₃.X = g.X
    · exact same (by omega) (by omega) H.third pg e
    exfalso
    have h1 := H.third.start
    have h2 := pg.start
    obtain ⟨n, way, like⟩ := H.cutZ
    have cl := Mounted.sees_after fr loss d (f := f₃) (g := g) e (by rw [H.third.count]; omega) (by rw [pg.count]; omega)
      (by unfold Tile.st; omega) way.rev
    have op : g.B.flip.opens n.rev.back (g.B.k - 9) := (g.B.opens_flip _).mpr cl
    have fz := like.swap.front (f := g.B.flip) (by show g.B.k - 9 ≤ g.B.k; omega) op
    have pz := pg.flip H.base (by omega)
    rw [show m - 1 - (i + 2) = j by omega] at pz
    exact pz.miss r.flip (by decide) (base_flip r.late H.base) (by omega) H.missZ (g.B.flip.less (by rw [pg.count]; omega) fz)

/-- Two consecutive copies `A`, `B` of the long run. Of the earlier one `x` laps may be cut off at the beginning (`x = 1` for the copy before the first missed one). -/
structure Neighbors (P : List A) (s : Int) (v : Nat) (U : List A) (k m c x : Nat) (A B : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  name : A.B.L.V = U
  size : A.B.k + x = k
  start : (A.B.P.length : Int) = P.length + (s + c * v) + ((x * U.length : Nat) : Int)
  next : Placed P s v U k (c + 1) B
  inside : 1 ≤ c ∨ x = 1
  room : c + 3 ≤ m
  few : x ≤ 1

/-- **Eleven laps between the beginning of `A` and the end of `B` lie on `A` or on `B`.** -/
theorem ThreeMissed.between (H : ThreeMissed a b u z P w v D U k s m i j f₁ f₃) (fr : Framed O) (loss : Lost3 O) (d : O.d = 6) (full : C.Full)
    {A B : Mounted C (C.pt a.1) (C.pt b.1)} (N : Neighbors P s v U k m c x A B) (g : Mounted C (C.pt a.1) (C.pt b.1)) (g11 : g.B.k = 11)
    (lo : A.B.st ≤ g.B.st) (hi : g.B.en ≤ B.B.en) : g.X = A.X ∨ g.X = B.X := by
  have size := H.run.size
  have T := H.run.run
  have t1 := T.start
  have t2 := T.stop
  have fits := T.fits
  have U0 := cur_pos R T.cur
  have a1 := N.start
  have b1 := N.next.start
  have bL : B.B.L.V.length = U.length := by rw [N.next.name]
  have few := N.few
  have offB := T.offsetM (M := m) (i := c + 1) (by omega) (by have := N.room; omega)
  have cv : (0 : Int) ≤ c * v := Int.mul_nonneg (by omega) (by omega)
  have cU : U.length ≤ v := by have := Nat.le_mul_of_pos_left U.length (show 0 < k by omega); omega
  have st0 : (P.length : Int) ≤ A.B.P.length := by
    rcases N.inside with h | h
    · have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ c by omega) (Int.natCast_nonneg v)
      omega
    · subst h; omega
  rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at b1 offB
  unfold Tile.st at lo
  unfold Tile.en at hi
  rw [N.next.count, bL] at hi
  rw [g11] at hi
  have cutg : seg w ((g.B.P.length : Int) - P.length) (11 * g.B.L.V.length) = wpow g.B.L.V 11 := by
    have h : P ++ seg w 0 (m * v) ++ D = g.B.P ++ (wpow g.B.L.V 11 ++ g.B.T) := by
      rw [List.append_assoc, ← H.base, g.B.word, g11]
    have := within_strip h (by omega) (by rw [length_wpow]; omega)
    rwa [length_wpow] at this
  obtain ⟨name, l, q, ht, le⟩ := H.runs_inside fr loss d full (g.way.cur g.X.2) cutg
  rw [name] at hi
  have lk := Nat.mul_le_mul_right U.length le
  rw [Nat.add_mul] at lk
  have gk : 6 ≤ g.B.k := by omega
  have ak := N.size
  have vp := T.late.v_pos
  have q1 : (c : Int) ≤ q := by
    apply Int.le_of_not_gt; intro bad
    have := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ c by omega) (Int.natCast_nonneg v)
    rw [Int.add_mul, Int.one_mul] at this
    omega
  have q2 : q ≤ c + 1 := by
    apply Int.le_of_not_gt; intro bad
    have := Int.mul_le_mul_of_nonneg_right (show (c : Int) + 2 ≤ q by omega) (Int.natCast_nonneg v)
    rw [Int.add_mul] at this
    omega
  have gL : g.B.L.V.length = U.length := by rw [name]
  rcases (by omega : q = c ∨ q = c + 1) with e | e
  · left
    apply Classical.byContradiction
    intro ne
    have aL : A.B.L.V.length = U.length := by rw [N.name]
    have ksum : A.B.k * U.length + x * U.length = k * U.length := by rw [← Nat.add_mul, ak]
    refine Mounted.not_inside (f := g) (g := A) d ne (i := 0) (by omega) (by omega) ?_ ?_
    · unfold Tile.st; omega
    · unfold Tile.st Tile.en
      rw [gL, aL]; rw [e] at ht; omega
  · right
    apply Classical.byContradiction
    intro ne
    rw [e, Int.add_mul, Int.one_mul] at ht
    refine Mounted.not_inside (f := g) (g := B) d ne (i := 0) (by omega) (by rw [N.next.count]; omega) ?_ ?_
    · unfold Tile.st; omega
    · unfold Tile.st Tile.en
      rw [gL, bL, N.next.count]; omega

end Paths.Scene.Measure
