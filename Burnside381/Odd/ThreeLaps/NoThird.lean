import Burnside381.Odd.ThreeLaps.StripRun
import Burnside381.Odd.Step.ThirdLine

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Long runs, E2: there is no third line

`A` and `B` are two runs on `a → b`, `A` before `B`. The observer is the line of `B`, and its price is read from the end toward `b` (`face`). A third line in the sense of (E1) for the
line of `A` would put eleven laps of its own on `a → b`, between the beginning of `A` and the end of `B` (`no_third`).

The text reads from the end `B⁺` toward `a`. Here everything is compared on the path `a → B⁺`:
* `tree_tile`: laps that are counted in the tree of the observer, as a tile on the path, with its place;
* the eleven laps end at the end of `B` or before, since neither of the two lines contains six laps of the other one;
* they begin at the beginning of `A` or later, by the order of the cuts in the tree;
* up to the end of `B` the paths `a → B⁺` and `a → b` are the same.
-/

namespace Paths.Scene.Measure
open Clock LapD
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}

/-- A tile can be read on another path with the same beginning. -/
theorem Tile.carry {x y y' : G} (f : Tile O x y) {E : List A} (e : E <+: O.pref (x⁻¹ * y)) (e' : E <+: O.pref (x⁻¹ * y')) (le : f.en ≤ E.length) :
    ∃ f' : Tile O x y', f'.L = f.L ∧ f'.q = f.q ∧ f'.k = f.k ∧ f'.P = f.P := by
  obtain ⟨T, h⟩ := (before_take f.front_base e (by rw [List.length_append, length_wpow]; exact le)).trans e'
  exact ⟨⟨f.L, f.q, f.k, f.P, T, f.phase, by rw [← h, List.append_assoc], f.src⟩, rfl, rfl, rfl, rfl⟩

/-- **The counted laps of a line in the tree of `X`, as a tile on the path from the back end of `X`.** -/
theorem tree_tile {X : α} (hX : C.line X) (n : C.Dir X) (p : G) {m : Nat}
    (ag : Line.Agree (C.ln X) (fun _ => p) n.e.1 ((tree hX).cut n m)) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ τ : Tile O ((C.ln X).back i) p, τ.L = n.1 ∧ τ.q = (n.run hX).q ∧ τ.k = m ∧
      (τ.P.length : Int) = (C.ln X).W.length + ((tree hX).cut n 0 - (C.ln X).pos i) := by
  let ρ := n.run hX
  have q0 := ρ.q_ge
  have mp : (0 : Int) ≤ (m : Int) * n.1.p := Int.mul_nonneg (by omega) (by omega)
  have top : ρ.at (ρ.q + m * n.1.p) ≤ (tree hX).cut n m := by
    show _ ≤ ρ.at ρ.q + (m : Int) * n.1.p
    unfold Line.Run.at; omega
  obtain ⟨j₀, r⟩ := ρ.read (by omega : ρ.s ≤ ρ.q + m * n.1.p) ag top
  obtain ⟨i₀, r⟩ := r j₀ (Nat.le_refl _)
  refine ⟨i₀ + ρ.i₁, fun i hi => ?_⟩
  obtain ⟨T, word⟩ := r i (by omega)
  have cut : sg n.1.lab ρ.s (ρ.q + m * n.1.p) = sg n.1.lab ρ.s ρ.q ++ wpow n.1.V m := by
    rw [sg_split n.1.lab q0 (by omega : ρ.q ≤ ρ.q + m * n.1.p), n.1.sg_phase ρ.q_phase m rfl]
  refine ⟨⟨n.1, ρ.q, m, ρ.U i ++ sg n.1.lab ρ.s ρ.q, T, ρ.q_phase, ?_, (ρ.src_at (by omega) q0).symm⟩, rfl, rfl, rfl, ?_⟩
  · have word : O.pref (((C.ln X).back i)⁻¹ * p) = _ := word
    rw [word, cut]; simp only [List.append_assoc]
  · have h := ρ.len_to (i := i) (by omega) q0
    show ((ρ.U i ++ sg n.1.lab ρ.s ρ.q).length : Int) = _ + (ρ.at ρ.q + 0 * (n.1.p : Int) - _)
    rw [h]; omega

/-- The place of a run on a path is fixed by its phase. -/
theorem Tile.place {x y : G} {f g : Tile O x y} (e : f.L = g.L) (fk : O.d ≤ f.k) (gk : O.d ≤ g.k) : (f.P.length : Int) - f.q = g.P.length - g.q := by
  obtain ⟨r, U, ray⟩ := g.L.exists_ray y
  have h := f.address fk (by rw [e]; exact ray)
  have h' := g.address gk ray
  omega

variable {w : Int → A} {U P D : List A} {a b t : Point C} {A B : Mounted C (C.pt a.1) (C.pt b.1)}

/-- **Eleven laps in the tree of `B` toward `a`, before the last lap of `A`, lie on the base between `A` and `B`.** -/
theorem tree_laps (d : O.d = 6) (face : B.B.L.rev = C.ln B.X.1) (kb : 6 ≤ B.B.k) (order : A.B.en ≤ B.B.en)
    (n r : C.Dir B.X.1) (hn : n.1 = A.B.L.rev) (ag : Line.Agree (C.ln B.X.1) n.e.1 r.e.1 ((tree B.X.2).cut r 11))
    (early : (tree B.X.2).cut r 11 ≤ (tree B.X.2).cut n 11) (ka : 11 ≤ A.B.k) :
    ∃ g : Mounted C (C.pt a.1) (C.pt b.1), g.B.k = 11 ∧ C.Way g.X.1 r.1 ∧ A.B.st ≤ g.B.st ∧ g.B.en ≤ B.B.en := by
  let L := C.ln B.X.1
  have hL : L.back = B.B.L.rev.back := by show (C.ln B.X.1).back = _; rw [← face]
  -- the base up to the end of `B` is a part of the path to the end
  obtain ⟨n₀, home⟩ := B.B.home (by omega)
  have home : ∀ i, n₀ ≤ i → B.B.P ++ wpow B.B.L.V B.B.k <+: O.pref ((C.pt a.1)⁻¹ * L.back i) := by
    intro i hi; rw [hL]; exact home i hi
  have len : (B.B.P ++ wpow B.B.L.V B.B.k).length = B.B.en := by rw [List.length_append, length_wpow]; rfl
  -- `A` in the tree
  have shows : Line.Shows L.back n.1 (-(A.B.q + A.B.k * A.B.L.p)) A.B.k (C.pt a.1) := by
    refine ⟨by rw [hn]; exact A.B.L.rev_phase (A.B.phase.add _), n₀, fun i hi => ?_⟩
    obtain ⟨f', e1, e2, e3, e4⟩ := A.B.carry B.B.front_base (home i hi) (by rw [len]; exact order)
    have b := Str_as_block f'.flip.str
    have fl : f'.flip.L = n.1 := by show f'.L.rev = _; rw [e1, hn]
    have fq : f'.flip.q = -(A.B.q + A.B.k * A.B.L.p) := by show -(f'.q + f'.k * f'.L.p) = _; rw [e1, e2, e3]
    have fk : f'.flip.k = A.B.k := e3
    rw [fl, fq, fk] at b
    exact b
  obtain ⟨sq, aga⟩ := (n.run B.X.2).of_shows (s := fun _ => C.pt a.1) (by omega) ⟨0, fun _ _ => shows⟩
  have qle : (n.run B.X.2).q ≤ -(A.B.q + A.B.k * A.B.L.p) := n.1.up_le_phase shows.1 sq
  have pn : (n.1.p : Int) = A.B.L.p := by rw [hn, Line.rev_p]
  have agn : Line.Agree L (fun _ => C.pt a.1) n.e.1 ((tree B.X.2).cut n A.B.k) := by
    refine aga.mono ?_
    show (n.run B.X.2).at (n.run B.X.2).q + (A.B.k : Int) * n.1.p ≤ _
    unfold Line.Run.at; omega
  have upn := (tree B.X.2).cut_mono n (show (11 : Int) ≤ A.B.k by omega)
  have agr : Line.Agree L (fun _ => C.pt a.1) r.e.1 ((tree B.X.2).cut r 11) := (agn.mono (Int.le_trans early upn)).trans ag
  obtain ⟨i₁, tr⟩ := tree_tile B.X.2 r (C.pt a.1) (m := 11) agr
  obtain ⟨i₂, ta⟩ := tree_tile B.X.2 n (C.pt a.1) (m := A.B.k) agn
  obtain ⟨T₀, w₀⟩ := (B.B.str.mono (show O.d ≤ B.B.k by omega)).word
  obtain ⟨i₃, ends⟩ := Line.to_end B.B.phase w₀ B.B.src B.B.k
  let i := n₀ + i₁ + i₂ + i₃ + B.B.L.Z.length + ((tree B.X.2).cut r 0).natAbs
  obtain ⟨τ, t1, t2, t3, t4⟩ := tr i (by omega)
  obtain ⟨σ, s1, s2, s3, s4⟩ := ta i (by omega)
  obtain ⟨m', m1, _, _, whole⟩ := ends i (by omega)
  have whole : O.pref ((C.pt a.1)⁻¹ * L.back i) = B.B.P ++ (wpow B.B.L.V m' ++ B.B.L.Z) := by rw [hL]; exact whole
  -- the three tiles on `a → B⁺`
  obtain ⟨Y, hY, nY, wY⟩ := r.2
  let g : Mounted C (C.pt a.1) (L.back i) := ⟨τ.flip, ⟨Y, hY⟩, by show C.Way Y τ.L.rev; rw [t1]; exact wY.rev⟩
  let B' : Mounted C (C.pt a.1) (L.back i) := ⟨⟨B.B.L, B.B.q, m', B.B.P, B.B.L.Z, B.B.phase, whole, B.B.src⟩, B.X, B.way⟩
  have gB : g.X ≠ B.X := fun e => nY (congrArg Subtype.val e)
  have gk : g.B.k = 11 := t3
  have tot := g.B.total
  have totB := B'.B.total
  have tf := τ.flip_en
  have tst : g.B.st = τ.T.length := τ.flip_st
  have tt := τ.total
  have pos := L.pos_le i
  have far : g.B.en ≤ B'.B.en := by
    have e1 : g.B.T.length = τ.P.length := S.length_winv _
    have e2 : B'.B.T.length = B.B.L.Z.length := rfl
    have t4 : (τ.P.length : Int) = L.W.length + ((tree B.X.2).cut r 0 - L.pos i) := t4
    omega
  have vB : B'.B.L.V.length = B.B.L.V.length := rfl
  have kB : B'.B.k = m' := rfl
  have stB : B'.B.st = B.B.st := rfl
  have bb := Nat.mul_le_mul_right B.B.L.V.length kb
  have gg := Nat.mul_le_mul_right g.B.L.V.length (show 6 ≤ g.B.k by omega)
  have close : g.B.en ≤ B.B.en := by
    apply Nat.le_of_not_gt
    intro out
    by_cases le : B.B.st ≤ g.B.st
    · refine Mounted.not_inside (f := g) (g := B') d gB (i := 0) (by omega) (by omega) (by omega) ?_
      unfold Tile.en Tile.st at *; omega
    · refine Mounted.not_inside (f := B') (g := g) d gB.symm (i := 0) (by omega) (by omega) (by omega) ?_
      unfold Tile.en Tile.st at *; omega
  -- the beginning of `A`
  have begin_ : A.B.st ≤ g.B.st := by
    obtain ⟨f', e1, e2, e3, e4⟩ := A.B.carry B.B.front_base (home i (by omega)) (by rw [len]; exact order)
    have fl : f'.L = σ.flip.L := by show _ = σ.L.rev; rw [e1, s1, hn, Line.rev_rev]
    have pl := Tile.place fl (by omega) (by show O.d ≤ σ.k; omega)
    have fq : σ.flip.q = -(σ.q + σ.k * σ.L.p) := rfl
    have mul : (σ.k : Int) * σ.L.p = A.B.k * A.B.L.p := by rw [s3, s1, pn]
    have sst : σ.flip.P.length = σ.T.length := S.length_winv _
    have st := σ.total
    have le : τ.en ≤ σ.en := by
      have v1 : ((τ.k * τ.L.V.length : Nat) : Int) = 11 * r.1.p := by rw [t3, t1, r.1.length_V]; omega
      have v2 : ((σ.k * σ.L.V.length : Nat) : Int) = A.B.k * n.1.p := by rw [s3, s1, n.1.length_V, Int.natCast_mul]
      have c1 : (tree B.X.2).cut r 11 = (tree B.X.2).cut r 0 + 11 * r.1.p := by
        show (r.run B.X.2).at _ + 11 * (r.1.p : Int) = (r.run B.X.2).at _ + 0 * (r.1.p : Int) + 11 * r.1.p; omega
      have c2 : (tree B.X.2).cut n A.B.k = (tree B.X.2).cut n 0 + A.B.k * n.1.p := by
        show (n.run B.X.2).at _ + (A.B.k : Int) * (n.1.p : Int) = (n.run B.X.2).at _ + 0 * (n.1.p : Int) + A.B.k * n.1.p; omega
      unfold Tile.en; omega
    have ap : f'.P.length = A.B.st := by rw [e4]; rfl
    omega
  -- back to the base
  obtain ⟨g', h1, h2, h3, h4⟩ := g.B.carry (home i (by omega)) B.B.front_base (by rw [len]; exact close)
  refine ⟨⟨g', g.X, by rw [h1]; exact g.way⟩, h3.trans gk, wY, ?_, ?_⟩
  · show A.B.st ≤ g'.P.length; rw [h4]; exact begin_
  · show g'.P.length + g'.k * g'.L.V.length ≤ _; rw [h1, h3, h4]; exact close

variable [Ungapped O]

/-- **(E2) There is no third line**, if eleven laps between the beginning of `A` and the end of `B` always lie on one of these two lines. -/
theorem no_third (d : O.d = 6) (six : 6 ≤ O.d) (face : B.B.L.rev = C.ln B.X.1) (ab : A.X ≠ B.X) (ka : 11 ≤ A.B.k) (kb : 6 ≤ B.B.k) (order : A.B.en ≤ B.B.en)
    (only : ∀ g : Mounted C (C.pt a.1) (C.pt b.1), g.B.k = 11 → A.B.st ≤ g.B.st → g.B.en ≤ B.B.en → g.X = A.X ∨ g.X = B.X) : ¬ ThirdLine six B.X A.X t := by
  rintro ⟨n, r, wn, _, wr, _, F⟩
  let K := Policy.safePolicy C six
  have low := K.low_ge
  have de : O.d = O.e + 1 := rfl
  have e5 : ((O.d - 1 : Nat) : Int) = 5 := by omega
  let T := tree B.X.2
  have d6 : T.d = 6 := by show (O.d : Int) = 6; omega
  let n' : C.Dir B.X.1 := ⟨A.B.L.rev, A.X.1, A.X.2, distinct ab, A.way.rev⟩
  have eleven : T.d + (gatesOf O.d K.low K.top).e = 11 := by show T.d + ((O.d - 1 : Nat) : Int) = 11; omega
  have lo11 : (11 : Int) ≤ (gatesOf O.d K.low K.top).lo := by show (11 : Int) ≤ (K.low : Int); omega
  have split := F.split
  have front := F.front
  have back := F.back
  have early := F.early
  rw [eleven] at split back early
  have up := T.cut_mono r lo11
  have key : Line.Agree (C.ln B.X.1) n'.e.1 r.e.1 (T.cut r 11) ∧ T.cut r 11 ≤ T.cut n' 11 := by
    have cases : n = n' ∨ n.rev = n' := by
      rcases ways wn A.way.rev with e | e
      · exact .inl (Subtype.ext e)
      · right; apply Subtype.ext; show n.1.rev = _; rw [e, Line.rev_rev]
    rcases cases with e | e
    · rw [← e]
      exact ⟨T.mono _ _ _ _ front up, Int.le_trans up early⟩
    · rw [← e]
      refine ⟨back, ?_⟩
      have h1 : T.b n.rev < T.cut n.rev T.d := T.early n.rev
      have h2 : T.b n.rev = T.b n := T.b_rev n
      have h3 := T.cut_mono n.rev (show T.d ≤ 11 by omega)
      have split : T.cut r 11 < T.b n := split
      omega
  obtain ⟨g, g1, g2, g3, g4⟩ := tree_laps d face kb order n' r rfl key.1 key.2 ka
  rcases only g g1 g3 g4 with e | e
  · exact wr (by rw [← e]; exact g2)
  · obtain ⟨Y, hY, nY, wY⟩ := r.2
    have h : g.X = ⟨Y, hY⟩ := by
      apply Classical.byContradiction
      intro ne
      exact (ways_diff g2 wY g.X.2 hY (fun x => ne (Subtype.ext x))).1 0 ⟨fun x => by rw [Int.add_zero], fun x => by rw [Int.add_zero]⟩
    exact nY (congrArg Subtype.val (h.symm.trans e))

variable {u z : Point C} {v k m i j c x : Nat} {s : Int} {f₁ f₃ : Mounted C (C.pt a.1) (C.pt b.1)}

theorem Neighbors.facts (N : Neighbors P s v U k m c x A B) (T : LongRun R w v U k s) (base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)) (d : O.d = 6) :
    A.X ≠ B.X ∧ A.B.en ≤ B.B.en ∧ 25 ≤ A.B.k ∧ 26 ≤ B.B.k ∧ (C.ln B.X.1).p = (C.ln A.X.1).p := by
  have size := T.size
  have fits := T.run.fits
  have few := N.few
  have ak := N.size
  have a1 := N.start
  have b1 := N.next.start
  have bk := N.next.count
  have U0 := cur_pos R T.run.cur
  have strip := base
  rw [← List.append_assoc] at strip
  have big := Nat.mul_le_mul_right U.length size
  rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at b1
  have xU : x * U.length ≤ U.length := by have := Nat.mul_le_mul_right U.length few; omega
  have ksum : A.B.k * U.length + x * U.length = k * U.length := by rw [← Nat.add_mul, ak]
  have aL : A.B.L.V.length = U.length := by rw [N.name]
  have bL : B.B.L.V.length = U.length := by rw [N.next.name]
  refine ⟨fun e => ?_, ?_, by omega, by omega, ?_⟩
  · obtain ⟨_, l, hl, _⟩ := Mounted.most d B A e.symm (by omega) (by omega)
      (T.bounded strip N.next (by omega) (by have := N.room; omega) (by omega))
    omega
  · unfold Tile.en
    rw [aL, bL, bk]; omega
  · have pa : A.B.L.p = (C.ln A.X.1).p := by rcases A.way with e | e <;> rw [e] <;> rfl
    have pb : B.B.L.p = (C.ln B.X.1).p := by rcases B.way with e | e <;> rw [e] <;> rfl
    rw [← pa, ← pb, ← A.B.L.length_V, ← B.B.L.length_V, aL, bL]

namespace ThreeMissed
variable (H : ThreeMissed a b u z P w v D U k s m i j f₁ f₃) (N : Neighbors P s v U k m c x A B)
include H N

/-- No third line between two neighboring copies of the long run. -/
theorem no_third (fr : Framed O) (loss : Lost3 O) (d : O.d = 6) (six : 6 ≤ O.d) (full : C.Full) (face : B.B.L.rev = C.ln B.X.1) : ¬ ThirdLine six B.X A.X t := by
  obtain ⟨ab, order, ka, kb, _⟩ := N.facts H.run H.base d
  exact Measure.no_third d six face ab (by omega) (by omega) order (fun g g1 lo hi => H.between fr loss d full N g g1 lo hi)

/-- **(E2)** A point which follows either direction of `A` for eleven laps, seen from the deciding end of `B`, is read on `B` at its own departure, or at the price of `A`. -/
theorem clock (fr : Framed O) (loss : Lost3 O) (d : O.d = 6) (six : 6 ≤ O.d) (full : C.Full) (face : B.B.L.rev = C.ln B.X.1) {n : C.Dir B.X.1}
    (way : C.Way A.X.1 n.1) (on : Follows B.X t n 11) :
    (Policy.safePolicy C six).lap B.X.1 t.1 = raw B.X t ∨ (Policy.safePolicy C six).lap B.X.1 t.1 = (Policy.safePolicy C six).lap B.X.1 A.X.1 := by
  obtain ⟨ab, _, _, _, per⟩ := N.facts H.run H.base d
  have de : O.d = O.e + 1 := rfl
  have on' : Follows B.X t n (O.d + O.e) := by rw [show (O.d : Int) + O.e = 11 by omega]; exact on
  rcases on'.third six ab way (by omega) with h | h | ⟨r, h⟩
  · exact .inl h
  · exact .inr h
  · exact (H.no_third N fr loss d six full face ⟨n, r, way, on', h⟩).elim

/-- Its price is not above the one of `A`. -/
theorem not_above [Narrow O] (fr : Framed O) (loss : Lost3 O) (d : O.d = 6) (six : 6 ≤ O.d) (full : C.Full) (face : B.B.L.rev = C.ln B.X.1) {n : C.Dir B.X.1}
    (way : C.Way A.X.1 n.1) (on : Follows B.X t n 11) :
    (Policy.safePolicy C six).lap B.X.1 t.1 ≤ (Policy.safePolicy C six).lap B.X.1 A.X.1 := by
  have ab := (N.facts H.run H.base d).1
  have e := (on.mono (show (O.d : Int) ≤ 11 by omega)).raw_eq
  have l := exit_le (Policy.safePolicy C six) ab way
  rcases H.clock N fr loss d six full face way on with h | h <;> omega

/-- **(E4b)** A point with a price on `B` above the one of `A` is at most 14 departures from the sight of `B` on `A`. -/
theorem arm14 [Narrow O] (fr : Framed O) (loss : Lost3 O) (d : O.d = 6) (six : 6 ≤ O.d) (full : C.Full) (face : B.B.L.rev = C.ln B.X.1)
    (high : (Policy.safePolicy C six).lap B.X.1 A.X.1 < (Policy.safePolicy C six).lap B.X.1 t.1) : dst (sight A.X B.X) (raw A.X t) ≤ 14 := by
  obtain ⟨ab, _, _, _, per⟩ := N.facts H.run H.base d
  have de : O.d = O.e + 1 := rfl
  have h := short_arm six ab (by omega) high (H.no_third N fr loss d six full face)
  omega

end ThreeMissed

end Paths.Scene.Measure
