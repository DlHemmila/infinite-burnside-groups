import InfiniteBurnside.Odd.ThreeLaps.OnePoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-!
# Long runs, E4, steps 3 and 4: laps toward `b`

`X` is the line of `f`, read from the end toward `b`, and `g` is the next copy. Steps 3 and 4 of E4:

* `no_return`: seen from a remote point of its own line, a run is not shown toward `b`. This replaces the use of (O) in the text.
* `toward_b` (E4e): counted laps of a line `M`, seen from the end of `X` toward `b`, lie on `a → b`, between the beginning of `f` and the end of `g`, if they start
  behind nine laps of a line `R` which `b` follows, and end before the 25th counted lap of `g`.
* `raw_b`: so `b` is read on `X` at its own departure.
-/

namespace Paths.Scene.Measure
open Clock LapD
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}

theorem pref_self (y : G) : O.pref (y⁻¹ * y) = [] := by
  have h := reflect O y y
  have e : O.pref (y⁻¹ * y) = S.winv (O.pref (y⁻¹ * y)) := h
  have l := O.pref_pref (y⁻¹ * y)
  rw [inv_mul] at l ⊢
  exact O.pref_one

/-- A run is not shown from a remote point of its own line in the direction toward this point. -/
theorem no_return {x y : G} (B : Tile O x y) : ∃ n : Nat, ∀ i, n ≤ i → ¬ B.rear O.d (B.L.rev.back i) := by
  refine ⟨(B.q + B.k * B.L.p).toNat, fun i hi op => ?_⟩
  obtain ⟨r, V, g⟩ := B.L.rev.exists_ray (B.L.rev.back i)
  obtain ⟨e, W, h⟩ := B.L.exists_ray (B.L.rev.back i)
  have lo := B.rear_bound op (Nat.le_refl _) g
  have up := depAhead h
  have pi := B.L.pos_le i
  have dk : ((B.k : Int) - O.d) * B.L.p + O.d * B.L.p = B.k * B.L.p := by rw [← Int.add_mul, Int.sub_add_cancel]
  obtain ⟨P, T, w, _⟩ := Line.bridge (k := O.d) g h (B.phase.add ((B.k : Int) - O.d)) lo (by omega) (Nat.le_refl _)
  rw [pref_self] at w
  have l := congrArg List.length w
  simp only [List.length_append, length_wpow, List.length_nil] at l
  have := Nat.mul_pos O.d_pos B.V_pos
  omega

/-- Laps seen from another point with the same end. -/
theorem Tile.carry_rear {x x' y : G} (f : Tile O x y) {E : List A} (e : E <:+ O.pref (x⁻¹ * y)) (e' : E <:+ O.pref (x'⁻¹ * y))
    (le : f.k * f.L.V.length + f.T.length ≤ E.length) : ∃ f' : Tile O x' y, f'.L = f.L ∧ f'.q = f.q ∧ f'.k = f.k ∧ f'.T = f.T := by
  have i1 : S.winv E <+: O.pref (y⁻¹ * x) := by rw [reflect O x y]; exact Tile.inv_pre.mpr e
  have i2 : S.winv E <+: O.pref (y⁻¹ * x') := by rw [reflect O x' y]; exact Tile.inv_pre.mpr e'
  obtain ⟨g, g1, g2, g3, g4⟩ := f.flip.carry i1 i2 (by
    show (S.winv f.T).length + f.k * f.L.rev.V.length ≤ _
    rw [S.length_winv, S.length_winv, Line.rev_V, S.length_winv]; omega)
  have h1 : g.flip.L = f.L := by show g.L.rev = _; rw [g1]; exact Line.rev_rev _
  refine ⟨g.flip, h1, ?_, g3, ?_⟩
  · show -(g.q + g.k * g.L.p) = _
    rw [g1, g2, g3]
    show -(-(f.q + f.k * f.L.p) + f.k * f.L.rev.p) = _
    rw [Line.rev_p]; omega
  · show S.winv g.P = _
    rw [g4]; exact S.winv_winv _

/-- A tile without its first `s` laps, and only `l` of the others. -/
theorem Tile.sub {x y : G} (f : Tile O x y) {s l : Nat} (h : s + l ≤ f.k) :
    ∃ f' : Tile O x y, f'.L = f.L ∧ f'.k = l ∧ f'.q = f.q + s * f.L.p ∧ f'.P.length = f.P.length + s * f.L.V.length := by
  have src : f.L.vtx (f.q + s * f.L.p) = x * S.ev (f.P ++ wpow f.L.V s) := by
    have hk : (0 : Int) ≤ (s : Int) * f.L.p := Int.mul_nonneg (by omega) (by omega)
    have h := f.L.vtx_sg (by omega : f.q ≤ f.q + (s : Int) * f.L.p)
    rw [f.L.sg_phase f.phase s rfl, f.src] at h
    rw [h, S.ev_append, mul_assoc]
  refine ⟨⟨f.L, f.q + s * f.L.p, l, f.P ++ wpow f.L.V s, wpow f.L.V (f.k - s - l) ++ f.T, f.phase.add s, ?_, src⟩, rfl, rfl, rfl, by
    show (f.P ++ wpow f.L.V s).length = _; rw [List.length_append, length_wpow]⟩
  rw [f.word]
  conv => lhs; rw [show f.k = s + (l + (f.k - s - l)) by omega]
  rw [wpow_add, wpow_add]; simp only [List.append_assoc]

variable {w : Int → A} {U P D : List A} {a b c : Point C} {f g : Mounted C (C.pt a.1) (C.pt b.1)} {k : Nat}

/-- **(E4e)** -/
theorem toward_b (d : O.d = 6) (fr : Framed O) (loss : Lost3 O) (Pf : Pair k f g) (big : 30 ≤ k) (look : g.B.closes (C.ln f.X.1).back (k - 5))
    (apart : atPoint f.X a ≠ atPoint f.X b) (V r M : C.Dir f.X.1) (hV : V.1 = g.B.L) {n s l : Nat} (n11 : 11 ≤ n)
    (br : Follows f.X b r n) (bM : Follows f.X b M (s + l : Nat)) (start : (tree f.X.2).cut r 9 ≤ (tree f.X.2).cut M s)
    (stop : (tree f.X.2).cut M (s + l : Nat) ≤ (tree f.X.2).cut V 25) :
    ∃ t : Mounted C (C.pt a.1) (C.pt b.1), t.B.k = l ∧ C.Way t.X.1 M.1 ∧ f.B.st ≤ t.B.st ∧ t.B.en ≤ g.B.en := by
  let L := C.ln f.X.1
  have gk := Pf.second
  have fk := Pf.first
  obtain ⟨i₁, tr⟩ := tree_tile f.X.2 r (C.pt b.1) (m := n) br
  obtain ⟨i₂, tM⟩ := tree_tile f.X.2 M (C.pt b.1) (m := s + l) bM
  -- the copy `g` in the tree
  have sh := g.B.through (m := k - 5) look g.B.front_base (Nat.le_refl _) (by omega) (by omega) (by omega)
  have off : g.B.offset (k - 5) = g.B.q + 5 * g.B.L.p := by
    unfold Tile.offset
    rw [gk, show ((k : Int) - (k - 5 : Nat)) = 5 by omega]
  rw [← hV] at sh
  obtain ⟨sq, agV⟩ := (V.run f.X.2).of_shows (s := fun _ => C.pt b.1) (by omega) ⟨0, fun _ _ => sh⟩
  have qle : (V.run f.X.2).q ≤ g.B.q + 5 * g.B.L.p := by rw [← off]; exact V.1.up_le_phase sh.1 sq
  have bV : Follows f.X b V (k - 5 : Nat) := by
    refine agV.mono ?_
    show (V.run f.X.2).at (V.run f.X.2).q + ((k - 5 : Nat) : Int) * V.1.p ≤ _
    rw [off]
    unfold Line.Run.at; omega
  obtain ⟨i₃, tV⟩ := tree_tile f.X.2 V (C.pt b.1) (m := k - 5) bV
  obtain ⟨i₄, seen⟩ := look
  obtain ⟨i₅, back⟩ := no_return f.B
  -- a remote source for which `a` leaves `r` before six laps
  have D0 : ∀ z : Point C, (tree f.X.2).D (address f.X z) = atPoint f.X z := address.dep f.X
  have no : ¬ Line.Agree L (fun _ => C.pt a.1) (fun _ => C.pt b.1) ((tree f.X.2).cut r 6) := by
    intro ag
    have br6 : (tree f.X.2).agree (address f.X b) r.e ((tree f.X.2).cut r 6) := Follows.mono br (by omega)
    have o : (tree f.X.2).D ((tree f.X.2).e r) < (tree f.X.2).cut r 6 := by
      have := (tree f.X.2).off r
      have e6 : (tree f.X.2).d = 6 := by show (O.d : Int) = 6; omega
      rw [e6] at this; exact this
    have e1 := (tree f.X.2).dep _ _ _ ((tree f.X.2).symm _ _ _ br6) o
    have e2 := (tree f.X.2).dep r.e (address f.X a) _ ((tree f.X.2).trans _ _ _ _ ((tree f.X.2).symm _ _ _ br6) ((tree f.X.2).symm _ _ _ ag)) o
    rw [D0] at e1 e2
    exact apart (e2.trans e1.symm)
  have pick : ∃ i, i₁ + i₂ + i₃ + i₄ + i₅ ≤ i ∧ (L.far i (C.pt a.1)).take (L.idx i ((tree f.X.2).cut r 6)) ≠ (L.far i (C.pt b.1)).take (L.idx i ((tree f.X.2).cut r 6)) := by
    apply Classical.byContradiction
    intro none
    exact no ⟨0, fun _ _ => ⟨_, fun i hi => Classical.byContradiction fun ne => none ⟨i, hi, ne⟩⟩⟩
  obtain ⟨i, hi, dif⟩ := pick
  obtain ⟨τ, t1, t2, t3, t4⟩ := tr i (by omega)
  obtain ⟨μ, m1, m2, m3, m4⟩ := tM i (by omega)
  obtain ⟨ν, v1, v2, v3, v4⟩ := tV i (by omega)
  have t4 : (τ.P.length : Int) = L.W.length + ((tree f.X.2).cut r 0 - L.pos i) := t4
  have m4 : (μ.P.length : Int) = L.W.length + ((tree f.X.2).cut M 0 - L.pos i) := m4
  have v4 : (ν.P.length : Int) = L.W.length + ((tree f.X.2).cut V 0 - L.pos i) := v4
  have cutv : ∀ (q : C.Dir f.X.1) (j : Int), (tree f.X.2).cut q j = (tree f.X.2).cut q 0 + j * q.1.p := fun q j => by
    show (q.run f.X.2).at _ + j * (q.1.p : Int) = (q.run f.X.2).at _ + 0 * (q.1.p : Int) + j * q.1.p; omega
  have rV := r.1.length_V
  have MV := M.1.length_V
  have VV := V.1.length_V
  -- so `a → b` keeps all but nine laps of `r`
  have rear : τ.rear (n - 9) (C.pt a.1) := by
    refine (τ.split9 fr loss d (i := 6) (j := n - 9) (by decide) (by omega) (by omega) _).resolve_left fun op => dif ?_
    have len : ((τ.P ++ wpow τ.L.V 6).length : Int) = L.W.length + ((tree f.X.2).cut r 6 - L.pos i) := by
      rw [List.length_append, length_wpow, t1, rV, Int.natCast_add, t4, cutv r 6]; omega
    have ix : L.idx i ((tree f.X.2).cut r 6) = (τ.P ++ wpow τ.L.V 6).length := by unfold Line.idx; omega
    obtain ⟨Ta, ha⟩ := op
    obtain ⟨Tb, hb⟩ := τ.less (show 6 ≤ τ.k by omega) τ.front_base
    have ha : L.far i (C.pt a.1) = _ := ha.symm
    have hb : L.far i (C.pt b.1) = _ := hb.symm
    rw [ix, ha, hb, List.take_left' rfl, List.take_left' rfl]
  obtain ⟨σ, s1, s2, s3, s4⟩ := μ.sub (s := s) (l := l) (by omega)
  have totτ := τ.total
  have totσ := σ.total
  have totν := ν.total
  have sl : ((s * μ.L.V.length : Nat) : Int) = s * M.1.p := by rw [m1, MV, Int.natCast_mul]
  have stσ : (σ.P.length : Int) = L.W.length + ((tree f.X.2).cut M s - L.pos i) := by rw [s4, Int.natCast_add, m4, sl, cutv M s]; omega
  have enσ : (σ.en : Int) = L.W.length + ((tree f.X.2).cut M (s + l : Nat) - L.pos i) := by
    unfold Tile.en
    rw [Int.natCast_add, stσ, s2, s1, m1, MV, Int.natCast_mul, cutv M s, cutv M (s + l : Nat), Int.natCast_add, Int.add_mul]; omega
  have lenE : (wpow τ.L.V (n - 9) ++ τ.T).length = (n - 9) * r.1.p + τ.T.length := by rw [List.length_append, length_wpow, t1, rV]
  have nine : ((n * r.1.p : Nat) : Int) = 9 * r.1.p + (((n - 9) * r.1.p : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, ← Int.add_mul]; congr 1; omega
  have enτ : (τ.en : Int) = τ.P.length + ((n * r.1.p : Nat) : Int) := by unfold Tile.en; rw [t3, t1, rV, Int.natCast_add]
  obtain ⟨t', h1, h2, h3, h4⟩ := σ.carry_rear (τ.lessR (show n - 9 ≤ τ.k by omega) τ.rear_base) rear (by
    rw [lenE]
    have e : (σ.en : Int) = σ.P.length + ((σ.k * σ.L.V.length : Nat) : Int) := by unfold Tile.en; rw [Int.natCast_add]
    have c9 := cutv r 9
    omega)
  obtain ⟨Y, hY, nY, wY⟩ := M.2
  let t : Mounted C (C.pt a.1) (C.pt b.1) := ⟨t', ⟨Y, hY⟩, by show C.Way Y t'.L; rw [h1, s1, m1]; exact wY⟩
  have totT := t'.total
  have totg := g.B.total
  have totf := f.B.total
  refine ⟨t, h3.trans s2, wY, ?_, ?_⟩
  · -- the beginning
    apply Nat.le_of_not_gt
    intro lt
    have o : t'.rear t'.k (L.back i) := by
      refine ⟨σ.P, ?_⟩
      rw [h1, h3, h4]; exact σ.word.symm
    have all : f.B.rear f.B.k (L.back i) := Tile.rear_of (f := t') (g := f.B) (Nat.le_refl _) (Nat.le_refl _) o (by
      have lt : t'.P.length < f.B.P.length := lt
      unfold Tile.en; omega)
    have hL : L.back i = f.B.L.rev.back i := congrFun Pf.faceF.back i
    rw [hL] at all
    exact back i (by omega) (f.B.lessR (by omega) all)
  · -- the end
    have rg : g.B.flip.front (k - 5) (L.back i) := g.B.flip_front.mpr (seen i (by omega))
    obtain ⟨Tg, hg⟩ := rg
    let y' : Tile O (C.pt b.1) (L.back i) := ⟨g.B.flip.L, g.B.flip.q, k - 5, g.B.flip.P, Tg, g.B.flip.phase, by rw [← hg, List.append_assoc], g.B.flip.src⟩
    have yl : y'.flip.L = ν.L := by show g.B.L.rev.rev = _; rw [Line.rev_rev, v1, hV]
    have pl := Tile.place yl (by show O.d ≤ k - 5; omega) (by omega)
    have yt : y'.flip.T.length = g.B.T.length := by show (S.winv (S.winv g.B.T)).length = _; rw [S.winv_winv]
    have yq : y'.flip.q = g.B.q + 5 * g.B.L.p := by
      show -(-(g.B.q + g.B.k * g.B.L.p) + ((k - 5 : Nat) : Int) * g.B.L.rev.p) = _
      rw [Line.rev_p, gk, show ((k - 5 : Nat) : Int) = k - 5 by omega, Int.sub_mul]; omega
    have toty : (O.pref (((C.ln f.X.1).back i)⁻¹ * C.pt b.1)).length = y'.flip.en + y'.flip.T.length := y'.flip.total
    have pV : V.1.p = g.B.L.p := by rw [hV]
    have yen : (y'.flip.en : Int) = y'.flip.P.length + ((k - 5 : Nat) : Int) * V.1.p := by
      unfold Tile.en
      show ((_ + (k - 5) * y'.flip.L.V.length : Nat) : Int) = _
      rw [yl, v1, VV, Int.natCast_add, Int.natCast_mul]
    have most : (25 : Int) * V.1.p ≤ ((k - 5 : Nat) : Int) * V.1.p := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have c25 := cutv V 25
    have tt : t'.T.length = σ.T.length := by rw [h4]
    show t'.en ≤ g.B.en
    omega

variable [Ungapped O] [Narrow O] {six : 6 ≤ O.d} {h : Int}

/-- **E4, step 4.** `b` is read on the line of `f` at its own departure, if eleven laps between the beginning of `f` and the end of `g` always lie on one of the two. -/
theorem raw_b (H : Range97 (Policy.safePolicy C six) h) (Pf : Pair k f g) (big : 30 ≤ k)
    (only : ∀ t : Mounted C (C.pt a.1) (C.pt b.1), t.B.k = 11 → f.B.st ≤ t.B.st → t.B.en ≤ g.B.en → t.X = f.X ∨ t.X = g.X)
    {V : C.Dir f.X.1} (hV : V.1 = g.B.L) (on : Follows f.X c V.rev 11)
    (below : (Policy.safePolicy C six).lap f.X.1 c.1 < (Policy.safePolicy C six).lap f.X.1 b.1) :
    (Policy.safePolicy C six).lap f.X.1 b.1 = raw f.X b := by
  let K := Policy.safePolicy C six
  have below : K.lap f.X.1 c.1 < K.lap f.X.1 b.1 := below
  have d := H.six
  have fr := H.fr
  have loss := H.loss
  have top : K.top = 25 := H.top
  have de : O.d = O.e + 1 := rfl
  have l1 := K.low_ge
  have l2 := K.top_ge
  have low : K.low = 15 := by omega
  have gk := Pf.second
  have fk := Pf.first
  let T := tree f.X.2
  have look := Pf.look H
  have sh := g.B.through (m := k - 5) look g.B.front_base (Nat.le_refl _) (by omega) (by omega) (by omega)
  rw [← hV] at sh
  have bV : Follows f.X b V (k - 5 : Nat) := Policy.shown_cut f.X.2 V (by omega) ⟨0, fun _ _ => sh⟩
  have bV25 : Follows f.X b V 25 := bV.mono (by omega)
  have wV : C.Way g.X.1 V.1 := by rw [hV]; exact g.way
  have pV : (C.ln f.X.1).p = V.1.p := by rw [hV, ← Pf.per, Pf.faceF.p_eq]
  have apart : atPoint f.X a ≠ atPoint f.X b := by
    intro e
    have o := Pf.faceF.order (by omega)
    have : raw f.X a = raw f.X b := congrArg (C.ln f.X.1).up e
    omega
  have eV : raw f.X b = exit f.X V := (bV.mono (show (O.d : Int) ≤ (k - 5 : Nat) by omega)).raw_eq
  have eV' : raw f.X c = exit f.X V.rev := (on.mono (show (O.d : Int) ≤ 11 by omega)).raw_eq
  have cc := point_cost10 K f.X c
  have cb := point_cost10 K f.X b
  rcases Follows.price six (n := V) (by rw [pV]; exact Nat.le_refl _) (bV.mono (show (O.d : Int) + O.e ≤ (k - 5 : Nat) by omega)) with h1 | ⟨_, h1⟩ | ⟨r, h1, F⟩
  · exact h1
  · have h1 : K.lap f.X.1 b.1 = max (exit f.X V) (exit f.X V.rev) := h1
    show K.lap f.X.1 b.1 = _
    omega
  exfalso
  have h1 : K.lap f.X.1 b.1 = max (exit f.X r) (exit f.X r.rev) := h1
  have d6 : T.d = 6 := by show (O.d : Int) = 6; omega
  haveI good : Gates.Seen.Good4 T (gatesOf O.d K.low K.top) := good_of six (by omega) K.top_ge f.X.2
  have ge5 : (gatesOf O.d K.low K.top).e = 5 := by show ((O.d - 1 : Nat) : Int) = 5; omega
  have glo : (gatesOf O.d K.low K.top).lo = 15 := by show (K.low : Int) = 15; omega
  have ghi : (gatesOf O.d K.low K.top).hi = 25 := by show (K.top : Int) = 25; omega
  have sharp : Gates.Sharp T 5 := by
    have q := sharp_at K.low f.X.2
    have e : (gatesAt O.e K.low).e = 5 := by show (O.e : Int) = 5; omega
    rw [e] at q; exact q
  have part : ∀ {x y : C.Dir f.X.1}, x ≠ y → ∀ {u : Int}, T.agree (T.e x) (T.e y) u → ∀ i : Int, 0 ≤ i → T.cut x (i + 6) ≤ u → T.cut x i < T.σ y := by
    intro x y ne u ag i i0 le
    exact Gates.Seen.part ne ag i i0 (by rw [d6]; exact le)
  have leaves : ∀ u, T.agree (address f.X b) (T.e r) u → T.agree (address f.X b) (T.e V) u → u < T.cut V 6 := by
    have q := F.leaves
    rw [d6] at q; exact q
  have gates := F.gates
  have kept : T.d + 2 * (gatesOf O.d K.low K.top).e = 16 := by omega
  have br : T.agree (address f.X b) (T.e r) (T.cut r 16) := by rw [← kept]; exact F.on
  have bv : T.agree (address f.X b) (T.e V) (T.cut V 25) := bV25
  have v6 := T.cut_mono V (show (6 : Int) ≤ 25 by decide)
  have v16 := T.cut_mono V (show (16 : Int) ≤ 25 by decide)
  have v616 := T.cut_mono V (show (6 : Int) ≤ 16 by decide)
  -- a run found between `f` and `g` is on no other line
  have shut : ∀ M : C.Dir f.X.1, M ≠ V → M ≠ V.rev →
      (∃ t : Mounted C (C.pt a.1) (C.pt b.1), t.B.k = 11 ∧ C.Way t.X.1 M.1 ∧ f.B.st ≤ t.B.st ∧ t.B.en ≤ g.B.en) → False := by
    rintro M n1 n2 ⟨t, t1, t2, t3, t4⟩
    rcases only t t1 t3 t4 with e | e
    · obtain ⟨Y, hY, nY, wY⟩ := M.2
      have q : t.X = ⟨Y, hY⟩ := by
        apply Classical.byContradiction
        intro ne
        exact (ways_diff t2 wY t.X.2 hY (fun x => ne (Subtype.ext x))).1 0 ⟨fun x => by rw [Int.add_zero], fun x => by rw [Int.add_zero]⟩
      exact nY (congrArg Subtype.val (q.symm.trans e))
    · rw [e] at t2
      rcases way_dir Pf.apart.symm t2 with x | x <;> rcases way_dir Pf.apart.symm wV with y | y
      · exact n1 (x.trans y.symm)
      · exact n2 (x.trans (by rw [y]; exact (Dir.rev_rev _).symm))
      · exact n2 (x.trans (by rw [y]; rfl))
      · exact n1 (x.trans y.symm)
  rcases gates with high | ⟨m, mR, lo1, hi1, back, sees⟩
  · -- direct
    have high : T.agree (address f.X b) (T.e r) (T.cut r 25) := by
      have q : T.agree (address f.X b) (T.e r) (T.cut r (gatesOf O.d K.low K.top).hi) := high
      rw [ghi] at q; exact q
    have before : T.cut r 25 ≤ T.cut V 25 := by
      apply Int.le_of_not_gt
      intro lt
      have := leaves _ (T.mono _ _ _ _ high (Int.le_of_lt lt)) bv
      omega
    exact shut r F.ne F.ne_rev (toward_b d fr loss Pf big look apart V r r hV (n := 25) (s := 9) (l := 11) (by decide) high
      (T.mono _ _ _ _ high (T.cut_mono r (by decide))) (Int.le_refl _) (Int.le_trans (T.cut_mono r (by decide)) before))
  · -- with a successor
    -- (0.5) The back end of the successor reaches cut 25 of the root.
    -- Waiting nine laps puts the split at or beyond cut 16.
    have wait : Gates.Lag T (gatesOf O.d K.low K.top).law :=
      ⟨fun x y i ne hi ag => synchronized9 C f.X.1 f.X.2 x y i ne hi ag⟩
    have lo1 : T.cut r 16 ≤ T.b m := by
      rw [← kept]
      exact Gates.Seen.behind_kept wait lo1 back
    have back : T.agree (T.e (T.rev m)) (T.e r) (T.cut r 25) := by
      have q : T.agree (T.e (T.rev m)) (T.e r) (T.cut r (gatesOf O.d K.low K.top).hi) := back
      rw [ghi] at q; exact q
    have hi1 : T.b m < T.cut r 25 := by
      have q : T.b m < T.cut r (gatesOf O.d K.low K.top).hi := hi1
      rw [ghi] at q; exact q
    have sees : T.agree (address f.X b) (T.e m) (T.cut m 15) := by
      have q : T.agree (address f.X b) (T.e m) (T.cut m (gatesOf O.d K.low K.top).lo) := sees
      rw [glo] at q; exact q
    have em : T.b m < T.cut m 6 := by have q := T.early m; unfold Tree.cut; rw [d6] at q; exact q
    have m615 := T.cut_mono m (show (6 : Int) ≤ 15 by decide)
    have mb : T.agree (T.e m) (T.e r) (T.b m) :=
      T.trans _ _ _ _ ((T.birth m _).mpr (Int.le_refl _)) (T.mono _ _ _ _ back (Int.le_of_lt hi1))
    have zb : T.agree (address f.X b) (T.e r) (T.b m) := T.trans _ _ _ _ (T.mono _ _ _ _ sees (by omega)) mb
    have born : T.b m < T.cut V 6 := by
      rcases Int.le_total (T.b m) (T.cut V 25) with h | h
      · exact leaves _ zb (T.mono _ _ _ _ bv h)
      · have := leaves _ (T.mono _ _ _ _ zb h) bv; omega
    by_cases e1 : m = V
    · -- the back end of `V` follows `r` to the highest gate, and `c` follows this end
      subst e1
      have root := F.root
      have short : T.D (T.e (T.rev m)) < T.cut (T.rev m) 1 := less_than_lap f.X.2 m.rev (by show _ ≤ m.1.rev.p; rw [Line.rev_p, pV]; exact Nat.le_refl _)
      have c1 : T.cut (T.rev m) 1 ≤ T.cut (T.rev m) 11 := T.cut_mono _ (by decide)
      have before : T.cut r 25 < T.cut (T.rev m) 11 := by
        apply Int.lt_of_not_ge
        intro le
        have ag := T.symm _ _ _ (T.mono _ _ _ _ back le)
        have o := T.off r
        rw [d6] at o
        have r6 := T.cut_mono r (show (6 : Int) ≤ 25 by decide)
        have eD := T.dep _ _ _ (T.symm _ _ _ back) (Int.lt_of_lt_of_le o r6)
        have bR : T.b r ≤ T.D (T.e r) := root
        have s1 := sharp (T.rev m) r _ 1 (T.symm _ _ _ ag) (by decide) (by omega) (T.cut_mono _ (by decide))
        have s2 : T.cut (T.rev m) 5 < T.σ r := part (fun e => F.ne_rev e.symm) (T.symm _ _ _ ag) 5 (by decide) (Int.le_refl _)
        rw [show (1 : Int) + 5 - 1 = 5 by decide] at s1
        omega
      have cr : T.agree (address f.X c) (T.e r) (T.cut r 25) := T.trans _ _ _ _ (T.mono _ _ _ _ on (Int.le_of_lt before)) back
      have val := (K.good f.X.2).freeze (address f.X c) r (by rw [top]; exact cr)
      have vr := (K.good f.X.2).root r root
      have lc : K.lap f.X.1 c.1 = max (exit f.X r) (exit f.X r.rev) := by
        rw [address.cost, val, vr]; exact lap_max _ _ _
      omega
    by_cases e2 : m = T.rev V
    · -- `b` would follow both ends of `V` behind their split
      have bb : T.b m = T.b V := by rw [e2, T.b_rev]
      have all : T.agree (T.e V) (T.e (T.rev V)) (min (T.cut V 25) (T.cut m 15)) := by
        rw [← e2]
        exact T.trans _ _ _ _ (T.symm _ _ _ (T.mono _ _ _ _ bv (Int.min_le_left _ _))) (T.mono _ _ _ _ sees (Int.min_le_right _ _))
      have := (T.birth V _).mp all
      omega
    · -- all laps of `m` lie between `f` and `g`
      have before : T.cut m 15 ≤ T.cut V 16 := by
        apply Int.le_of_not_gt
        intro lt
        have ag := T.trans _ _ _ _ (T.symm _ _ _ (T.mono _ _ _ _ bv v16)) (T.mono _ _ _ _ sees (Int.le_of_lt lt))
        have s1 := sharp V m _ 6 ag (by decide) (Int.le_of_lt born) (T.cut_mono _ (by decide))
        have s2 := part (fun e => e1 e.symm) ag 10 (by decide) (Int.le_refl _)
        rw [show (6 : Int) + 5 - 1 = 10 by decide] at s1
        omega
      have late := part (fun e => mR e.symm) (T.symm _ _ _ (T.mono _ _ _ _ mb lo1)) 10 (by decide) (Int.le_refl _)
      have st := T.start m
      have r9 := T.cut_mono r (show (9 : Int) ≤ 10 by decide)
      have m0 : T.cut m ((0 : Nat) : Int) = T.a m := by unfold Tree.cut; omega
      have m11 := T.cut_mono m (show (11 : Int) ≤ 15 by decide)
      exact shut m e1 e2 (toward_b d fr loss Pf big look apart V r m hV (n := 16) (s := 0) (l := 11) (by decide) br
        (T.mono _ _ _ _ sees m11) (by rw [m0]; show T.cut r 9 ≤ _; omega) (by show T.cut m 11 ≤ T.cut V 25; omega))

end Paths.Scene.Measure
