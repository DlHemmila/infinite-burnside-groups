import InfiniteBurnside.Odd.Frame.TranslateLap
import InfiniteBurnside.Odd.Frame.Error10
import InfiniteBurnside.Odd.Frame.Grid111

/-!
# Two marks, one behind the other

Two lines `F` and `G` see the points `a` and `b` far apart, and seen from `F` the line `G` lies where `b` does. Then the preferred word of `a → b` contains a mark
of `F`, and a mark of `G` behind it (`two_marks`). So for each cut of this word one of the two marks lies on one side of the cut.

The order is found as follows. The path from `a` to the back end of `G` contains the same mark of `F`. If a mark of `G` ended before this mark of `F` does, the path
to the back end of `G` would run forward on `G`, which is impossible (`no_back`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G₀ : Type} [Grp G₀] {A : Type} {S : Gens G₀ A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}

/-- The preferred word of `a → c` is `P`, then `k` laps of `n` from the place `q` on, then `T`. -/
structure Hit (n : Line O) (q : Int) (k : Nat) (a c : G₀) (P T : List A) : Prop where
  phase : n.Phase q
  word : O.pref (a⁻¹ * c) = P ++ (wpow n.V k ++ T)
  src : n.vtx q = a * S.ev P

variable {n m : Line O} {q p : Int} {k : Nat} {a b c z : G₀} {P T P' T' L M Y Z : List A}

theorem Hit.of_block (ph : n.Phase q) (h : n.Block a c q k) : ∃ P T, Hit n q k a c P T := by
  obtain ⟨_, _, J, T, _, _, ph, e, r⟩ := tracked ph h
  exact ⟨J, T, ph, e, r⟩

theorem Hit.track (h : Hit n q k a c P T) : Track n q k a c P.length T.length := ⟨P, T, rfl, rfl, h.phase, h.word, h.src⟩

theorem Hit.pref (h : Hit n q k a c P T) : O.Pref (P ++ wpow n.V k ++ T) := by
  have := O.pref_pref (a⁻¹ * c)
  rwa [h.word, ← List.append_assoc] at this

/-- The same mark has the same words in front. -/
theorem Hit.same (h : Hit n q O.d a b P T) (h' : Hit n q O.d a c P' T') : P = P' :=
  Old.Pref.eq_before n.lapV h.pref h'.pref (mul_left_cancel (h.src.symm.trans h'.src))

/-- A mark in the part before a cut. -/
theorem Hit.before (h : Hit n q k a b P T) (e : O.pref (a⁻¹ * b) = L ++ M) (le : P.length + k * n.p ≤ L.length)
    (e' : O.pref (a⁻¹ * z) = L ++ Y) : ∃ T', Hit n q k a z P T' := by
  have w := h.word
  rw [e, ← List.append_assoc] at w
  obtain ⟨N, hN, _⟩ := prefix_cut w.symm (by rw [List.length_append, length_wpow, n.length_V]; exact le)
  exact ⟨N ++ Y, h.phase, by rw [e', hN]; simp only [List.append_assoc], h.src⟩

/-- A mark in the part behind a cut. -/
theorem Hit.behind (h : Hit n q k a b P T) (e : O.pref (a⁻¹ * b) = L ++ M) (le : L.length ≤ P.length)
    (e' : O.pref (c⁻¹ * b) = Z ++ M) : ∃ P', Hit n q k c b P' T := by
  have w := h.word
  rw [e] at w
  obtain ⟨N, hN, hM⟩ := prefix_cut w le
  refine ⟨Z ++ N, h.phase, by rw [e', hM]; simp only [List.append_assoc], ?_⟩
  have h1 := O.ev_pref (a⁻¹ * b)
  have h2 := O.ev_pref (c⁻¹ * b)
  rw [h.word, S.ev_append] at h1
  rw [e', hM, ← List.append_assoc, S.ev_append] at h2
  rw [h.src]
  apply mul_right_cancel (b := S.ev (wpow n.V k ++ T))
  rw [mul_assoc, mul_assoc, h1, h2]; group

/-- The second half of a doubled run. -/
theorem Hit.second {i : Nat} (h : Hit n q (i + k) a b P T) : Hit n (q + i * n.p) k a b (P ++ wpow n.V i) T := by
  refine ⟨h.phase.add i, by rw [h.word, wpow_add]; simp only [List.append_assoc], ?_⟩
  have nn : (0 : Int) ≤ (i : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have v := n.vtx_sg (by omega : q ≤ q + (i : Int) * n.p)
  rw [n.sg_phase h.phase i rfl] at v
  rw [v, h.src, S.ev_append, mul_assoc]

theorem Hit.first {i : Nat} (h : Hit n q (k + i) a b P T) : Hit n q k a b P (wpow n.V i ++ T) :=
  ⟨h.phase, by rw [h.word, wpow_add]; simp only [List.append_assoc], h.src⟩

/-- **A path to a far point at the back end of a line does not run forward on this line.** -/
theorem no_back {j : Nat} (h : Hit m q O.d a (m.back j) P T) (le : m.pos j ≤ q) : False := by
  have pp : (0 : Int) < m.p := by have := m.p_pos; omega
  obtain ⟨s, hs⟩ : ∃ s : Nat, q = m.pos j + (s : Int) * m.p := by
    obtain ⟨x, hx⟩ := h.phase
    have ex : m.pos j = (-(j : Int)) * m.p := by unfold Line.pos; rw [Int.neg_mul]
    have nn : 0 ≤ x + j := by
      apply Int.le_of_not_gt
      intro lt
      have := Int.mul_le_mul_of_nonneg_right (show x + 1 ≤ -(j : Int) by omega) (Int.le_of_lt pp)
      rw [Int.add_mul] at this
      omega
    refine ⟨(x + j).toNat, ?_⟩
    rw [hx, ex, ← Int.add_mul]
    congr 1; omega
  have h1 := m.cross_pow (k := s + O.d) (by omega)
  rw [wpow_add] at h1
  have h1 : O.Pref ((m.W ++ wpow m.V s) ++ wpow m.V O.d ++ m.Z) := by simpa only [List.append_assoc] using h1
  have sp := Old.Pref.splice m.lapV h1 h.pref (Nat.le_refl _)
  have nn : (0 : Int) ≤ (s : Int) * m.p := Int.mul_nonneg (by omega) (by omega)
  have v := m.vtx_sg (by omega : m.pos j ≤ m.pos j + (s : Int) * m.p)
  rw [m.sg_phase (m.phase_pos j) s rfl, ← hs] at v
  have e1 : m.back j * S.ev (m.W ++ wpow m.V s) = m.vtx q := by
    rw [v, S.ev_append]; unfold Line.back; group
  have e2 := O.ev_pref (a⁻¹ * m.back j)
  rw [h.word, S.ev_append] at e2
  have one : S.ev ((m.W ++ wpow m.V s) ++ wpow m.V O.d ++ T) = 1 := by
    apply mul_left_cancel (a := m.back j)
    rw [List.append_assoc, S.ev_append, ← mul_assoc, e1, h.src, mul_assoc, e2]; group
  have nil := sp.eq_nil one
  simp only [List.append_eq_nil_iff] at nil
  exact wpow_ne_nil m.V_ne O.d_pos nil.1.2

variable [Ungapped O] [W₃ : Narrow O] (K : Policy C)

/-- The direction in which a line is run through from `a` to `b`, by the prices. -/
def Toward (K : Policy C) (X : Observer C) (n : Line O) (a b : Point C) : Prop :=
  (n = C.ln X.1 ∧ K.lap X.1 a.1 < K.lap X.1 b.1) ∨ (n = (C.ln X.1).rev ∧ K.lap X.1 b.1 < K.lap X.1 a.1)

/-- A mark runs in the direction of the prices. -/
theorem forward_price {X : Observer C} {a b : Point C} {i j : Nat} (x : Track (C.ln X.1) q O.d (C.pt a.1) (C.pt b.1) i j) :
    K.lap X.1 a.1 ≤ K.lap X.1 b.1 := by
  obtain ⟨_, _, ph, ⟨T, w⟩, src⟩ := x.str
  obtain ⟨r, U, ha⟩ := (C.ln X.1).rev.exists_ray (C.pt a.1)
  obtain ⟨j₁, hb⟩ := point_dep X b
  obtain ⟨V, hb⟩ := hb j₁ (Nat.le_refl _)
  have bl : (C.ln X.1).Block (C.pt a.1) (C.pt b.1) q O.d := x.block
  obtain ⟨lo, hi⟩ := (Line.block_iff ha hb ph).mp bl
  have f := (K.fullRange X.2 (point_ne a X) (.inl ⟨a.2, rfl⟩) (point_dep X a) ⟨0, fun _ _ => ⟨_, ha⟩⟩).2.1
  have g := (K.fullRange X.2 (point_ne b X) (.inl ⟨b.2, rfl⟩) (point_dep X b) (Policy.opposite_dep X.2 (point_ne b X) (.inl ⟨b.2, rfl⟩)).choose_spec).1
  have up1 := (C.ln X.1).up_spec (-r)
  have up2 := (C.ln X.1).up_spec (atPoint X b)
  have pos := (C.ln X.1).p_pos
  have : (C.ln X.1).up (-r) + O.d ≤ (C.ln X.1).up (atPoint X b) := by
    obtain ⟨x, hx⟩ := ph
    have h1 := (C.ln X.1).up_le_phase ⟨x, rfl⟩ (show -r ≤ x * (C.ln X.1).p by omega)
    have h2 : (C.ln X.1).up (-r) ≤ x := by
      apply Int.le_of_not_gt
      intro lt
      have := Int.mul_le_mul_of_nonneg_right (show x + 1 ≤ (C.ln X.1).up (-r) by omega) (show (0 : Int) ≤ (C.ln X.1).p by omega)
      rw [Int.add_mul] at this; omega
    have h3 : x + O.d ≤ (C.ln X.1).up (atPoint X b) := by
      apply Int.le_of_not_gt
      intro lt
      have := Int.mul_le_mul_of_nonneg_right (show (C.ln X.1).up (atPoint X b) + 1 ≤ x + O.d by omega) (show (0 : Int) ≤ (C.ln X.1).p by omega)
      rw [Int.add_mul, Int.add_mul] at this; omega
    omega
  omega

/-- A mark in the wrong direction is impossible. -/
theorem wrong_way {X : Observer C} {a b : Point C} (t : Toward K X n a b) (h : Hit n q O.d (C.pt b.1) (C.pt a.1) P T) : False := by
  rcases t with ⟨rfl, lt⟩ | ⟨rfl, lt⟩
  · have := forward_price K h.track; omega
  · have x := h.track.rev
    rw [Line.rev_rev] at x
    have := forward_price K x; omega

/-- **The first laps on the way to everything that a line sees in the direction of `b`.** -/
theorem lead_mark {X : Observer C} {a b : Point C} (dk : O.d ≤ k)
    (far : (k : Int) + O.d + 7 ≤ dst (K.lap X.1 a.1) (K.lap X.1 b.1)) :
    ∃ n q, C.Way X.1 n ∧ n.Phase q ∧ Toward K X n a b ∧ ∀ {W : α} {s : Nat → G₀}, W ≠ X.1 → C.At W s → K.lap X.1 W = K.lap X.1 b.1 →
      ∃ j₀ : Nat, ∀ j, j₀ ≤ j → n.Block (C.pt a.1) (s j) q k := by
  have ca : raw X a ≤ K.lap X.1 a.1 ∧ K.lap X.1 a.1 ≤ raw X a + (O.d + 3) := (views111 K).cost X a
  let L := C.ln X.1
  by_cases lt : K.lap X.1 a.1 < K.lap X.1 b.1
  · refine ⟨L, (raw X a + 3) * L.p, .inl rfl, ⟨_, rfl⟩, .inl ⟨rfl, lt⟩, fun {W s} ne at' eq => ?_⟩
    obtain ⟨e, he⟩ := C.dep_exists X.2 ne at'
    have ce := K.cost_any X.2 ne at' he
    obtain ⟨v, hv⟩ := Policy.opposite_dep X.2 (point_ne a X) (.inl ⟨a.2, rfl⟩)
    have w := W₃.three _ _ _ _ (point_dep X a) hv
    obtain ⟨s₁, hs⟩ := hv
    obtain ⟨_, t⟩ := hs s₁ (Nat.le_refl _)
    obtain ⟨j₀, he⟩ := he
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨_, f⟩ := he j hj
    have a1 := L.up_iff (i := -v) (y := raw X a + 3)
    have a2 := L.up_iff (i := e) (y := raw X a + 3 + k)
    rw [Int.add_mul (raw X a + 3)] at a2
    unfold Line.width at w
    unfold dst at far
    have w : L.up (-v) - raw X a ≤ 3 := w
    have ce : L.up e ≤ _ ∧ _ ≤ L.up e + _ := ce
    exact Line.bridge t f ⟨_, rfl⟩ (by omega) (by omega) dk
  · have lt' : K.lap X.1 b.1 < K.lap X.1 a.1 := by unfold dst at far; omega
    have ph : L.Phase ((raw X a - 1 - k) * L.p) := ⟨_, rfl⟩
    refine ⟨L.rev, -((raw X a - 1 - k) * L.p + (k : Int) * L.p), .inr rfl, L.rev_phase (ph.add k), .inr ⟨rfl, lt'⟩, fun {W s} ne at' eq => ?_⟩
    obtain ⟨e, he⟩ := C.dep_exists X.2 ne at'
    have ce := K.cost_any X.2 ne at' he
    obtain ⟨v, hv⟩ := Policy.opposite_dep X.2 ne at'
    have w := W₃.three _ _ _ _ he hv
    obtain ⟨s₁, hs⟩ := point_dep X a
    obtain ⟨_, t⟩ := hs s₁ (Nat.le_refl _)
    obtain ⟨j₀, hv⟩ := hv
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨_, f⟩ := hv j hj
    have a1 := L.up_iff (i := -v) (y := raw X a - 1 - k)
    have a2 := L.up_iff (i := atPoint X a) (y := raw X a - 1)
    have sum : (raw X a - 1 - k) * L.p + (k : Int) * L.p = (raw X a - 1) * L.p := by rw [← Int.add_mul]; congr 1; omega
    unfold Line.width at w
    unfold dst at far
    have w : L.up (-v) - L.up e ≤ 3 := w
    have ce : L.up e ≤ _ ∧ _ ≤ L.up e + _ := ce
    have r : L.up (atPoint X a) = raw X a := rfl
    have lo : -v ≤ (raw X a - 1 - k) * L.p := a1.mp (by omega)
    have hi : (raw X a - 1 - k) * L.p + (k : Int) * L.p ≤ atPoint X a := by omega
    exact (Line.bridge f t ph lo hi dk).flip ph

/-- **Two marks, one behind the other.** -/
theorem two_marks {F E : Observer C} {a b : Point C} (few : O.d + O.d ≤ K.top)
    (hF : K.top + O.d + 7 ≤ dst (K.lap F.1 a.1) (K.lap F.1 b.1)) (hE : K.top + O.d + 7 ≤ dst (K.lap E.1 a.1) (K.lap E.1 b.1))
    (ord : F = E ∨ (F ≠ E ∧ K.lap F.1 E.1 = K.lap F.1 b.1)) :
    ∃ n q P T m q' P' T', Toward K F n a b ∧ Hit n q O.d (C.pt a.1) (C.pt b.1) P T ∧ Toward K E m a b ∧ Hit m q' O.d (C.pt a.1) (C.pt b.1) P' T' ∧
      P.length + O.d * n.p ≤ P'.length := by
  have atb : C.At b.1 (fun _ => C.pt b.1) := .inl ⟨b.2, rfl⟩
  obtain ⟨m, q', wm, ph', tm, all'⟩ := lead_mark K (X := E) (a := a) (b := b) (k := O.d + O.d) (by omega) (by rw [Int.natCast_add]; omega)
  obtain ⟨j', h'⟩ := all' (point_ne b E) atb rfl
  obtain ⟨P', T', hit'⟩ := Hit.of_block ph' (h' j' (Nat.le_refl _))
  rcases ord with rfl | ⟨ne, eq⟩
  · refine ⟨m, q', _, _, m, _, _, _, tm, hit'.first, tm, hit'.second, ?_⟩
    rw [List.length_append, length_wpow, m.length_V]; exact Nat.le_refl _
  obtain ⟨n, q, wn, ph, tn, all⟩ := lead_mark K (X := F) (a := a) (b := b) (k := O.d) (Nat.le_refl _) (by omega)
  obtain ⟨j₁, h₁⟩ := all (point_ne b F) atb rfl
  obtain ⟨P, T, hit⟩ := Hit.of_block ph (h₁ j₁ (Nat.le_refl _))
  refine ⟨n, q, P, T, m, _, _, _, tn, hit, tm, hit'.second, ?_⟩
  apply Nat.le_of_not_lt
  intro lt
  rw [List.length_append, length_wpow, m.length_V] at lt
  -- the back end of `E`
  have back : C.At E.1 m.back := by
    rcases wm with rfl | rfl
    · exact .inr ⟨E.2, .inl rfl⟩
    · exact .inr ⟨E.2, .inr rfl⟩
  obtain ⟨j₂, h₂⟩ := all (distinct ne).symm back eq
  let j := j₂ + (-q').toNat
  obtain ⟨P₁, T₁, hit₁⟩ := Hit.of_block ph (h₂ j (by omega))
  have same := hit.same hit₁
  subst same
  have w := hit.word.symm.trans hit'.first.word
  rw [← List.append_assoc, ← List.append_assoc] at w
  obtain ⟨N, hN, _⟩ := prefix_cut w.symm (by
    rw [List.length_append, List.length_append, length_wpow, length_wpow, m.length_V, n.length_V]; omega)
  refine no_back (m := m) (j := j) (q := q') (a := C.pt a.1) (P := P') (T := N ++ T₁) ⟨ph', ?_, hit'.src⟩ (by have := m.pos_le j; omega)
  rw [hit₁.word, ← List.append_assoc, hN]; simp only [List.append_assoc]

end Paths.Scene.Measure
