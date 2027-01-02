import InfiniteBurnside.Odd.Frame.TranslateLap

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Close ordinary representatives for a forward end

With the two projection laws the predecessor argument needs **four** steps.
A visible turn starts with a cost of a, then 2λ, then λ, then zero.
In exchange only one of the two viewing angles in the comparison needs
a margin λ. A slide by an integer mesh only has to start at a.
-/

namespace Sharp.Ideal
open Tight (dst)
variable {α : Type} (P : Proj α) (p : α → Int)

def bad (x X : α) := P.line X ∧ P.H ≤ dst (P.p X x) (p X)
def close (x : α) := ∀ X, P.line X → X ≠ x → dst (P.p X x) (p X) < P.H

/-- b is an ordinary point and c its successor. At a bad X we use
    Y = g⁻¹X and Z = gX. The last four equalities are equivariance.
    An X fixed by g cannot be bad by forward stabilization. -/
structure Samples (b c : α) : Prop where
  point : ¬ P.line b
  next : ¬ P.line c
  approx : ∀ X Y, P.line X → P.line Y →
    ∃ i, ¬ P.line i ∧ P.p X i = p X ∧ P.p Y i = p Y
  shift : ∀ X, bad P p b X → ∃ Y Z, P.line Y ∧ X ≠ Y ∧ P.d X Y Z < P.H ∧
    dst (P.p Y b) (p Y) = dst (P.p X c) (p X) ∧
    P.d Y X b = P.d X Z c ∧ dst (P.p Y X) (p Y) = dst (P.p X Z) (p X)

variable {P p} {b c X Y Z U : α}
variable (V : Samples P p b c)
namespace Samples
include V

/-- The ordinary active order extends to a sampled end. We only need
one ordinary point realizing the readings on this particular pair. -/
theorem compare {z : α} (pt : ¬ P.line z) (x : P.line X) (y : P.line Y) (ne : X ≠ Y)
    (dx : P.a + P.lam < dst (P.p X z) (p X)) (dy : P.a < dst (P.p Y z) (p Y)) :
    (P.p X Y = p X ∧ P.p Y X = P.p Y z) ∨ (P.p Y X = p Y ∧ P.p X Y = P.p X z) := by
  obtain ⟨i, hi, ex, ey⟩ := V.approx X Y x y
  have size := P.sizes
  have zx := Proj.line_ne pt x
  have zy := Proj.line_ne pt y
  have ix := Proj.line_ne hi x
  have iy := Proj.line_ne hi y
  rw [← ex] at dx
  rw [← ey] at dy
  rw [← ex, ← ey]
  by_cases t : 2 * P.lam < P.d Y X z
  · right
    have w := P.W X Y z x y ne zx zy t
    have u := P.S Y X i y x ne.symm iy ix (by arith)
    have v := P.S X Y z x y ne zx zy (by rw [u]; arith)
    exact ⟨u, v⟩
  · left
    have w := P.W X Y i x y ne ix iy (by arith)
    have u := P.S Y X z y x ne.symm zy zx (by arith)
    have v := P.S X Y i x y ne ix iy (by rw [u]; arith)
    exact ⟨v, u⟩

theorem pin (lX : P.line X) (lY : P.line Y) (ne : X ≠ Y)
    (big : P.a < dst (P.p Y X) (p Y)) : P.p X Y = p X := by
  obtain ⟨i, hi, e, f⟩ := V.approx _ _ lX lY
  rw [← e]
  apply P.S X Y i lX lY ne (fun h => hi (h.symm ▸ lX)) (fun h => hi (h.symm ▸ lY))
  rwa [f]

theorem pushes (lY : P.line Y) (ne : X ≠ Y) (eq : P.p X Y = p X)
    (hx : bad P p b X) : P.p Y X = P.p Y b := by
  obtain ⟨lX, d⟩ := hx
  have hi := V.point
  apply P.S Y X b lY lX ne.symm (fun h => hi (h.symm ▸ lY)) (fun h => hi (h.symm ▸ lX))
  have := P.half
  have := P.lam_pos
  rw [eq]
  unfold dst at *
  omega

/-- Consecutive violations on X force a large *local* turn at X.
    No opposite end and no iteration of the shift are needed. -/
theorem disjoint (hx : bad P p b X) (next : bad P p c X) : False := by
  have lx := hx.1
  obtain ⟨Y, Z, ly, ne, small, sh, eqb, eqp⟩ := V.shift _ hx
  have x := Int.lt_of_lt_of_le P.half hx.2
  have y := show P.a < dst (P.p X c) (p X) from by have := next.2; have := P.sizes; omega
  unfold Proj.d at small eqb
  rw [← sh] at y
  rcases V.compare V.point lx ly ne x y with ⟨a, d⟩ | ⟨a, d⟩
  · rw [d] at eqb
    rw [a] at small
    have := next.2
    unfold dst at *
    omega
  · rw [a] at eqp
    rw [d] at small
    have := hx.2
    unfold dst at *
    omega

/-- A bad line Y from X is closer to the end in the active order.
    Each further such line belongs to the finite support of (b₀, b₁),
    except possibly the last three. -/
theorem earlier (x : bad P p b X) (y : bad P p X Y) (ne : X ≠ Y) :
    bad P p b Y ∧ P.p X Y = p X ∧ P.p Y X = P.p Y b := by
  have := P.half
  have := P.lam_pos
  have := y.2
  have ex := V.pin x.1 y.1 ne (by omega)
  have ey := V.pushes y.1 ne ex x
  exact ⟨⟨y.1, by rw [← ey]; exact y.2⟩, ex, ey⟩

/-- Four successive predecessors put X in the finite support of b and c. -/
theorem visible (R : Rot P) {T : α} (x : bad P p b X) (y : bad P p X Y) (ne : X ≠ Y)
    (z : bad P p Y Z) (ny : Y ≠ Z) (u : bad P p Z U) (nz : Z ≠ U)
    (t : bad P p U T) (nu : U ≠ T) : P.H < P.d X b c := by
  obtain ⟨hy, e, _⟩ := V.earlier x y ne
  obtain ⟨hz, f, _⟩ := V.earlier hy z ny
  obtain ⟨hu, g, _⟩ := V.earlier hz u nz
  obtain ⟨ht, j, r⟩ := V.earlier hu t nu
  have sz := P.sizes
  have hc : ∀ {W : α}, P.line W → c ≠ W := Proj.line_ne V.next
  apply Int.lt_of_not_ge
  intro small
  have near : P.d Y X c ≤ P.a := by
    apply Int.le_of_not_gt
    intro q
    have eq := P.S X Y c x.1 y.1 ne (hc x.1) (hc y.1) q
    have h := x.2
    have nt := R.odd X b c 0 x.1 (Proj.line_ne V.point x.1) (hc x.1)
    have nt' := R.odd X c b 0 x.1 (hc x.1) (Proj.line_ne V.point x.1)
    rw [← e, eq] at h
    arith
  have low : P.d Z Y c ≤ 2 * P.lam := by
    apply Int.le_of_not_gt
    intro big
    have w := P.W Y Z c y.1 z.1 ny (hc y.1) (hc z.1) big
    have h := y.2
    rw [← f] at h
    arith
  have low' : P.d U Z c < P.lam := by
    apply P.W U Z c u.1 z.1 nz.symm (hc u.1) (hc z.1)
    have h := z.2
    rw [← g] at h
    arith
  have same := P.S T U c t.1 u.1 nu.symm (hc t.1) (hc u.1) (by
    have h := u.2
    rw [← j] at h
    arith)
  exact V.disjoint ht ⟨t.1, by rw [← same, r]; exact ht.2⟩

theorem anchor (R : Rot P) : close P p b ∨ ∃ X, P.line X ∧ close P p X := by
  by_cases done : close P p b
  · exact Or.inl done
  right
  obtain ⟨X, x⟩ : ∃ X, bad P p b X := by
    apply Classical.byContradiction
    intro n
    apply done
    intro U u _
    exact Int.lt_of_not_ge (fun h => n ⟨U, u, h⟩)
  apply Classical.byContradiction
  intro fail
  have prev (Y : α) (y : bad P p b Y) : ∃ Z, bad P p Y Z ∧ Y ≠ Z := by
    have no : ¬ close P p Y := fun ok => fail ⟨Y, y.1, ok⟩
    apply Classical.byContradiction
    intro n
    apply no
    intro U u ne
    exact Int.lt_of_not_ge (fun h => n ⟨U, ⟨u, h⟩, ne.symm⟩)
  have vis (Y : α) (y : bad P p b Y) : P.H < P.d Y b c := by
    obtain ⟨U, u, nu⟩ := prev Y y
    obtain ⟨W, w, nw⟩ := prev U (V.earlier y u nu).1
    obtain ⟨D, d, nd⟩ := prev W (V.earlier (V.earlier y u nu).1 w nw).1
    obtain ⟨L, l, nl⟩ := prev D (V.earlier (V.earlier (V.earlier y u nu).1 w nw).1 d nd).1
    exact V.visible R y u nu w nw d nd l nl
  have finite (xs : List α) (U : α) (u : bad P p b U)
      (covers : ∀ Y, bad P p b Y → U ≠ Y → P.p U Y = p U → Y ∈ xs) : False := by
    induction xs generalizing U with
    | nil =>
      obtain ⟨Z, z, nz⟩ := prev U u
      obtain ⟨v, e, _⟩ := V.earlier u z nz
      exact List.not_mem_nil (covers Z v nz e)
    | cons T xs ih =>
      by_cases toward : U ≠ T ∧ P.p U T = p U ∧ bad P p b T
      · apply ih T toward.2.2
        intro W w nw r
        have ut := toward.1
        have tu := V.pushes toward.2.2.1 ut toward.2.1 u
        have hi := toward.2.2.2
        have := P.half
        have := P.lam_pos
        have big : P.a < dst (P.p T U) (P.p T W) := by rw [tu, r]; omega
        have uw : U ≠ W := by intro eq; rw [eq] at big; have := P.wide; unfold dst at *; omega
        have same := P.S U T W u.1 toward.2.2.1 ut uw.symm nw.symm big
        exact (List.mem_cons.mp (covers W w uw (same.symm.trans toward.2.1))).resolve_left nw.symm
      · apply ih U u
        intro W w nw r
        rcases List.mem_cons.mp (covers W w nw r) with eq | tail
        · subst W
          exact False.elim (toward ⟨nw, r, w⟩)
        · exact tail
  obtain ⟨xs, c⟩ := P.F b c
  exact finite xs X x (fun Y y _ _ => c Y y.1 (fun e => V.point (e ▸ y.1))
    (fun e => V.next (e ▸ y.1)) (vis Y y))

/-- If a line is close to the end, a point tight to the line and at
    an active, subcritical distance along it is close to the end. -/
theorem place (l : P.line X) (cx : close P p X) {z : α} (pt : ¬ P.line z)
    (tight : P.Tight z X) (lo : P.a < dst (P.p X z) (p X))
    (hi : dst (P.p X z) (p X) < P.H) : close P p z := by
  intro Y y _
  by_cases same : Y = X
  · subst Y; exact hi
  apply Int.lt_of_not_ge
  intro big
  rcases V.compare pt y l same (Int.lt_of_lt_of_le P.half big) lo with ⟨r, _⟩ | ⟨_, r⟩
  · have small := tight Y y same
    unfold Proj.d at small
    rw [r] at small
    omega
  · exact Int.not_le.mpr (by rw [← r]; exact cx Y y same) big

end Samples

/-- An orbit needs only its forward limit. The source of the local
    inequality can be any lift theorem. At fixed lines it is vacuous. -/
theorem forward_isometry {g r : α → α} {v : Nat → α}
    (pt : ∀ i, ¬ P.line (v i))
    (step : ∀ i, v (i + 1) = g (v i))
    (fw : ∀ X, P.line X → ∃ k, ∀ i, k ≤ i → P.p X (v i) = p X)
    (back : ∀ X, P.line X → P.line (r X) ∧ g (r X) = X)
    (move : ∀ Y, P.line Y → ∀ z u, z ≠ Y → u ≠ Y →
      P.d (g Y) (g z) (g u) = P.d Y z u)
    (turns : ∀ X, P.line X → X ≠ r X → P.d X (r X) (g X) < P.H) :
    Samples P p (v 0) (v 1) := by
  refine ⟨pt 0, pt 1, ?_, ?_⟩
  · intro X Y x y
    obtain ⟨i, hi⟩ := fw X x
    obtain ⟨j, hj⟩ := fw Y y
    exact ⟨v (i + j), pt _, hi _ (by omega), hj _ (by omega)⟩
  · intro X bx
    have x := bx.1
    obtain ⟨y, gy⟩ := back X x
    have tr := move (r X) y
    rw [gy] at tr
    have off (i) : v i ≠ r X := fun h => pt i (h.symm ▸ y)
    obtain ⟨k, h⟩ := fw X x
    obtain ⟨l, u⟩ := fw (r X) y
    have ps (z : α) (hz : z ≠ r X) :
        dst (P.p (r X) z) (p (r X)) = dst (P.p X (g z)) (p X) := by
      have t := tr z (v (k + l)) hz (off _)
      rw [← step] at t
      unfold Proj.d at t
      rw [h _ (by omega), u _ (by omega)] at t
      exact t.symm
    have ne : X ≠ r X := by
      intro same
      have fixed (i : Nat) : dst (P.p X (v i)) (p X) = dst (P.p X (v 0)) (p X) := by
        induction i with
        | zero => rfl
        | succ i ih =>
          have e := ps (v i) (off _)
          rw [← same, ← step] at e
          exact e.symm.trans ih
      have d := bx.2
      rw [← fixed k, h _ (by omega)] at d
      have := P.lam_pos
      have := P.wide
      have := P.half
      unfold dst at d
      omega
    refine ⟨r X, g X, y, ne, turns _ x ne, ?_, ?_, ps X ne⟩
    · rw [ps _ (off _), ← step]
    · rw [← tr X _ ne (off _), ← step]

/-- To replace ideal endpoint minimization, slide an ordinary point
    whose other projections are tight. -/
theorem endpoint (R : Rot P) (V : Samples P p b c)
    (slide : ∀ X, P.line X → ∃ z, ¬ P.line z ∧ P.Tight z X ∧
      P.a < dst (P.p X z) (p X) ∧ dst (P.p X z) (p X) < P.H) :
    ∃ z, ¬ P.line z ∧ ∀ Y, P.line Y → dst (P.p Y z) (p Y) < P.H := by
  rcases V.anchor R with ok | ⟨X, x, t⟩
  · exact ⟨b, V.point, fun Y y => ok Y y (fun e => V.point (e ▸ y))⟩
  obtain ⟨z, tz, f, lo, hi⟩ := slide X x
  have ok := V.place x t tz f lo hi
  exact ⟨z, tz, fun Y y => ok Y y (fun e => tz (e ▸ y))⟩

end Sharp.Ideal
