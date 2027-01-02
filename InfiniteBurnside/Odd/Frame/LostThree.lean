import InfiniteBurnside.Odd.Frame.MeetArms
import InfiniteBurnside.Odd.Frame.BaseTile
import InfiniteBurnside.Odd.Frame.GateBound

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# The three-lap rule, and width three

`Lost3 O` is statement (3) of docs/odd.md. A path `g * h` contains `m` laps of `V` in a row. If `g` contains the
first of them and `h` the last one, then no three laps in a row are missed: for `m = i + 3 + j`, the first
half touches lap `i + 1`, or the second half touches lap `i + 3`.
-/

namespace Paths.Scene.Measure
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {ℓ : Line O} {Z : G} {e r t : Int} {L N V : List A}

/-- **The clip of a block of `2 d + 3` laps**, from both rules: one side sees the first `d` laps, or the other one the last `d`. -/
theorem Framed.clip (h : Framed O) (h3 : Lost3 O) : Clip R := by
  intro V cur P D Y Z block hY hZ eq
  have lap := R.cur_lap V cur
  have de : O.d = O.e + 1 := rfl
  have e0 := O.e_pos
  have base : ∀ i j k : Nat, i + j + k = O.e + 4 + O.d → O.pref (S.ev Y * S.ev Z) = P ++ wpow V i ++ wpow V j ++ (wpow V k ++ D) := by
    intro i j k s
    rw [← eq, block, ← s]; exact periodic_slide _ _ _ _ _ _
  have all : O.pref (S.ev Y * S.ev Z) = P ++ wpow V (O.e + 4 + O.d) ++ D := by rw [← eq, block]
  have occ : ∃ P T, O.Pref (P ++ wpow V O.d ++ T) := by
    have p := O.pref_pref (S.ev Y * S.ev Z)
    rw [base 0 O.d (O.e + 4) (by omega)] at p
    exact ⟨_, _, p⟩
  have cut : ∀ {i j : Nat}, i ≤ j → wpow V j ++ D <:+ Z → wpow V i ++ D <:+ Z := by
    rintro i j le ⟨N, hN⟩
    refine ⟨N ++ wpow V (j - i), ?_⟩
    rw [← hN, show j = j - i + i by omega, wpow_add]
    simp only [List.append_assoc, Nat.add_sub_cancel]
  by_cases goal : wpow V O.d ++ D <:+ Z
  · exact .inr goal
  left
  -- the rule of `d` laps, at the end and at the beginning
  have see : ∀ l r : Nat, l + O.d + r = O.e + 4 + O.d → (P ++ wpow V (l + 1) <+: Y) ∨ (wpow V (r + 1) ++ D <:+ Z) := by
    intro l r s
    have mid := h V lap (S.ev Y) (S.ev Z) (P ++ wpow V l) (wpow V r ++ D) (base l O.d r s)
    rw [hY, hZ] at mid
    rcases mid with ⟨x, W, T, _, a⟩ | ⟨W, y, T, _, a⟩
    · exact .inl ⟨x :: T, by rw [a, wpow_succ']; simp only [List.append_assoc]⟩
    · exact .inr ⟨T ++ [y], by rw [a, wpow_succ]; simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  have one : P ++ V <+: Y := by
    rcases see 0 (O.e + 4) (by omega) with a | a
    · simpa [wpow] using a
    · exact absurd (cut (by omega) a) goal
  rcases see O.e 4 (by omega) with a | last
  · rw [de]; exact a
  have last : V ++ D <:+ Z := by have := cut (show 1 ≤ 4 + 1 by omega) last; simpa [wpow] using this
  have step : ∀ k : Nat, k ≤ O.e → P ++ wpow V (k + 1) <+: Y := by
    intro k
    induction k with
    | zero => intro _; simpa [wpow] using one
    | succ k ih =>
      intro le
      have _ := ih (by omega)
      rcases h3 V lap occ (S.ev Y) (S.ev Z) P D _ all (by rw [hY]; exact one) (by rw [hZ]; exact last) (k + 2) (2 * O.e - k) (by omega) with
        ⟨x, W, T, _, a⟩ | ⟨W, y, T, _, a⟩
      · rw [hY] at a; exact ⟨x :: T, a.symm⟩
      · rw [hZ] at a
        exact absurd (cut (show O.d ≤ 2 * O.e - k by omega) ⟨T ++ [y], by rw [a]; simp only [List.append_assoc, List.cons_append, List.nil_append]⟩) goal
  rw [de]; exact step O.e (Nat.le_refl _)

/-- Seen from the two ends of a line, fewer than three whole laps are missed. No condition on long runs. -/
theorem Lost3.three (h : Lost3 O) (a : ℓ.IsRay Z e L) (b : ℓ.rev.IsRay Z t N)
    (pr : ℓ.Phase r) (early : e ≤ r) : -t < r + 3 * (ℓ.p : Int) := by
  apply Int.lt_of_not_ge
  intro late
  have p0 := ℓ.p_pos
  obtain ⟨k, hk⟩ := pr
  obtain ⟨i, large, lo, f⟩ := a.at (k.natAbs + e.natAbs + O.d + 7)
  obtain ⟨j, big, hi, g⟩ := b.at (k.natAbs + t.natAbs + O.d + 7)
  have posi := ℓ.pos_le i
  have posj := ℓ.pos_le j
  let m := (i + k).toNat
  let n := (j - k - 3).toNat
  have em : (m : Int) = i + k := by unfold m; omega
  have en : (n : Int) = j - k - 3 := by unfold n; omega
  have total : i + j = m + 3 + n := by omega
  have base : O.pref (((ℓ.back i)⁻¹ * Z) * (Z⁻¹ * ℓ.rev.back j)) = ℓ.W ++ wpow ℓ.V (i + j) ++ ℓ.Z := by
    rw [← mul_assoc, mul_assoc _ Z, mul_inv, mul_one]
    change ℓ.far i (ℓ.rev.back j) = _
    rw [ℓ.far_cross (by omega)]
  -- both halves show a lap
  have near : ∀ (n : Line O) {z : G} {q : Int} {T : List A} {l : Nat}, n.pos l + n.p ≤ q →
      n.far l z = n.W ++ sg n.lab (n.pos l) q ++ T → n.W ++ n.V <+: n.far l z := by
    intro n z q T l le f
    have e1 : sg n.lab (n.pos l) (n.pos l + n.p) = n.V := by
      have := n.sg_phase (n.phase_pos l) 1 rfl
      rw [show wpow n.V 1 = n.V by simp [wpow], show n.pos l + ((1 : Nat) : Int) * n.p = n.pos l + n.p by omega] at this
      exact this
    refine ⟨sg n.lab (n.pos l + n.p) q ++ T, ?_⟩
    rw [f, sg_split n.lab (by have := n.p_pos; omega : n.pos l ≤ n.pos l + n.p) le, e1]
    simp only [List.append_assoc]
  have room : ∀ l : Nat, 2 ≤ l → ℓ.pos l + ℓ.p ≤ -((l : Int) - 1) := by
    intro l hl
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ ℓ.p by omega) (show (0 : Int) ≤ (l : Int) - 1 by omega)
    have e : ((l : Int) - 1) * ℓ.p = l * ℓ.p - ℓ.p := by rw [Int.sub_mul, Int.one_mul]
    unfold Line.pos
    omega
  have first : ℓ.W ++ ℓ.V <+: O.pref ((ℓ.back i)⁻¹ * Z) := near ℓ (by have := room i (by omega); omega) f
  have last : ℓ.V ++ ℓ.Z <:+ O.pref (Z⁻¹ * ℓ.rev.back j) := by
    have q := near ℓ.rev (by have := room j (by omega); rw [Line.rev_pos, Line.rev_p]; omega) g
    apply (Tile.inv_pre (S:=S)).mp
    rw [S.winv_append, ← ℓ.rev_V]
    have : S.winv (O.pref (Z⁻¹ * ℓ.rev.back j)) = ℓ.rev.far j Z := by
      unfold Line.far; rw [reflect O Z (ℓ.rev.back j)]
    rw [this]; exact q
  rcases h ℓ.V ℓ.lapV ⟨_, _, ℓ.crossV⟩ _ _ _ _ _ base first last m n total with ⟨x, U, T, edge, hit⟩ | ⟨U, y, T, tail, hit⟩
  · refine cannot_follow (k := m) (r := r) (N := T) a lo f edge hit ?_ early
    unfold Line.pos
    rw [em, Int.add_mul, hk]; omega
  · have edge : ℓ.rev.V = S.bar y :: S.winv U := by
      rw [ℓ.rev_V, tail, S.winv_append, S.winv_singleton, List.singleton_append]
    refine cannot_follow (k := n) (r := -(r + 3 * ℓ.p)) (N := S.winv T) b hi g edge ?_ ?_ (by omega)
    · unfold Line.far
      rw [reflect O Z (ℓ.rev.back j), hit, ℓ.rev_W, ℓ.rev_V]
      simp only [S.winv_append, S.winv_cons, S.winv_wpow, List.append_assoc, List.cons_append, List.nil_append]
    · rw [Line.rev_pos, Line.rev_p]
      unfold Line.pos
      rw [en, Int.sub_mul, Int.sub_mul, hk]; omega

/-- The two departures of a target from a line are at most three laps apart. -/
class Narrow (O : Old S) : Prop where
  three : ∀ (ℓ : Line O) (s : Nat → G) (e r : Int), Dep ℓ s e → Dep ℓ.rev s r → ℓ.width e r ≤ 3

/-- The gap of the two ends, in the form of `Ungapped`. -/
theorem Lost3.gap (h : Lost3 O) (ℓ : Line O) (s : Nat → G) (e r : Int) (de : Dep ℓ s e) (dr : Dep ℓ.rev s r) : -r ≤ ℓ.nextPhase e + 3 * ℓ.p := by
  obtain ⟨i, a⟩ := de
  obtain ⟨j, b⟩ := dr
  obtain ⟨_, u⟩ := a (i + j) (by omega)
  obtain ⟨_, v⟩ := b (i + j) (by omega)
  exact Int.le_of_lt (h.three u v (ℓ.phase_up e) (ℓ.up_spec e).1)

theorem Lost3.narrow (h : Lost3 O) : Narrow O :=
  ⟨fun ℓ s e r de dr => Line.width_le.mpr (h.gap ℓ s e r de dr)⟩

/-- Both rules for the current laps, as the class that all readings use. -/
theorem Framed.rules (h : Framed O) (l : Lost3 O) : Ungapped O := h.ungapped l.gap l

theorem clip_rule [u : Ungapped O] : Clip R := u.framed.clip u.lost

end Paths.Scene.Measure
