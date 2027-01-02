import InfiniteBurnside.Odd.Frame.Gate157

set_option autoImplicit false

/-!
# A test on two lines

The metric comparison uses the two raw departures towards the ends of
a longer line. A third departure, from the opposite direction, is then
confined to a single open lap. All positions below are in letters.
-/

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line
variable {ℓ m : Line O} {a b : G} {u r v q : Int} {A₀ B D : List A}

/-- Read a whole mark on a side exactly when the two incident rays
bracket it. The source ray is read from the opposite end of the line. -/
theorem block_iff (ha : ℓ.rev.IsRay a r A₀) (hb : ℓ.IsRay b v B)
    (hq : ℓ.Phase q) :
    ℓ.Block a b q O.d ↔ -r ≤ q ∧ q + O.d * ℓ.p ≤ v := by
  constructor
  · rintro ⟨P, T, w, addr⟩
    have pref := O.pref_pref (a⁻¹ * b)
    rw [w] at pref
    have src : ℓ.vtx q * (S.ev P)⁻¹ = a := by
      rw [← mark_source hq w addr]; group
    exact ⟨(ha.before_mark pref hq src).1, (hb.of_mark pref hq addr).1⟩
  · rintro ⟨lo, hi⟩
    obtain ⟨i, si, _, read⟩ := hb.at (-q).toNat
    obtain ⟨j, sj, _, rev⟩ := ha.rev_reads (q + O.d * ℓ.p).toNat
    have pi := ℓ.pos_le i
    have pj := ℓ.pos_le j
    have nn := ℓ.dp_ge
    have left := (ℓ.rev.far_pref j a).inv
    rw [rev, sg_split ℓ.lab lo (by omega : q ≤ -ℓ.pos j),
      sg_split ℓ.lab (by omega : q ≤ q + O.d * (ℓ.p : Int))
        (by omega : q + O.d * (ℓ.p : Int) ≤ -ℓ.pos j), ℓ.sg_mark hq,
      ← List.append_assoc (S.winv A₀), ← List.append_assoc (S.winv A₀ ++ _),
      List.append_assoc (S.winv A₀ ++ _ ++ wpow ℓ.V O.d)] at left
    have right := ℓ.far_pref i b
    rw [read, sg_split ℓ.lab (by omega : ℓ.pos i ≤ q) (by omega : q ≤ v),
      sg_split ℓ.lab (by omega : q ≤ q + O.d * (ℓ.p : Int)) hi, ℓ.sg_mark hq,
      ← List.append_assoc ℓ.W, ← List.append_assoc (ℓ.W ++ _),
      List.append_assoc (ℓ.W ++ _ ++ wpow ℓ.V O.d)] at right
    have pref := Old.Pref.splice ℓ.lapV left right (Nat.le_refl _)
    refine ⟨S.winv A₀ ++ sg ℓ.lab (-r) q, sg ℓ.lab (q + O.d * ℓ.p) v ++ B, ?_, ?_⟩
    · refine (O.pref_pref _).unique pref ?_
      rw [O.ev_pref, ← ℓ.sg_mark hq]
      simp only [S.ev_append, ℓ.ev_sg lo, ℓ.ev_sg (by omega : q ≤ q + O.d * (ℓ.p : Int)),
        ℓ.ev_sg hi, S.ev_winv, ha.ev_rest, hb.ev_rest, ℓ.rev_vtx]
      group
    · rw [S.ev_append, ← mul_assoc, ← ℓ.vtx_sg hi]
      exact hb.ev

/-- For a deep direction the reverse departure cannot reach the end
of lap `e`. Use a remote destination on the line itself. -/
theorem before_six (deep : Deep O.pref O.d ℓ.V)
    (ha : ℓ.IsRay a u D) (ar : ℓ.rev.IsRay a r A₀) (hq : ℓ.Phase q)
    (low : u ≤ q) : -r < q + O.e * ℓ.p := by
  have h6 := O.d_mul (ℓ.p : Int)
  let j := (q + O.e * (ℓ.p : Int) + O.d * ℓ.p).toNat
  obtain ⟨f, R, hb⟩ := ℓ.exists_ray (ℓ.rev.back j)
  have high : -ℓ.pos j ≤ f := by
    apply And.left (hb.follows (T := ℓ.Z) ?_)
    refine ⟨O.d, fun i h => ⟨by have := ℓ.pos_le i; have := ℓ.pos_le j; omega, ?_⟩⟩
    rw [ℓ.far_cross (by omega), ℓ.sg_phase (ℓ.phase_pos i) (i+j) (ℓ.pos_neg_add i j)]
  by_cases starts : -r ≤ q + O.e * ℓ.p - ℓ.p
  · have := ℓ.p_pos; omega
  have miss : ¬ ℓ.Block a (ℓ.rev.back j) (q + O.e * ℓ.p - ℓ.p) (O.d+1) := by
    intro block
    have shown : Shows (fun _ => a) ℓ (q + O.e * ℓ.p - ℓ.p) (O.d+1) (ℓ.rev.back j) :=
      ⟨hq.pred, 0, fun _ _ => block⟩
    obtain ⟨_, i, test⟩ := shown.mono (k' := O.d) (by omega)
    exact starts ((block_iff ar hb (hq.pred)).mp (test i (Nat.le_refl _))).1
  have space : q + O.e * (ℓ.p : Int) + O.d * ℓ.p ≤ f := by
    have := ℓ.pos_le j
    unfold j at *
    omega
  exact (cut_of_miss deep ha hb hq low space miss).reverse (by omega) ar |>.2

/-- No complete mark fits between opposite ends of a different line.
The comparison is made in the coordinate of ℓ. -/
theorem no_bracket (dm : ℓ.Differ m)
    (avoid : ∀ q, ℓ.Phase q → ∀ c, ¬ Runs m ℓ c q (O.d * ℓ.p))
    (dr : Dep ℓ.rev m.back r) (dv : Dep ℓ m.rev.back v) (ph : ℓ.Phase q)
    (lo : -r ≤ q) : v < q + O.d * ℓ.p := by
  obtain ⟨v', _, j, _, hj⟩ := dm.rev_right.ray_end
  have := Dep.unique dv ⟨j, fun i h => ⟨_, hj i h⟩⟩
  subst v'
  have hb := hj j (Nat.le_refl _)
  obtain ⟨k, miss⟩ := no_block_across ph (avoid q ph) hb (by
    rw [List.length_append, m.rev_W, S.winv_winv]; omega)
  obtain ⟨i, h⟩ := dr
  obtain ⟨_, ha⟩ := h (i+k) (by omega)
  exact Int.lt_of_not_ge fun hi => miss (i+k) (by omega) ((block_iff ha hb ph).mpr ⟨lo, hi⟩)

/-- There is a gap of almost one lap in the possible raw costs. -/
theorem cost_jump (ℓ : Line O) (u v : Int) :
    (v ≤ ℓ.nextPhase u + 2 * (O.e * ℓ.p) ∧ ℓ.kap 200 v - ℓ.kap 200 u < 400 * (O.e * ℓ.p) + ℓ.p) ∨
    (ℓ.nextPhase u + 2 * (O.e * ℓ.p) < v ∧ 400 * (O.e * ℓ.p) + 199 * ℓ.p < ℓ.kap 200 v - ℓ.kap 200 u) := by
  have hu := ℓ.up_spec u
  have hv := ℓ.up_spec v
  unfold kap nextPhase
  have two : (2 * (O.e : Int)) * ℓ.p = 2 * (O.e * ℓ.p) := Int.mul_assoc _ _ _
  by_cases h : v ≤ ℓ.up u * ℓ.p + 2 * (O.e * ℓ.p)
  · have val := ℓ.up_le_phase ((ℓ.phase_up u).add (2 * O.e)) (by rw [two]; exact h)
    rw [two] at val
    exact .inl ⟨h, by omega⟩
  · have up : ℓ.up u + 2 * O.e + 1 ≤ ℓ.up v := by
      have : ℓ.up u + 2 * O.e < ℓ.up v := by
        apply Int.lt_of_mul_lt_mul_right _ (by omega : (0 : Int) ≤ ℓ.p)
        rw [Int.add_mul, two]; omega
      omega
    have val := Int.mul_le_mul_of_nonneg_right up (by omega : (0 : Int) ≤ ℓ.p)
    rw [Int.add_mul, Int.add_mul, two] at val
    exact .inr ⟨by omega, by omega⟩

/-- An exact test for the expensive split. The supporting first ray
and the opposite ray toward the *same* end of m are read separately. -/
theorem split_iff (deep : Deep O.pref O.d ℓ.V)
    (dm : ℓ.Differ m) (avoid : ∀ q, ℓ.Phase q → ∀ c, ¬ Runs m ℓ c q (O.d * ℓ.p))
    (du : Dep ℓ m.back u) (dr : Dep ℓ.rev m.back r) (dv : Dep ℓ m.rev.back v) :
    let q := ℓ.nextPhase u
    400 * (O.e * ℓ.p) + ℓ.p ≤ ℓ.kap 200 v - ℓ.kap 200 u ↔
      q + O.e * ℓ.p - ℓ.p < -r ∧ -r < q + O.e * ℓ.p ∧
      q + 2 * (O.e * ℓ.p) < v ∧ v < q + 2 * (O.e * ℓ.p) + ℓ.p := by
  intro t
  have h6 := O.d_mul (ℓ.p : Int)
  have ph : ℓ.Phase t := ℓ.phase_up u
  have cut : -r < t + O.e * ℓ.p := by
    obtain ⟨i, hi⟩ := du
    obtain ⟨j, hj⟩ := dr
    obtain ⟨_, ha⟩ := hi (i+j) (by omega)
    obtain ⟨_, ar⟩ := hj (i+j) (by omega)
    exact before_six deep ha ar ph (ℓ.up_spec u).1
  have top := no_bracket dm avoid dr dv (ph.add O.e) (Int.le_of_lt cut)
  have jump := ℓ.cost_jump u v
  change (_ ≤ t + _ ∧ _) ∨ (t + _ < _ ∧ _) at jump
  constructor
  · intro big
    have lo : t + O.e * ℓ.p - ℓ.p < -r := by
      apply Int.lt_of_not_ge
      intro le
      have := no_bracket dm avoid dr dv ph.pred le
      omega
    exact ⟨lo, cut, by omega, by omega⟩
  · rintro ⟨_, _, wide, _⟩
    omega

end Line

namespace Scene
open Clock Tight
variable {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s : Nat → G} {e : Int}

theorem read_pair (lX : C.line X) (m : C.Dir X)
    {u r v : Int} (du : Dep (C.ln X) m.val.back u) (dr : Dep (C.ln X).rev m.val.back r)
    (dv : Dep (C.ln X) m.val.rev.back v) :
    let L := C.ln X
    let q := L.nextPhase u
    400 * (O.e * L.p) + L.p ≤ L.kap 200 v - L.kap 200 u ↔
      q + O.e * L.p - L.p < -r ∧ -r < q + O.e * L.p ∧
      q + 2 * (O.e * L.p) < v ∧ v < q + 2 * (O.e * L.p) + L.p :=
  Line.split_iff (C.deep _ lX) (m.differ lX)
    (fun _ hq _ h => R.no_mark_on (C.cur X lX) m.cur (m.differ lX).1 hq h.symm) du dr dv

end Scene
end Paths
