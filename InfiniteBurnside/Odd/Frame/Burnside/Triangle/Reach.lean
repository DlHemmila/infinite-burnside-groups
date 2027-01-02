import InfiniteBurnside.Odd.Frame.Burnside.Reading.Rotation

set_option autoImplicit false

/-!
# Paths from a point to the ends of a line

* `far_of_point`, `to_end`: a path from a point `a` that reads a mark of `n` is, after the mark's
  start, the path from the backward end of `n`; and replacing what follows the mark gives the path
  from `a` to the forward end.
* `Late.power_short`: a power of a current lap in the periodic word of a later lap is shorter than
  a lap.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line

variable {ℓ n : Line O}

theorem end_of {a u : G} {P T : List A} {k : Nat} {q : Int} (hq : n.Phase q)
    (h : O.pref (a⁻¹ * u) = P ++ (wpow n.V k ++ T)) (hv : n.vtx q = a * S.ev P) :
    n.vtx (q + k * n.p) * S.ev T = u := by
  have hk : (0 : Int) ≤ (k : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have h1 := n.vtx_sg (by omega : q ≤ q + (k : Int) * n.p)
  rw [n.sg_phase hq k rfl] at h1
  have h2 := O.ev_pref (a⁻¹ * u)
  rw [h, S.ev_append, S.ev_append] at h2
  rw [h1, hv, mul_assoc, mul_assoc, h2, mul_inv_left]

theorem back_sg (i : Nat) {q : Int} (h : n.pos i ≤ q) :
    n.back i * S.ev (n.W ++ sg n.lab (n.pos i) q) = n.vtx q := by
  rw [n.vtx_sg h, S.ev_append]
  unfold back
  group

/-- From the start of a mark on, the path from a point is the path from the
backward end of the line. -/
theorem far_of_point {a u : G} {P T : List A} {q : Int} (hq : n.Phase q)
    (h : O.pref (a⁻¹ * u) = P ++ (wpow n.V O.d ++ T)) (hv : n.vtx q = a * S.ev P) :
    ∃ i₁ : Nat, ∀ i, i₁ ≤ i → n.pos i ≤ q ∧
      n.far i u = (n.W ++ sg n.lab (n.pos i) q) ++ (wpow n.V O.d ++ T) := by
  have hp := O.pref_pref (a⁻¹ * u)
  rw [h, ← List.append_assoc] at hp
  obtain ⟨i₁, hi⟩ := far_of_mark hp hq (end_of hq h hv)
  refine ⟨i₁, fun i hi' => ?_⟩
  obtain ⟨l, f⟩ := hi i hi'
  refine ⟨l, ?_⟩
  rw [f, sg_split n.lab l (by lomega : q ≤ q + O.d * n.p), n.sg_mark hq]
  simp only [List.append_assoc]

/-- The path from a point to the far points of the forward end. -/
theorem to_end {a u : G} {P T : List A} {q : Int} (hq : n.Phase q)
    (h : O.pref (a⁻¹ * u) = P ++ (wpow n.V O.d ++ T)) (hv : n.vtx q = a * S.ev P) (m : Nat) :
    ∃ j₁ : Nat, ∀ j, j₁ ≤ j → ∃ r : Nat, m ≤ r ∧ O.d ≤ r ∧ -(n.pos j) = q + (r : Int) * n.p ∧
      O.pref (a⁻¹ * n.rev.back j) = P ++ (wpow n.V r ++ n.Z) := by
  obtain ⟨x, hx⟩ := id hq
  refine ⟨(x + m + O.d).toNat, fun j hj => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Nat, (r : Int) = j - x := ⟨(j - x).toNat, by omega⟩
  have hpos : -(n.pos j) = q + (r : Int) * n.p := by
    unfold pos
    rw [hr, hx, Int.sub_mul]
    omega
  refine ⟨r, by omega, by omega, hpos, ?_⟩
  have hp := O.pref_pref (a⁻¹ * u)
  rw [h, ← List.append_assoc] at hp
  have p1 := Old.Pref.splice n.lapV hp n.crossV (k := r) (by omega)
  rw [← List.append_assoc]
  apply p1.eq_pref
  have hnn : (0 : Int) ≤ (r : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have h1 := n.vtx_sg (by omega : q ≤ q + (r : Int) * n.p)
  rw [n.sg_phase hq r rfl] at h1
  rw [n.rev_back, hpos, h1, hv, S.ev_append, S.ev_append]
  group

end Line

namespace Scene

variable {R : Ranks O} {w : Int → A} {v : Nat}

/-- If a current line reads the periodic word of a later lap for a lap and a period, a
lap lies on it. -/
theorem Late.no_long (L : Late R w v) {n : Line O} (hn : R.Cur n.V) {q x : Int} {k : Nat}
    (hk : v + n.p ≤ k) (h : seg n.lab q k = seg w x k) : False := by
  have hall := period_bound (a := 0) n.p_pos L.v_pos (per_shift n.per q) (per_shift L.per x)
    (fun y h2 h3 => seg_get h h2 (by omega))
  apply L.not_on hn 0 (q - x)
  apply seg_congr
  intro i _
  have := hall (i - x)
  have e1 : q + ((i : Int) - x) = q - x + i := by omega
  have e2 : x + ((i : Int) - x) = 0 * v + i := by omega
  rw [e1, e2] at this
  exact this

/-- A power of a current lap in the word is shorter than a lap. -/
theorem Late.power_short (L : Late R w v) {n : Line O} (hn : R.Cur n.V) {q x : Int} {k : Nat}
    (hk : 2 ≤ k) (hq : n.Phase q) (h : seg n.lab q (k * n.p) = seg w x (k * n.p)) :
    k * n.p < v := by
  have hp := n.p_pos
  have hv := L.v_pos
  apply Nat.lt_of_not_le
  intro hle
  by_cases h1 : v + n.p ≤ k * n.p
  · exact L.no_long hn h1 h
  · by_cases h2 : k * n.p = v
    · have hs' : Per (fun y => n.lab (q + y)) (v : Int) := by
        intro y
        have h3 := (per_shift n.per q).add_mul y k
        have e : (k : Int) * n.p = v := by rw [← h2, Int.natCast_mul]
        rw [e] at h3
        exact h3
      have hall := same_period hv hs' (per_shift L.per x) (fun y h3 h4 => seg_get h h3 (by omega))
      refine L.no_long hn (k := v + n.p) (q := q) (x := x) (Nat.le_refl _) ?_
      exact seg_congr (fun i _ => hall i)
    · obtain ⟨t, ht'⟩ : ∃ t, k * n.p = v + t := ⟨k * n.p - v, by omega⟩
      obtain ⟨r, hr⟩ : ∃ r, n.p = t + r := ⟨n.p - t, by omega⟩
      have b1 : seg n.lab (q + v) t = seg n.lab q t := by
        apply seg_congr
        intro i hi
        have c1 := seg_get h (x := v + i) (by omega) (by omega)
        have c2 := seg_get h (x := i) (by omega) (by omega)
        have c3 := L.per (x + i)
        have e1 : x + ((v : Int) + i) = x + i + v := by omega
        have e2 : q + ((v : Int) + i) = q + v + i := by omega
        rw [e1, c3, ← c2, e2] at c1
        exact c1
      have b2 : seg n.lab (q + r) t = seg n.lab (q + v) t := by
        have e : q + (v : Int) = q + r + ((k : Int) - 1) * n.p := by
          have e1 : ((k * n.p : Nat) : Int) = (k : Int) * n.p := Int.natCast_mul _ _
          rw [Int.sub_mul]
          omega
        rw [e, seg_per n.per]
      have hVq : n.V = seg n.lab q n.p := by
        have := Vis.seg_power n hq 1
        rw [Nat.one_mul, wpow_succ, wpow_zero, List.append_nil] at this
        exact this.symm
      have c1 : n.V = seg n.lab q t ++ seg n.lab (q + t) r := by
        rw [hVq, ← seg_add, ← hr]
      have c2 : n.V = seg n.lab q r ++ seg n.lab q t := by
        have e : n.p = r + t := by omega
        rw [← b1, ← b2, ← seg_add, ← e]
        exact hVq
      have hr0 : 0 < r := by
        apply Nat.pos_of_ne_zero
        intro h0
        have := Nat.mul_le_mul_right n.p hk
        omega
      exact R.unbordered n.V n.lapV _ _ _ (seg_ne_nil _ _ (by omega)) (seg_ne_nil _ _ hr0) c1 c2

end Scene

end Paths
