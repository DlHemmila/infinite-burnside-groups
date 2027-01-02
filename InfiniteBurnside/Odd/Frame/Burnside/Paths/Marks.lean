import InfiniteBurnside.Odd.Frame.Burnside.Paths.Lines

set_option autoImplicit false

/-!
# Departures from a line

A path starting far back on a line follows it up to its departure.
Coverage controls how that departure moves with the target. The
opposite ends cannot overlap across a full mark (`IsRay.no_overlap`).
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

namespace Line

variable {O : Old S} {ℓ : Line O}

theorem V_head {x : A} {U' : List A} (h : ℓ.V = x :: U') : x = ℓ.lab 0 := by
  rw [ℓ.V_cons] at h
  injection h with h1 _
  exact h1.symm

theorem V_last {y : A} {U' : List A} (h : ℓ.V = U' ++ [y]) : y = ℓ.lab (-1) := by
  rw [ℓ.V_snoc] at h
  have := (List.append_inj' h rfl).2
  injection this with h1 _
  exact h1.symm

theorem rev_pos (j : Nat) : ℓ.rev.pos j = ℓ.pos j := rfl

/-- A path from the end does not follow the line beyond its departure. -/
theorem IsRay.not_past {a : G} {e q : Int} {R R₁ U' : List A} {x : A} {i : Nat}
    (h : ℓ.IsRay a e R) (hq : ℓ.Phase q) (li : ℓ.pos i ≤ e)
    (fi : ℓ.far i a = ℓ.W ++ sg ℓ.lab (ℓ.pos i) e ++ R) (h1 : e ≤ q)
    (hV : ℓ.V = x :: U') (hR : ℓ.far i a = (ℓ.W ++ sg ℓ.lab (ℓ.pos i) q) ++ x :: R₁) :
    False := by
  have hx : x = ℓ.lab q := by
    rw [V_head hV]
    have := ℓ.lab_phase hq 0
    rw [Int.add_zero] at this
    exact this.symm
  have e1 : ℓ.far i a = ℓ.W ++ sg ℓ.lab (ℓ.pos i) (q + 1) ++ R₁ := by
    rw [hR, hx, sg_snoc ℓ.lab (by lomega : ℓ.pos i < q + 1)]
    have e0 : q + 1 - 1 = q := by lomega
    rw [e0]
    simp only [List.append_assoc, List.singleton_append]
  rw [fi] at e1
  simp only [List.append_assoc] at e1
  obtain ⟨R₀, hR₀⟩ := sg_append_eq (List.append_cancel_left e1) li (by lomega : e < q + 1)
  exact absurd rfl (h.stop _ _ hR₀)

/-- Start the tested mark one copy behind q. Its second start is
already beyond the first departure. -/
theorem IsRay.ahead {a b : G} {ea eb q : Int} {Ra Rb : List A}
    (ha : ℓ.IsRay a ea Ra) (hb : ℓ.IsRay b eb Rb) (deep : Deep O.pref O.d ℓ.V) (hq : ℓ.Phase q)
    (h1 : ea ≤ q) (h2 : q + O.e * ℓ.p ≤ eb) :
    ∃ L, O.pref (a⁻¹ * b) = L ++ ℓ.lab (-1) :: (sg ℓ.lab (q + O.e * ℓ.p) eb ++ Rb) := by
  let r := q - ℓ.p
  have pr : ℓ.Phase r := by simpa only [Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg] using hq.add (-1)
  have stop : r + O.d * ℓ.p = q + O.e * ℓ.p := by
    unfold Old.d r
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega
  obtain ⟨i, hi, ⟨la, fa⟩, ⟨lb, fb⟩⟩ := ha.at₂ hb (-r).toNat
  have li : ℓ.pos i ≤ r := by have := ℓ.pos_le i; omega
  have hd : ℓ.far i b =
      (ℓ.W ++ sg ℓ.lab (ℓ.pos i) r) ++ wpow ℓ.V O.d ++ (sg ℓ.lab (q + O.e * ℓ.p) eb ++ Rb) := by
    rw [fb, sg_split ℓ.lab li (by lomega : r ≤ eb),
      sg_split ℓ.lab (by lomega : r ≤ q + O.e * ℓ.p) h2, ← stop, ℓ.sg_mark pr]
    simp only [List.append_assoc]
  have hval : S.ev (ℓ.far i b) = S.ev (ℓ.far i a) * S.ev (O.pref (a⁻¹ * b)) := by
    rw [ℓ.ev_far, ℓ.ev_far, O.ev_pref]
    group
  rcases Old.Pref.deep (ℓ.far_pref i b) (ℓ.far_pref i a) (O.pref_pref _) hval deep hd with
    ⟨x, U', R, hV, hR⟩ | ⟨U', y, L, hV, hL⟩
  · have sh : sg ℓ.lab (ℓ.pos i) q = sg ℓ.lab (ℓ.pos i) r ++ ℓ.V := by
      have hpos := ℓ.p_pos
      rw [sg_split ℓ.lab li (by unfold r; omega : r ≤ q), ℓ.sg_phase pr 1 (by unfold r; omega)]
      simp only [wpow_succ, wpow_zero, List.append_nil]
    apply False.elim
    apply ha.not_past hq la fa h1 hV
    rw [sh, ← List.append_assoc]
    exact hR
  · exact ⟨L, by rw [hL, V_last hV]⟩

/-- The path from `a` to the forward end, read from the ray of the reversed
line: first the inverse of the rest, then the line forwards, then the collar. -/
theorem IsRay.rev_reads {z : G} {e' : Int} {R' : List A} (h' : ℓ.rev.IsRay z e' R')
    (n : Nat) :
    ∃ j, n ≤ j ∧ -e' ≤ -ℓ.pos j ∧
      S.winv (ℓ.rev.far j z) = S.winv R' ++ sg ℓ.lab (-e') (-ℓ.pos j) ++ ℓ.Z := by
  obtain ⟨j, hj, lj, fj⟩ := h'.at n
  have hrp : ℓ.rev.pos j = ℓ.pos j := rfl
  refine ⟨j, hj, by lomega, ?_⟩
  rw [fj, S.winv_append, S.winv_append, ℓ.rev_sg, S.winv_winv, ℓ.rev_W, S.winv_winv, hrp,
    List.append_assoc]

/-- Change of end, the overlap.  If the path from the forward end
leaves the line first, the stretch that both paths follow contains no mark. -/
theorem IsRay.no_overlap {z : G} {e e' q : Int} {R R' : List A}
    (h : ℓ.IsRay z e R) (h' : ℓ.rev.IsRay z e' R') (hq : ℓ.Phase q)
    (h1 : -e' ≤ q) (h2 : q + O.d * ℓ.p ≤ e) : False := by
  obtain ⟨i, hi, li, fi⟩ := h.at (-q).toNat
  obtain ⟨j, hj, lj, fj⟩ := h'.rev_reads (q + O.d * ℓ.p).toNat
  have hi2 := ℓ.pos_le i
  have hj2 := ℓ.pos_le j
  have e1 : ℓ.far i z =
      (ℓ.W ++ sg ℓ.lab (ℓ.pos i) q) ++ wpow ℓ.V O.d ++ (sg ℓ.lab (q + O.d * ℓ.p) e ++ R) := by
    rw [fi, sg_split ℓ.lab (by lomega : ℓ.pos i ≤ q) (by lomega : q ≤ e),
      sg_split ℓ.lab (by lomega : q ≤ q + O.d * ℓ.p) h2, ℓ.sg_mark hq]
    simp only [List.append_assoc]
  have e2 : S.winv (ℓ.rev.far j z) =
      (S.winv R' ++ sg ℓ.lab (-e') q) ++ wpow ℓ.V O.d ++
        (sg ℓ.lab (q + O.d * ℓ.p) (-ℓ.pos j) ++ ℓ.Z) := by
    rw [fj, sg_split ℓ.lab h1 (by lomega : q ≤ -ℓ.pos j),
      sg_split ℓ.lab (by lomega : q ≤ q + O.d * ℓ.p) (by lomega : q + O.d * ℓ.p ≤ -ℓ.pos j),
      ℓ.sg_mark hq]
    simp only [List.append_assoc]
  have p1 : O.Pref ((ℓ.W ++ sg ℓ.lab (ℓ.pos i) q) ++ wpow ℓ.V O.d ++
      (sg ℓ.lab (q + O.d * ℓ.p) e ++ R)) := by
    rw [← e1]
    exact ℓ.far_pref i z
  have p2 : O.Pref ((S.winv R' ++ sg ℓ.lab (-e') q) ++ wpow ℓ.V O.d ++
      (sg ℓ.lab (q + O.d * ℓ.p) (-ℓ.pos j) ++ ℓ.Z)) := by
    rw [← e2]
    exact (ℓ.rev.far_pref j z).inv
  have p3 := Old.Pref.splice ℓ.lapV p2 p1 (Nat.le_refl O.d)
  have hval : S.ev ((S.winv R' ++ sg ℓ.lab (-e') q) ++ wpow ℓ.V O.d ++
      (sg ℓ.lab (q + O.d * ℓ.p) e ++ R)) = 1 := by
    rw [← ℓ.sg_mark hq]
    simp only [S.ev_append]
    rw [S.ev_winv, ℓ.ev_sg h1, ℓ.ev_sg (by lomega : q ≤ q + O.d * ℓ.p), ℓ.ev_sg h2, h.ev_rest,
      h'.ev_rest, ℓ.rev_vtx]
    group
  have hl := congrArg List.length (p3.eq_nil hval)
  simp only [List.length_append, length_wpow, ℓ.length_V, List.length_nil] at hl
  have := ℓ.p_pos
  lomega

end Line

end Paths

/-!
# Reading a mark

Splicing determines both sides of a marked interval. Two marks of
the same line lie on one continuous stretch (`one_stretch`), and
opposite orientations are impossible (`no_opposite`).
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

namespace Old

variable {O : Old S}

/-- Redirection.  Two preferred words that pass a mark at the same
place agree before it. -/
theorem Pref.eq_before {U P₁ T₁ P₂ T₂ : List A} (hU : O.Lap U)
    (h1 : O.Pref (P₁ ++ wpow U O.d ++ T₁)) (h2 : O.Pref (P₂ ++ wpow U O.d ++ T₂))
    (e : S.ev P₁ = S.ev P₂) : P₁ = P₂ := by
  have h3 := Pref.splice hU h1 h2 (Nat.le_refl O.d)
  have h4 := h3.unique h2 (by simp only [S.ev_append]; rw [e])
  exact List.append_cancel_right (List.append_cancel_right h4)

/-- Two preferred words that pass a mark and end at the same place agree after
the mark. -/
theorem Pref.eq_after {U P₁ T₁ P₂ T₂ : List A} (hU : O.Lap U)
    (h1 : O.Pref (P₁ ++ wpow U O.d ++ T₁)) (h2 : O.Pref (P₂ ++ wpow U O.d ++ T₂))
    (e : S.ev T₁ = S.ev T₂) : T₁ = T₂ := by
  have h3 := Pref.splice hU h1 h2 (Nat.le_refl O.d)
  have h4 := h3.unique h1 (by simp only [S.ev_append]; rw [e])
  simp only [List.append_assoc] at h4
  exact (List.append_cancel_left (List.append_cancel_left h4)).symm

end Old

namespace Line

variable {O : Old S} {ℓ : Line O}

/-- Redirection with an end as source.  If a preferred word reads a
mark of the line and then `T`, the path from the backward end of the line to
the endpoint follows the line through the mark and then reads `T`. -/
theorem far_of_mark {b : G} {q : Int} {P T : List A} (hw : O.Pref (P ++ wpow ℓ.V O.d ++ T))
    (hq : ℓ.Phase q) (hb : ℓ.vtx (q + O.d * ℓ.p) * S.ev T = b) :
    ∃ i₁ : Nat, ∀ i, i₁ ≤ i → ℓ.pos i ≤ q ∧
      ℓ.far i b = ℓ.W ++ sg ℓ.lab (ℓ.pos i) (q + O.d * ℓ.p) ++ T := by
  obtain ⟨m, hm⟩ := id hq
  refine ⟨(-m).toNat, ?_⟩
  intro i hi
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = m + O.d + i := ⟨(m + O.d + i).toNat, by lomega⟩
  have hqk : q + O.d * ℓ.p = ℓ.pos i + (k : Int) * ℓ.p := by
    rw [hk, hm, Int.add_mul, Int.add_mul]
    unfold pos
    lomega
  have h0 : 0 ≤ (m + (i : Int)) * (ℓ.p : Int) := Int.mul_nonneg (by lomega) (by lomega)
  rw [Int.add_mul] at h0
  have hle : ℓ.pos i ≤ q := by
    unfold pos
    lomega
  refine ⟨hle, ?_⟩
  have p3 := Old.Pref.splice ℓ.lapV ℓ.crossV hw (k := k) (by lomega)
  rw [← ℓ.sg_phase (ℓ.phase_pos i) k hqk] at p3
  apply ℓ.far_eq p3
  simp only [S.ev_append]
  rw [(inv_mul_eq hb.symm).symm, ℓ.ev_sg (by lomega : ℓ.pos i ≤ q + O.d * ℓ.p)]
  group

/-- If the path from the end reads the line up to a position `c` and then `T`,
then `c` is not beyond the departure, and `T` is the remaining stretch of the
line followed by the rest of the ray. -/
theorem IsRay.follows {b : G} {e c : Int} {R T : List A} (h : ℓ.IsRay b e R)
    (hc : ∃ i₁ : Nat, ∀ i, i₁ ≤ i →
      ℓ.pos i ≤ c ∧ ℓ.far i b = ℓ.W ++ sg ℓ.lab (ℓ.pos i) c ++ T) :
    c ≤ e ∧ T = sg ℓ.lab c e ++ R := by
  obtain ⟨i₁, hc⟩ := hc
  obtain ⟨i, hi, li, fi⟩ := h.at i₁
  obtain ⟨lc, fc⟩ := hc i hi
  rw [fi] at fc
  simp only [List.append_assoc] at fc
  have f2 := List.append_cancel_left fc
  by_cases hlt : e < c
  · obtain ⟨R₀, hR₀⟩ := sg_append_eq f2 li hlt
    exact absurd rfl (h.stop _ _ hR₀)
  · have hce : c ≤ e := by lomega
    refine ⟨hce, ?_⟩
    rw [sg_split ℓ.lab lc hce, List.append_assoc] at f2
    exact (List.append_cancel_left f2).symm

/-- After a mark of the line, a preferred path is the path from the backward
end of the line. -/
theorem IsRay.of_mark {b : G} {e q : Int} {R P T : List A} (h : ℓ.IsRay b e R)
    (hw : O.Pref (P ++ wpow ℓ.V O.d ++ T)) (hq : ℓ.Phase q)
    (hb : ℓ.vtx (q + O.d * ℓ.p) * S.ev T = b) :
    q + O.d * ℓ.p ≤ e ∧ T = sg ℓ.lab (q + O.d * ℓ.p) e ++ R := by
  obtain ⟨i₁, hi₁⟩ := far_of_mark hw hq hb
  apply h.follows
  refine ⟨i₁, fun i hi => ?_⟩
  obtain ⟨l1, f1⟩ := hi₁ i hi
  exact ⟨by lomega, f1⟩

/-- Before a mark of the line, a preferred path is the reverse of the path
from the forward end of the line. -/
theorem IsRay.before_mark {a : G} {e' q : Int} {R' P T : List A} (h' : ℓ.rev.IsRay a e' R')
    (hw : O.Pref (P ++ wpow ℓ.V O.d ++ T)) (hq : ℓ.Phase q)
    (ha : ℓ.vtx q * (S.ev P)⁻¹ = a) :
    -e' ≤ q ∧ P = S.winv R' ++ sg ℓ.lab (-e') q := by
  have hw' : O.Pref (S.winv T ++ wpow ℓ.rev.V O.d ++ S.winv P) := by
    have := hw.inv
    rw [S.winv_append, S.winv_append, S.winv_wpow, ← ℓ.rev_V, ← List.append_assoc] at this
    exact this
  have hq' : ℓ.rev.Phase (-(q + O.d * ℓ.p)) := ℓ.rev_phase (hq.add O.d)
  have hb' : ℓ.rev.vtx (-(q + O.d * ℓ.p) + O.d * ℓ.rev.p) * S.ev (S.winv P) = a := by
    rw [ℓ.rev_vtx, ℓ.rev_p, S.ev_winv]
    have e0 : -(-(q + O.d * (ℓ.p : Int)) + O.d * ℓ.p) = q := by lomega
    rw [e0]
    exact ha
  obtain ⟨l1, f1⟩ := h'.of_mark hw' hq' hb'
  rw [ℓ.rev_p] at l1 f1
  have e1 : -(q + O.d * (ℓ.p : Int)) + O.d * ℓ.p = -q := by lomega
  rw [e1] at l1 f1
  have f2 := congrArg S.winv f1
  rw [S.winv_winv, S.winv_append, ℓ.rev_sg, S.winv_winv, Int.neg_neg] at f2
  exact ⟨by lomega, f2⟩

/-- Two marks of the line read forwards on one preferred path: the path
follows the line from the first to the second. -/
theorem one_stretch {a : G} {q₁ q₂ : Int} {P₁ T₁ P₂ T₂ : List A}
    (hw : O.Pref (P₁ ++ wpow ℓ.V O.d ++ T₁))
    (h12 : P₁ ++ wpow ℓ.V O.d ++ T₁ = P₂ ++ wpow ℓ.V O.d ++ T₂)
    (hq1 : ℓ.Phase q₁) (hq2 : ℓ.Phase q₂)
    (h1 : ℓ.vtx q₁ * (S.ev P₁)⁻¹ = a) (h2 : ℓ.vtx q₂ * (S.ev P₂)⁻¹ = a)
    (hle : P₁.length ≤ P₂.length) :
    q₁ ≤ q₂ ∧ P₂ = P₁ ++ sg ℓ.lab q₁ q₂ := by
  obtain ⟨e', R', ra⟩ := ℓ.rev.exists_ray a
  obtain ⟨l1, f1⟩ := ra.before_mark hw hq1 h1
  have hw2 : O.Pref (P₂ ++ wpow ℓ.V O.d ++ T₂) := by
    rw [← h12]
    exact hw
  obtain ⟨l2, f2⟩ := ra.before_mark hw2 hq2 h2
  have n1 := length_sg ℓ.lab l1
  have n2 := length_sg ℓ.lab l2
  have hlen : q₁ ≤ q₂ := by
    rw [f1, f2] at hle
    simp only [List.length_append] at hle
    lomega
  refine ⟨hlen, ?_⟩
  rw [f2, f1, sg_split ℓ.lab l1 hlen, List.append_assoc]

/-- A preferred path does not read marks of one line in both directions. -/
theorem no_opposite {a : G} {q₁ q₂ : Int} {P₁ T₁ P₂ T₂ : List A}
    (hw : O.Pref (P₁ ++ wpow ℓ.V O.d ++ T₁))
    (h12 : P₁ ++ wpow ℓ.V O.d ++ T₁ = P₂ ++ wpow (S.winv ℓ.V) O.d ++ T₂)
    (hq1 : ℓ.Phase q₁) (hq2 : ℓ.Phase q₂)
    (h1 : ℓ.vtx q₁ * (S.ev P₁)⁻¹ = a) (h2 : ℓ.vtx q₂ * (S.ev P₂)⁻¹ = a) : False := by
  have hq2' : ℓ.Phase (q₂ - O.d * ℓ.p) := by
    have := hq2.add (-O.d)
    have e0 : q₂ + -O.d * (ℓ.p : Int) = q₂ - O.d * ℓ.p := by rw [Int.neg_mul]; omega
    rw [e0] at this
    exact this
  have s2 : sg ℓ.lab (q₂ - O.d * ℓ.p) q₂ = wpow ℓ.V O.d := ℓ.sg_phase hq2' O.d (by lomega)
  have m1 := ℓ.vtx_sg (by lomega : q₁ ≤ q₁ + O.d * (ℓ.p : Int))
  rw [ℓ.sg_mark hq1] at m1
  have m2 := ℓ.vtx_sg (by lomega : q₂ - O.d * (ℓ.p : Int) ≤ q₂)
  rw [s2] at m2
  have v1 : ℓ.vtx q₁ = a * S.ev P₁ := by
    rw [← h1]
    group
  have v2 : ℓ.vtx q₂ = a * S.ev P₂ := by
    rw [← h2]
    group
  have v3 : ℓ.vtx (q₂ - O.d * ℓ.p) = ℓ.vtx q₂ * (S.ev (wpow ℓ.V O.d))⁻¹ := by
    rw [m2]
    group
  have hev := congrArg S.ev h12
  simp only [S.ev_append] at hev
  rw [← S.winv_wpow, S.ev_winv] at hev
  obtain ⟨b, hb⟩ : ∃ b, b = ℓ.vtx (q₁ + O.d * ℓ.p) * S.ev T₁ := ⟨_, rfl⟩
  have hb2 : ℓ.vtx (q₂ - O.d * ℓ.p) * S.ev T₂ = b := by
    rw [hb, m1, v3, v2, v1]
    simp only [mul_assoc] at hev ⊢
    rw [hev]
  obtain ⟨ea, Ra, ra⟩ := ℓ.exists_ray a
  obtain ⟨e'a, R'a, ra'⟩ := ℓ.rev.exists_ray a
  obtain ⟨eb, Rb, rb⟩ := ℓ.exists_ray b
  obtain ⟨e'b, R'b, rb'⟩ := ℓ.rev.exists_ray b
  obtain ⟨l1, _⟩ := ra'.before_mark hw hq1 h1
  obtain ⟨l2, _⟩ := rb.of_mark hw hq1 hb.symm
  have hw2 : O.Pref (S.winv T₂ ++ wpow ℓ.V O.d ++ S.winv P₂) := by
    have := hw.inv
    rw [h12, S.winv_append, S.winv_append, S.winv_wpow, S.winv_winv,
      ← List.append_assoc] at this
    exact this
  have h3 : ℓ.vtx (q₂ - O.d * ℓ.p + O.d * ℓ.p) * S.ev (S.winv P₂) = a := by
    have e0 : q₂ - O.d * (ℓ.p : Int) + O.d * ℓ.p = q₂ := by lomega
    rw [e0, S.ev_winv]
    exact h2
  have h4 : ℓ.vtx (q₂ - O.d * ℓ.p) * (S.ev (S.winv T₂))⁻¹ = b := by
    rw [S.ev_winv, inv_inv]
    exact hb2
  obtain ⟨l3, _⟩ := ra.of_mark hw2 hq2' h3
  obtain ⟨l4, _⟩ := rb'.before_mark hw2 hq2' h4
  by_cases hc : q₁ + O.d * ℓ.p ≤ ea
  · exact ra.no_overlap ra' hq1 l1 hc
  · exact rb.no_overlap rb' hq2' l4 (by lomega)

end Line

end Paths
