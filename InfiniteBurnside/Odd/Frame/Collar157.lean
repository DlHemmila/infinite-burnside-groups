import InfiniteBurnside.Odd.Frame.Burnside.Clock.LowerArm

set_option autoImplicit false

/-!
# Where lap `e` must split

A large miss forces cuts in actual preferred triangles, with the two
destinations held fixed while the start recedes along the periodic line.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line

variable {ℓ m : Line O} {a b : G} {u v q : Int} {B D : List A} {k : Nat}

def nextPhase (ℓ : Line O) (t : Int) := ℓ.up t * (ℓ.p : Int)

/-- The side from a to b contains this block at this vertex of ℓ. -/
def Block (ℓ : Line O) (a b : G) (q : Int) (k : Nat) : Prop :=
  ∃ P T, O.pref (a⁻¹ * b) = P ++ wpow ℓ.V k ++ T ∧
    ℓ.vtx (q + k * ℓ.p) * S.ev T = b

theorem Block.flip (h : ℓ.Block a b q k) (hq : ℓ.Phase q) :
    ℓ.rev.Block b a (-(q + k * ℓ.p)) k := by
  obtain ⟨P, T, w, v⟩ := h
  refine ⟨S.winv T, S.winv P, ?_, ?_⟩
  · rw [show b⁻¹ * a = (a⁻¹ * b)⁻¹ by group, O.pref_inv, w, S.winv_append,
      S.winv_append, ℓ.rev_V, S.winv_wpow, List.append_assoc]
  · have hq' : q ≤ q + (k : Int) * ℓ.p := by
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ k) (by omega : (0 : Int) ≤ ℓ.p)
      omega
    rw [ℓ.vtx_sg hq', ℓ.sg_phase hq k rfl] at v
    have e := O.ev_pref (a⁻¹ * b)
    rw [w, S.ev_append, S.ev_append, ← v] at e
    have h1 : S.ev P = a⁻¹ * ℓ.vtx q := by
      rw [← mul_assoc, ← mul_assoc] at e
      exact mul_right_cancel (mul_right_cancel e)
    rw [ℓ.rev_vtx, ℓ.rev_p, show -(-(q + (k : Int) * ℓ.p) + (k : Int) * ℓ.p) = q by omega,
      S.ev_winv, h1]
    group

/-- The other sides miss the first letter at q and the start of lap `e`,
but share its last letter. The same tail works at every left depth. -/
def Cut (ℓ : Line O) (a b : G) (q : Int) (k : Nat) : Prop :=
  ℓ.Phase q ∧ ∃ T,
    (¬ ∃ L, O.pref (a⁻¹ * b) = L ++ (wpow ℓ.V (k+1) ++ T)) ∧
    (∃ L, O.pref (a⁻¹ * b) = L ++ ℓ.lab (-1) :: (wpow ℓ.V k ++ T)) ∧
    ∀ r : Nat, ∃ i ≥ r, ℓ.pos i ≤ q - r * ℓ.p ∧
      let P := ℓ.W ++ sg ℓ.lab (ℓ.pos i) (q - r * ℓ.p)
      ℓ.far i b = (P ++ wpow ℓ.V r) ++ wpow ℓ.V (O.e - 1) ++ (wpow ℓ.V (k+1) ++ T) ∧
      ¬ ∃ R, ℓ.far i a = (P ++ wpow ℓ.V r) ++ ℓ.lab 0 :: R

/-- The only way to miss the block beginning after `e - 1` laps. -/
theorem cut_of_miss (deep : Deep O.pref O.d ℓ.V)
    (ha : ℓ.IsRay a u D) (hb : ℓ.IsRay b v B) (hq : ℓ.Phase q)
    (lo : u ≤ q) (hi : q + O.e * ℓ.p + k * ℓ.p ≤ v)
    (miss : ¬ ℓ.Block a b (q + O.e * ℓ.p - ℓ.p) (k+1)) : ℓ.Cut a b q k := by
  have e2 := O.two_le ℓ.p
  have h6 := O.d_mul (ℓ.p : Int)
  have hd : ((O.d * ℓ.p : Nat) : Int) = O.d * ℓ.p := Int.natCast_mul _ _
  have nn : (0 : Int) ≤ k * ℓ.p := Int.mul_nonneg (by omega) (by omega)
  let z := q + O.e * (ℓ.p : Int) + k * ℓ.p
  have stop : q + O.e * (ℓ.p : Int) - ℓ.p + ((↑(k+1) : Int) * ℓ.p) = z := by
    unfold z
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega
  have s5 : sg ℓ.lab (q + O.e * ℓ.p - ℓ.p) v =
      wpow ℓ.V (k+1) ++ sg ℓ.lab z v := by
    rw [sg_split ℓ.lab (show q + O.e * (ℓ.p : Int) - ℓ.p ≤ z by unfold z; omega) hi,
      ℓ.sg_phase hq.pred (k+1) stop.symm]
  refine ⟨hq, sg ℓ.lab z v ++ B, ?_, ?_, ?_⟩
  · rintro ⟨L, w⟩
    apply miss
    refine ⟨L, sg ℓ.lab z v ++ B, by rw [w, List.append_assoc], ?_⟩
    rw [stop, S.ev_append, ← mul_assoc, ← ℓ.vtx_sg hi]
    exact hb.ev
  · obtain ⟨L, w⟩ := ha.ahead hb deep hq lo (by omega)
    rw [sg_split ℓ.lab (by omega : q + O.e * (ℓ.p : Int) ≤ q + O.e * ℓ.p + k * ℓ.p) hi,
      ℓ.sg_phase (hq.add O.e) k rfl, List.append_assoc (wpow ℓ.V k)] at w
    exact ⟨L, w⟩
  · intro r
    let t := q - (r : Int) * ℓ.p
    have pre : ℓ.Phase t := by
      simpa only [Int.neg_mul, Int.sub_eq_add_neg] using hq.add (-(r : Int))
    have tq : t ≤ q := by
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ r) (by omega : (0 : Int) ≤ ℓ.p)
      unfold t; omega
    obtain ⟨i, h, ⟨la, fa⟩, _, fb⟩ := ha.at₂ hb ((-t).toNat + r)
    have li : ℓ.pos i ≤ t := by have := ℓ.pos_le i; omega
    let P := ℓ.W ++ sg ℓ.lab (ℓ.pos i) t
    have eq : ℓ.W ++ sg ℓ.lab (ℓ.pos i) q = P ++ wpow ℓ.V r := by
      rw [sg_split ℓ.lab li tq, ℓ.sg_phase pre r (by unfold t; omega), ← List.append_assoc]
    refine ⟨i, by omega, li, ?_, ?_⟩
    · rw [fb, sg_split ℓ.lab (by omega : ℓ.pos i ≤ q) (by omega : q ≤ v),
        sg_split ℓ.lab (by omega : q ≤ q + O.e * (ℓ.p : Int) - ℓ.p) (by omega : q + O.e * (ℓ.p : Int) - ℓ.p ≤ v),
        ℓ.sg_phase (hi := q + O.e * ℓ.p - ℓ.p) hq (O.e - 1) (by rw [O.e_pred]; omega), s5, ← eq]
      simp only [List.append_assoc]
    · rintro ⟨R, w⟩
      rw [← eq] at w
      exact ha.not_past hq la fa lo ℓ.V_cons w

end Line

namespace Line
variable {ℓ m : Line O} {q v : Int} {B : List A}

/-- In a traversal of m, a block of ℓ followed by at least the final
collar of m would actually lie on m, once the start is far enough back. -/
theorem no_block_across (hq : ℓ.Phase q) (avoid : ∀ c, ¬ Runs m ℓ c q (O.d * ℓ.p))
    {j : Nat} (hb : ℓ.IsRay (m.rev.back j) v B) (tail : m.Z.length ≤ B.length) :
    ∃ i₀, ∀ i ≥ i₀, ¬ ℓ.Block (m.back i) (m.rev.back j) q O.d := by
  let T := sg ℓ.lab (q + O.d * ℓ.p) v ++ B
  refine ⟨O.d + (wpow ℓ.V O.d).length + T.length, ?_⟩
  rintro i hi ⟨P, U, w, t⟩
  have pref := O.pref_pref ((m.back i)⁻¹ * m.rev.back j)
  rw [w] at pref
  have u : U = T := (hb.of_mark pref hq t).2
  subst U
  have big : m.Z.length ≤ T.length := by unfold T; rw [List.length_append]; omega
  have bound : i ≤ (wpow m.V (i+j)).length := by
    rw [length_wpow, m.length_V]
    exact Nat.le_trans (by omega : i ≤ i+j) (Nat.le_mul_of_pos_right _ m.p_pos)
  have eq := (m.far_cross (show O.d ≤ i + j by omega)).symm.trans w
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  rw [← m.sg_phase (m.phase_pos i) (i+j) (m.pos_neg_add i j)] at eq
  obtain ⟨c, run⟩ := mark_on hq (mark_source hq w t) (by omega : m.W.length ≤ P.length)
    (by have := m.pos_le i; have := m.pos_le j; omega : m.pos i ≤ -m.pos j) eq (by
      rw [m.sg_phase (m.phase_pos i) (i+j) (m.pos_neg_add i j)]
      simp only [List.length_append]; omega)
  exact avoid c run

end Line

end Paths
