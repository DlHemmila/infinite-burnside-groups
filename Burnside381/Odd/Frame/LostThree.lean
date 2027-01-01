import Burnside381.Odd.Frame.MeetArms
import Burnside381.Odd.Frame.BaseTile
import Burnside381.Odd.Frame.GateBound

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

def Keep3 (pref : G → List A) (V : List A) : Prop :=
  ∀ (g h : G) (P D : List A) (m : Nat), pref (g * h) = P ++ wpow V m ++ D →
    P ++ V <+: pref g → V ++ D <:+ pref h → ∀ i j : Nat, m = i + 3 + j →
    (∃ x U T, V = x :: U ∧ pref g = P ++ wpow V i ++ x :: T) ∨
    (∃ U y T, V = U ++ [y] ∧ pref h = T ++ y :: (wpow V j ++ D))

/-- The rule for all laps which occur as a mark (`O.d` times in a row) in some preferred word. Each line has such a lap, and for
the other ones nothing is claimed. -/
def Lost3 (O : Old S) : Prop := ∀ V, O.Lap V → (∃ P T, O.Pref (P ++ wpow V O.d ++ T)) → Keep3 O.pref V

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

theorem Lost3.narrow (h : Lost3 O) : Narrow O := by
  constructor
  intro ℓ s e r de dr
  obtain ⟨i, a⟩ := de
  obtain ⟨j, b⟩ := dr
  obtain ⟨_, u⟩ := a (i + j) (by omega)
  obtain ⟨_, v⟩ := b (i + j) (by omega)
  rw [Line.width_le]
  exact Int.le_of_lt (h.three u v (ℓ.phase_up e) (ℓ.up_spec e).1)

end Paths.Scene.Measure
