import Burnside381.Odd.Frame.RootFarEnd
import Burnside381.Odd.Frame.Burnside.Reading.Lines

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-!
# Two conditions of `NoClock.Five` on the real paths

`free_of`: the hidden part behind the departure has no mark.
`ClockSight.seen`: a run that starts behind the second lap is visible one lap earlier.
-/

namespace NoClock
open Clock (Tree)
variable {N Z : Type} {T : Tree N Z} {w : N → Int} {z u : Z} {B E o v : Int} {h : N → N}

end NoClock

namespace Paths.Scene

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {w : Int → A} {v : Nat}
  {hX : C.line X} {z : C.Dest X} {o β : Int} {g : G}

/-- The part hidden after the departure has no mark. -/
theorem free_of (br : CleanBranch hX z v o β) (hβ : β ≤ 2 * v) : o + β = o ∨
    ∀ n, (tree hX).D z < (tree hX).cut n (tree hX).d →
      (tree hX).agree z ((tree hX).e n) ((tree hX).cut n (2 * (tree hX).d)) →
      o + β < (tree hX).cut n (2 * (tree hX).d) := by
  rcases br with e | ⟨z', D, K, ray, ⟨fr, _⟩, len, ag⟩
  · left; omega
  right
  intro n h1 h2
  apply Int.not_le.mp
  intro le
  have hd := O.d_pos
  have pp := n.1.p_pos
  have hq := (n.run hX).q_ge
  have em : ((O.d * n.1.p : Nat) : Int) = (O.d : Int) * n.1.p := Int.natCast_mul _ _
  have dp : (0 : Int) < O.d * n.1.p := by
    rw [← em]; exact Int.ofNat_lt.mpr (Nat.mul_pos hd pp)
  have c1 : (tree hX).cut n (tree hX).d = (n.run hX).at ((n.run hX).q + O.d * n.1.p) := by
    show (n.run hX).at (n.run hX).q + (O.d : Int) * n.1.p = _
    unfold Line.Run.at; omega
  have c2 : (tree hX).cut n (2 * (tree hX).d) =
      (n.run hX).at ((n.run hX).q + O.d * n.1.p + O.d * n.1.p) := by
    show (n.run hX).at (n.run hX).q + (2 * (O.d : Int)) * n.1.p = _
    rw [Int.mul_assoc]
    unfold Line.Run.at; omega
  rw [c1] at h1
  rw [c2] at h2 le
  have h3 : Line.Agree (C.ln X) (fun _ => z') n.e.1
      ((n.run hX).at ((n.run hX).q + O.d * n.1.p + O.d * n.1.p)) :=
    (ag.symm.mono (by omega)).trans h2
  obtain ⟨j₀, r⟩ := (n.run hX).read (x := (n.run hX).q + O.d * n.1.p + O.d * n.1.p) (by omega) h3
    (Int.le_refl _)
  obtain ⟨i₀, r⟩ := r j₀ (Nat.le_refl _)
  obtain ⟨i₁, rr⟩ := ray.reads
  let i := i₀ + i₁ + (n.run hX).i₁
  obtain ⟨T', f⟩ := r i (by omega)
  obtain ⟨li, f'⟩ := rr i (by omega)
  have ph := (n.run hX).q_phase.add O.d
  have e1 : ((C.ln X).W ++ sg (C.ln X).lab ((C.ln X).pos i) ((tree hX).D z)) ++ (D ++ K) =
      ((n.run hX).U i ++ sg n.1.lab (n.run hX).s ((n.run hX).q + O.d * n.1.p)) ++
        (wpow n.1.V O.d ++ T') := by
    have f0 := f'.symm.trans f
    rw [sg_split n.1.lab (by omega : (n.run hX).s ≤ (n.run hX).q + O.d * n.1.p)
      (by omega : (n.run hX).q + O.d * n.1.p ≤ (n.run hX).q + O.d * n.1.p + O.d * n.1.p),
      n.1.sg_mark ph] at f0
    rw [f0]; simp only [List.append_assoc]
  have l1 := length_sg (C.ln X).lab li
  have l2 := (n.run hX).len_to (i := i) (by omega)
    (by omega : (n.run hX).s ≤ (n.run hX).q + O.d * n.1.p)
  have at2 : (n.run hX).at ((n.run hX).q + O.d * n.1.p + O.d * n.1.p) =
      (n.run hX).at ((n.run hX).q + O.d * n.1.p) + O.d * n.1.p := by unfold Line.Run.at; omega
  obtain ⟨M, hM, hM2⟩ := prefix_cut e1 (by rw [List.length_append]; omega)
  have l3 := congrArg List.length hM
  rw [List.length_append (as := (C.ln X).W ++ _), List.length_append (as := (C.ln X).W)] at l3
  have hM3 : (M ++ wpow n.1.V O.d) ++ T' = D ++ K := by
    rw [hM2]; simp only [List.append_assoc]
  obtain ⟨M', hM', _⟩ := prefix_cut hM3 (by
    rw [List.length_append, length_wpow, n.1.length_V]; omega)
  exact fr n.1.V (R.cur_lap _ n.cur) M M' hM'

/-- A run with `d + 2 e` laps that starts after two laps is visible one lap earlier. -/
theorem ClockSight.seen (V : ClockSight hX z w v o β g) (hid : Hid R w v β) (n : C.Dir X)
    (hs : o + 2 * (v : Int) < (n.run hX).σ)
    (h : Line.Agree (C.ln X) z.1 n.e.1 ((n.run hX).at ((n.run hX).q + (O.d + 2 * O.e : Nat) * n.1.p)))
    (hE : (n.run hX).at ((n.run hX).q + (O.d + 2 * O.e : Nat) * n.1.p) ≤ o + 5 * v) :
    o + β + v < (n.run hX).σ := by
  apply Int.not_le.mp
  intro le
  have b2 := V.hi
  have vp := V.late.v_pos
  have per := V.late.per
  have hq := (n.run hX).q_ge
  have pp := n.1.p_pos
  have dn := O.d_mul (n.1.p : Int)
  have en := O.e_two n.1.p
  have kp : ((O.d + 2 * O.e : Nat) : Int) * n.1.p = O.d * n.1.p + 2 * (O.e * n.1.p) := by
    rw [Int.natCast_add, Int.add_mul, Int.natCast_mul, Int.mul_assoc]; rfl
  have s0 : (n.run hX).σ ≤ (n.run hX).at (n.run hX).q := by unfold Line.Run.at; omega
  have a1 : (n.run hX).at (n.run hX).q ≤
      (n.run hX).at ((n.run hX).q + (O.d + 2 * O.e : Nat) * n.1.p) := by unfold Line.Run.at; omega
  have b := V.break_of n (by omega) (h.mono a1) (by omega)
  obtain ⟨_, r, _⟩ := V.read n (x := (n.run hX).q + (O.d + 2 * O.e : Nat) * n.1.p) (by omega) h hE
    (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = (n.run hX).at (n.run hX).q - o - 2 * v := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (n.run hX).σ - 1 - o - 2 * v := ⟨_, rfl⟩
  have back : ∀ x, w x = w (x + 2 * v) := fun x => (per.add_mul x 2).symm
  -- the letters of the run two laps earlier
  have all : ∀ x, c < x → x < y + (O.d * n.1.p + 2 * (O.e * n.1.p)) → w x = n.1.lab ((n.run hX).q - (y - x)) := by
    intro x h1 h2
    rw [back]
    by_cases hx : x < y
    · rw [b.hit (x + 2 * v) (by omega) (by omega)]
      congr 1; omega
    · have := r ((n.run hX).q - (y - x)) (by omega) (by omega)
        (by unfold Line.Run.at at *; omega)
      rw [this]
      congr 1
      unfold Line.Run.at at *; omega
  have bk : Break w n.1 (n.run hX).q y c := by
    refine ⟨by have := b.lt; omega, ?_, fun x h1 h2 => all x h1 (by omega)⟩
    rw [back]
    have := b.miss
    rwa [show (n.run hX).at (n.run hX).q - o - ((n.run hX).σ - 1 - o) = y - c by omega,
      show (n.run hX).σ - 1 - o = c + 2 * v by omega] at this
  have e14 : ((2 * O.d * n.1.p : Nat) : Int) = 2 * (O.d * n.1.p) := by rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]; rfl
  have hw : seg w y (2 * O.d * n.1.p) = wpow n.1.V (2 * O.d) := by
    rw [← Vis.seg_power n.1 (n.run hX).q_phase (2 * O.d)]
    apply seg_congr
    intro i hi
    rw [all (y + i) (by have := bk.lt; omega) (by omega)]
    congr 1; omega
  have lim := hid n.1 n.cur (n.run hX).q y c (n.run hX).q_phase bk (by omega)
    (by unfold Line.Run.at at *; omega) hw
  -- the break one lap later would be read inside the run
  apply bk.miss
  have p1 := all (c + v) (by omega) (by omega)
  have p2 := all (c + v + n.1.p) (by omega) (by omega)
  have p3 := all (c + n.1.p) (by omega) (by omega)
  have q1 : w (c + v) = w c := per c
  have q2 : w (c + v + n.1.p) = w (c + n.1.p) := by
    rw [show c + v + (n.1.p : Int) = c + n.1.p + v by omega]; exact per _
  have l1 := n.1.per ((n.run hX).q - (y - (c + v)))
  have l2 := n.1.per ((n.run hX).q - (y - c))
  rw [← q1, p1, ← l1, show (n.run hX).q - (y - (c + v)) + (n.1.p : Int) =
    (n.run hX).q - (y - (c + v + n.1.p)) by omega, ← p2, q2, p3,
    show (n.run hX).q - (y - (c + n.1.p)) = (n.run hX).q - (y - c) + n.1.p by omega, l2]

end Paths.Scene
