import Burnside381.Odd.Frame.Burnside.Clock.LowerArm

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}

namespace Scene
open Clock
variable {lX : C.line X} {lY : C.line Y}

/-- A raw difference of `e + d` laps gives a full visible mark of X.
The departure from Y then agrees with the one toward the positive end of X. -/
theorem forward_same (lX : C.line X) (lY : C.line Y) (ne : X ≠ Y)

    (dk : Dep (C.ln X) (C.ln Y).back k) (ds : Dep (C.ln X) s e)
    (dt : Dep (C.ln Y) s f) (dh : Dep (C.ln Y) (C.ln X).rev.back h)
    (gap : 200 * (O.e * (C.ln X).p) + 200 * (O.d * (C.ln X).p) + (C.ln X).p ≤ (C.ln X).kap 200 e - (C.ln X).kap 200 k) :
    f = h := by
  obtain ⟨q, hq, lo, hi⟩ := (C.ln X).laps_of_cost (lo := k) (hi := e) (d := 200) (k := O.e + O.d)
    (by omega) (by rw [Int.add_mul, Int.mul_left_comm, Int.mul_left_comm (O.d : Int)]; omega)
  rw [Int.add_mul] at hi
  obtain ⟨j₀, u⟩ := ds
  have seen : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → Line.Shows (C.ln Y).back (C.ln X)
      (q + O.e * (C.ln X).p) O.d (s j) := by
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨D, a⟩ := u j hj
    exact Line.shows_fwd (C.deep X lX) dk a hq lo (by omega)
  let m : C.Dir Y := ⟨C.ln X, X, lX, ne, .inl rfl⟩
  obtain ⟨hs, hh⟩ := (m.run lY).of_shows (s := s) (Nat.le_refl O.d) seen
  have hc := (m.run lY).off dh (fun k q hq hr =>
    R.no_mark_on m.cur (C.cur Y lY) (m.differ lY).symm.1 hq hr.symm)
  have mq : (m.run lY).q ≤ q + O.e * (C.ln X).p := (C.ln X).up_le_phase (hq.add O.e) hs
  exact hh.symm.dep dh dt (by unfold Line.Run.at at hc ⊢; omega)

/-- The two ends of a line leave less than `e + d + 1` laps apart. -/
theorem clock_spread (lX : C.line X) (n : C.Dir X) :
    (C.ln X).kap 200 ((tree lX).D n.e) <
      (C.ln X).kap 200 ((tree lX).D n.rev.e) + (200 * (O.e * (C.ln X).p) + 200 * (O.d * (C.ln X).p) + (C.ln X).p) := by
  have lim := ends_tight lX 200 (by omega) n
  rw [Int.add_mul, Int.mul_left_comm, Int.mul_left_comm (O.d : Int)] at lim
  omega

end Scene
end Paths
