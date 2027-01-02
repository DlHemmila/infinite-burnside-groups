import InfiniteBurnside.Odd.ThreeLaps.NoThird
import InfiniteBurnside.Odd.Long.LongB3
import InfiniteBurnside.Odd.Step.EndArms
import InfiniteBurnside.Odd.Step.LastCount

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# Long runs, E: numbers on a copy, and what two neighboring copies see of each other

`Faced f`: the line of the run `f` is read from the end toward `b`. Then `f.zero` is the phase, in laps, of the boundary of the run toward `b`, and `zero + k` the one toward `a`.

* `Faced.high`, `Faced.low` (G3, maximal run): `raw a ≤ zero + k + 1` and `zero - 3 ≤ raw b`.
* `one_lap_exit`: two points which keep a run and one lap of a later line with at least the same period leave the run at the same place.
* `sight_next`, `price_back` (E4a), `price_next` (E4c): sights and prices between two neighboring copies.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {a b c : Point C} {x y y' : G} {X Y Z : Observer C} {k : Nat} {f g : Mounted C (C.pt a.1) (C.pt b.1)}

def Faced {x y : G} (f : Mounted C x y) : Prop := f.B.L.rev = C.ln f.X.1

/-- The phase of the boundary of the run toward `b`, in laps. -/
noncomputable def Mounted.zero {x y : G} (f : Mounted C x y) : Int := (C.ln f.X.1).up f.B.flip.q

theorem Line.up_phase (L : Line O) {q : Int} (h : L.Phase q) : L.up q * L.p = q := by
  have h1 := (L.up_spec q).1
  have h2 := L.up_le_phase h (Int.le_refl q)
  omega

namespace Faced

theorem line {f : Mounted C x y} (F : Faced f) : f.B.flip.L = C.ln f.X.1 := F

theorem p_eq {f : Mounted C x y} (F : Faced f) : f.B.L.p = (C.ln f.X.1).p := by rw [← F, Line.rev_p]

theorem zero_mul {f : Mounted C x y} (F : Faced f) : f.zero * (C.ln f.X.1).p = f.B.flip.q := by
  refine Line.up_phase _ ?_
  rw [← F]; exact f.B.flip.phase

theorem back {f : Mounted C x y} (F : Faced f) : (C.ln f.X.1).back = f.B.L.rev.back := by rw [← F]

/-- The whole run is seen from `a` toward the end from which the line is read. -/
theorem home {f : Mounted C x y} (F : Faced f) (size : O.d ≤ f.B.k) : f.B.opens (C.ln f.X.1).back f.B.k := by
  rw [F.back]; exact f.B.home size

theorem ray_a (F : Faced f) : ∃ U, f.B.flip.L.IsRay (C.pt a.1) (atPoint f.X a) U := by
  obtain ⟨_, h⟩ := point_dep f.X a
  obtain ⟨U, h⟩ := h _ (Nat.le_refl _)
  exact ⟨U, by rw [F.line]; exact h⟩

theorem high (F : Faced f) (size : O.d ≤ f.B.k) (cap : f.B.bounded (f.B.k + 1)) : raw f.X a ≤ f.zero + f.B.k + 1 := by
  obtain ⟨U, ray⟩ := F.ray_a
  have z := F.zero_mul
  have pe : f.B.flip.L.p = (C.ln f.X.1).p := by rw [F.line]
  show (C.ln f.X.1).up (atPoint f.X a) ≤ _
  apply Line.up_iff.mpr
  apply Int.le_of_not_gt
  intro out
  rw [Int.add_mul, Int.add_mul, Int.one_mul] at out
  exact cap.flip 0 1 (by show 0 + f.B.k + 1 = _; omega) ⟨f.B.flip.P, by simp [wpow]⟩
    (f.B.flip.extend (i := 1) size ray (by rw [pe]; show f.B.flip.q + (f.B.k : Int) * _ + _ ≤ _; omega))

theorem low [Narrow O] (F : Faced f) (size : O.d ≤ f.B.k) (cap : f.B.bounded (f.B.k + 1)) : f.zero - 3 ≤ raw f.X b := by
  obtain ⟨r, U, ray⟩ := (C.ln f.X.1).rev.exists_ray (C.pt b.1)
  have w := Narrow.three _ _ _ _ (point_dep f.X b) (⟨0, fun _ _ => ⟨U, ray⟩⟩ : Dep (C.ln f.X.1).rev (fun _ => C.pt b.1) r)
  have z := F.zero_mul
  have pe : f.B.flip.L.p = (C.ln f.X.1).p := by rw [F.line]
  have p0 := (C.ln f.X.1).p_pos
  have far : f.B.flip.q - (C.ln f.X.1).p < -r := by
    apply Int.lt_of_not_ge
    intro le
    exact cap.flip 1 0 (by show 1 + f.B.k + 0 = _; omega)
      (f.B.flip.extendL (i := 1) size (by rw [F.line]; exact ray) (by rw [pe]; omega)) ⟨f.B.flip.T, by simp [wpow]⟩
  have up : f.zero ≤ (C.ln f.X.1).up (-r) := by
    apply Int.le_of_not_gt
    intro lt
    have h := Line.up_iff.mp (show (C.ln f.X.1).up (-r) ≤ f.zero - 1 by omega)
    rw [Int.sub_mul, Int.one_mul] at h
    omega
  unfold Line.width at w
  show f.zero - 3 ≤ (C.ln f.X.1).up (atPoint f.X b)
  omega

/-- The departures of the base on a maximal run of `k` laps are at most `k + 4` apart. -/
theorem spread [Narrow O] (F : Faced f) (size : O.d ≤ f.B.k) (cap : f.B.bounded (f.B.k + 1)) : raw f.X a - raw f.X b ≤ f.B.k + 4 := by
  have := F.high size cap
  have := F.low size cap
  omega

theorem order (F : Faced f) (size : O.d ≤ f.B.k) : raw f.X b + ((f.B.k : Int) - O.d) ≤ raw f.X a :=
  (Paths.Scene.Measure.ordered (X := f.X) size f.B.str).2 (by rw [← F, Line.rev_rev])

/-- A long run fixes the order of the prices, too. -/
theorem prices [Ungapped O] [Narrow O] (K : Policy C) (F : Faced f) (size : 2 * O.d + 4 ≤ f.B.k) : K.lap f.X.1 b.1 < K.lap f.X.1 a.1 := by
  have h := F.order (by omega)
  have ha := point_cost10 K f.X a
  have hb := point_cost10 K f.X b
  omega

end Faced

/-- **One lap of a later line with at least the same period is enough:** two points which keep the run `f` and one lap of `g` leave `f` at the same place. -/
theorem one_lap_exit {f g : Mounted C x y} (ne : f.X ≠ g.X) (fk : O.d ≤ f.B.k) (gk : 1 ≤ g.B.k) (le : f.B.en ≤ g.B.st) (per : f.B.L.p ≤ g.B.L.p)
    (op : g.B.front 1 y') {e e' : Int} {U U' : List A} (h : f.B.L.IsRay y e U) (h' : f.B.L.IsRay y' e' U') : e = e' := by
  let E := g.B.P ++ wpow g.B.L.V 1
  have Eb : E <+: O.pref (x⁻¹ * y) := g.B.less gk g.B.front_base
  have lenE : E.length = g.B.st + 1 * g.B.L.V.length := by rw [List.length_append, length_wpow]; rfl
  have lap0 := g.B.V_pos
  obtain ⟨f', e1, e2, e3, e4⟩ := f.B.carry Eb op (by omega)
  obtain ⟨lo, tl⟩ := f.B.tail_path fk h
  obtain ⟨lo', tl'⟩ := f'.tail_path (by omega) (by rw [e1]; exact h')
  rw [e1, e2, e3] at lo' tl'
  let Q := f.B.q + f.B.k * f.B.L.p
  have w : O.pref (x⁻¹ * y) = (f.B.P ++ wpow f.B.L.V f.B.k) ++ sg f.B.L.lab Q e ++ U := by
    rw [f.B.word, tl]; simp only [List.append_assoc]; rfl
  have w' : O.pref (x⁻¹ * y') = (f.B.P ++ wpow f.B.L.V f.B.k) ++ sg f.B.L.lab Q e' ++ U' := by
    rw [f'.word, tl', e1, e3, e4]; simp only [List.append_assoc]; rfl
  -- the line alone does not reach the end of the lap
  have claim : ∀ {r : Int} {U₀ : List A} {z : G}, Q ≤ r → E <+: O.pref (x⁻¹ * z) →
      O.pref (x⁻¹ * z) = (f.B.P ++ wpow f.B.L.V f.B.k) ++ sg f.B.L.lab Q r ++ U₀ →
      ¬ E.length ≤ ((f.B.P ++ wpow f.B.L.V f.B.k) ++ sg f.B.L.lab Q r).length := by
    intro r U₀ z lo Ez wz long
    obtain ⟨T, hT⟩ := before_take Ez (⟨U₀, wz.symm⟩ : (f.B.P ++ wpow f.B.L.V f.B.k) ++ sg f.B.L.lab Q r <+: O.pref (x⁻¹ * z)) long
    obtain ⟨_, w₀⟩ := (f.B.str.mono fk).word
    obtain ⟨n, ends⟩ := Line.to_end f.B.phase w₀ f.B.src f.B.k
    refine Mounted.no_open_lap (f := g) (g := f) ne.symm fk (by unfold Tile.en Tile.st at *; omega) per ⟨n + r.toNat, fun j hj => ?_⟩
    obtain ⟨m, m1, _, ph, word⟩ := ends j (by omega)
    have pj := f.B.L.pos_le j
    have split : wpow f.B.L.V m = wpow f.B.L.V f.B.k ++ (sg f.B.L.lab Q r ++ sg f.B.L.lab r (-(f.B.L.pos j))) := by
      rw [← sg_split _ lo (by omega)]
      have a1 := f.B.L.sg_phase f.B.phase m ph
      have a2 := f.B.L.sg_phase f.B.phase f.B.k (hi := Q) rfl
      rw [← a1, ← a2, ← sg_split _ (by have := Int.mul_nonneg (Int.natCast_nonneg f.B.k) (Int.natCast_nonneg f.B.L.p); show f.B.q ≤ f.B.q + _; omega) (by omega)]
    refine ⟨T ++ (sg f.B.L.lab r (-(f.B.L.pos j)) ++ f.B.L.Z), ?_⟩
    show E ++ _ = _
    rw [word, split, ← List.append_assoc E, hT]
    simp only [List.append_assoc]
  apply Classical.byContradiction
  intro dif
  obtain ⟨T, hT⟩ := Eb
  obtain ⟨T', hT'⟩ := op
  rcases Int.lt_or_gt_of_ne dif with lt | lt
  · exact claim lo ⟨T, hT⟩ w (stop_len (w.symm.trans hT.symm) (w'.symm.trans hT'.symm) h.stop lo lt)
  · exact claim lo' ⟨T', hT'⟩ w' (stop_len (w'.symm.trans hT'.symm) (w.symm.trans hT.symm) h'.stop lo' lt)

/-- The same for the departures, if both lines are read from `b`: a point which keeps `g` and the last lap of `f` from `b` leaves `g` where `a` does. -/
theorem raw_of_last (Fg : Faced g) (ne : f.X ≠ g.X) (fk : 1 ≤ f.B.k) (gk : O.d ≤ g.B.k) (before : f.B.Before g.B) (per : g.B.L.p ≤ f.B.L.p)
    (op : f.B.rear 1 (C.pt c.1)) : raw g.X c = raw g.X a := by
  have le := before.flip.order97
  obtain ⟨_, hc⟩ := point_dep g.X c
  obtain ⟨_, ha⟩ := point_dep g.X a
  obtain ⟨U, hc⟩ := hc _ (Nat.le_refl _)
  obtain ⟨U', ha⟩ := ha _ (Nat.le_refl _)
  have e := one_lap_exit (f := g.flip) (g := f.flip) (y' := C.pt c.1) ne.symm gk fk le (by show g.B.L.rev.p ≤ f.B.L.rev.p; rwa [Line.rev_p, Line.rev_p])
    ((f.B.flip_front).mpr op) (by rw [show g.flip.B.L = C.ln g.X.1 from Fg]; exact ha) (by rw [show g.flip.B.L = C.ln g.X.1 from Fg]; exact hc)
  show (C.ln g.X.1).up _ = (C.ln g.X.1).up _
  rw [e]

/-- Two consecutive runs with the same number of laps and the same period, both read from the end toward `b`. -/
structure Pair (k : Nat) (f g : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  size : 25 ≤ k
  first : f.B.k = k
  second : g.B.k = k
  apart : f.X ≠ g.X
  per : f.B.L.p = g.B.L.p
  before : f.B.Before g.B
  faceF : Faced f
  faceG : Faced g
  capF : f.B.bounded (f.B.k + 1)
  capG : g.B.bounded (g.B.k + 1)

namespace Pair
variable {K : Policy C} {h : Int} (H : Range97 K h) (P : Pair k f g)
include H P

/-- From the deciding end of `f` at least `k - 5` laps of `g` are seen toward `b`. -/
theorem look : g.B.closes (C.ln f.X.1).back (k - 5) := by
  have := P.size
  have := P.first
  have := P.second
  have h := Mounted.sees_after5 (f := f) (g := g) H.fr H.six P.apart (by omega) (by omega) P.before.starts97 (Nat.le_of_eq P.per) (.inl rfl)
  rwa [P.second] at h

/-- `D_f(g) = D_f(b)`. -/
theorem sight_next : sight f.X g.X = raw f.X b := by
  have := P.size
  have := P.second
  have := H.six
  exact g.B.sightLock g.way P.apart.symm P.apart (P.look H) (P.faceG.home (by omega)) (Nat.le_refl _) (by omega) (by omega)

/-- `P_g(f) = p_g(a)`. -/
theorem price_back [Ungapped O] : K.lap g.X.1 f.X.1 = K.lap g.X.1 a.1 := by
  have := P.size
  have := P.first
  have := P.second
  have := H.six
  have := H.top
  exact f.B.flip.charge K (by omega) f.way.rev P.apart ((f.B.closes_flip _).mpr (P.before.front (P.faceG.home (by omega))))
    (f.B.flip_front.mpr f.B.rear_base) (Nat.le_refl _) (Nat.le_refl _) (by show f.B.k + K.top ≤ f.B.k + f.B.k; omega)

/-- `P_f(g) = p_f(b)`, for 30 laps or more. -/
theorem price_next [Ungapped O] (big : 30 ≤ k) : K.lap f.X.1 g.X.1 = K.lap f.X.1 b.1 := by
  have := P.size
  have := P.second
  have := H.six
  have := H.top
  exact g.B.charge K (by omega) g.way P.apart.symm (P.look H) g.B.front_base (Nat.le_refl _) (by omega) (by omega)

end Pair
end Paths.Scene.Measure
