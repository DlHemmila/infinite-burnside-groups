import InfiniteBurnside.Odd.ThreeLaps.TowardB

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-!
# Long runs, E4: the case T is impossible

Three visible turns about the lines of `f₁, f₂, f₃`, with the actual ends `c, c'` of the middle one.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {a b u z c c' : Point C} {w : Int → A} {v k m i j : Nat} {s h : Int} {U P D : List A} {f₁ f₂ f₃ : Mounted C (C.pt a.1) (C.pt b.1)}
variable [Ungapped O] [Narrow O] {six : 6 ≤ O.d}

/-- **(E4)** The case T is impossible, for every run with at least 25 laps. -/
theorem Strip97.two_points (Q : Strip97 (Policy.safePolicy C six) h a b u z P w v D U k s m i j f₁ f₂ f₃)
    (T : (views111 (Policy.safePolicy C six)).Points h a b f₁.X f₂.X f₃.X c c')
    (su : (views111 (Policy.safePolicy C six)).Spent h b a f₁.X u) (sz : (views111 (Policy.safePolicy C six)).Spent h a b f₃.X z)
    (o₁ : dst ((Policy.safePolicy C six).lap f₁.X.1 a.1) ((Policy.safePolicy C six).lap f₁.X.1 b.1) ≤ h)
    (o₃ : dst ((Policy.safePolicy C six).lap f₃.X.1 b.1) ((Policy.safePolicy C six).lap f₃.X.1 a.1) ≤ h)
    (spin₁ : dst ((Policy.safePolicy C six).lap f₁.X.1 u.1) ((Policy.safePolicy C six).lap f₁.X.1 c.1) = 2 * h + 1)
    (spin₃ : dst ((Policy.safePolicy C six).lap f₃.X.1 c'.1) ((Policy.safePolicy C six).lap f₃.X.1 z.1) = 2 * h + 1) : False := by
  let K := Policy.safePolicy C six
  have H := Q.range
  have d := H.six
  have top : K.top = 25 := H.top
  have half := H.half
  have fit := H.fit
  have de : O.d = O.e + 1 := rfl
  obtain ⟨P12, P23⟩ := Q.pairs
  have size := P12.size
  have k1 := P12.first
  have k2 := P12.second
  have k3 := P23.second
  -- the cuts of `u` and `z`
  have out := T.outside fit su sz o₁ o₃ spin₁ spin₃
  have cu : ∃ n, C.Way f₁.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt u.1) := by
    have q : Reading.Beyond (h + 1 - 3 * (O.d + 3)) (raw f₁.X a) (raw f₁.X b) (raw f₁.X u) := out.1
    refine Beyond.end_of ?_
    unfold Reading.Beyond at *; omega
  have cz : ∃ n, C.Way f₃.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt z.1) := by
    have q : Reading.Beyond (h + 1 - 3 * (O.d + 3)) (raw f₃.X b) (raw f₃.X a) (raw f₃.X z) := out.2
    obtain ⟨n, way, e⟩ := Beyond.end_of (X := f₃.X) (a := b) (b := a) (t := z) (by unfold Reading.Beyond at *; omega)
    exact ⟨n, way, e.swap⟩
  have M := Q.missed cu cz
  -- the arm toward `b`
  have pr₁ : K.lap f₁.X.1 b.1 < K.lap f₁.X.1 a.1 := P12.faceF.prices K (by omega)
  have pr₂ : K.lap f₂.X.1 b.1 < K.lap f₂.X.1 a.1 := P12.faceG.prices K (by omega)
  have pr₃ : K.lap f₃.X.1 b.1 < K.lap f₃.X.1 a.1 := P23.faceG.prices K (by omega)
  have o₁ : dst (K.lap f₁.X.1 a.1) (K.lap f₁.X.1 b.1) ≤ h := o₁
  have o₃ : dst (K.lap f₃.X.1 b.1) (K.lap f₃.X.1 a.1) ≤ h := o₃
  have fin₁ : dst (K.lap f₁.X.1 b.1) (K.lap f₁.X.1 c.1) ≤ h ∧ h < dst (K.lap f₁.X.1 a.1) (K.lap f₁.X.1 c.1) ∧ K.lap f₁.X.1 c.1 ≠ K.lap f₁.X.1 b.1 :=
    ⟨T.left.near, T.left.far, T.left.price_far.2⟩
  have st₃ : dst (K.lap f₃.X.1 a.1) (K.lap f₃.X.1 c'.1) ≤ h ∧ h < dst (K.lap f₃.X.1 b.1) (K.lap f₃.X.1 c'.1) ∧ K.lap f₃.X.1 c'.1 ≠ K.lap f₃.X.1 a.1 :=
    ⟨T.right.near, T.right.far, T.right.price_far.2⟩
  have pb₃ : K.lap f₃.X.1 f₂.X.1 = K.lap f₃.X.1 a.1 := P23.price_back H
  have arm : dst (sight f₂.X f₃.X) (raw f₂.X c') ≤ 14 := M.arm14 Q.later H.fr H.loss d six Q.full P23.faceG (by
    show K.lap f₃.X.1 f₂.X.1 < K.lap f₃.X.1 c'.1
    unfold dst at st₃ o₃; omega)
  have L : (views111 K).Last h 14 a b f₁.X f₂.X f₃.X c c' := by
    have r₂ := P12.faceG.order (by omega)
    refine ⟨T, ?_, pr₂, P23.sight_next H, P12.price_back H, ?_⟩
    · show raw f₂.X b < raw f₂.X a; omega
    · show sight f₂.X f₃.X - raw f₂.X c' ≤ 14; unfold dst at arm; omega
  -- step 2
  have k38 : 38 ≤ k := by
    have q : 2 * h + 1 - ((K.top : Int) + 4 - 1) - (O.d + 3) - 4 - 14 ≤ (k : Int) := L.long fit (by
      show raw f₂.X a - raw f₂.X b ≤ (k : Int) + 4
      have := P12.faceG.spread (by omega) P12.capG
      omega)
    omega
  have e4d : h + 1 - (O.d + 3) - 14 ≤ raw f₂.X c - sight f₂.X f₁.X := L.beyond_sight fit
  -- steps 3 and 4
  have on : Follows f₁.X c (dirUp P12.apart.symm) 11 := Follows.up (k := 11) (by omega) P12.apart.symm (by omega)
  let V : C.Dir f₁.X.1 := ⟨f₂.B.L, f₂.X.1, f₂.X.2, distinct P12.apart.symm, f₂.way⟩
  have eV : V.rev = dirUp P12.apart.symm := Subtype.ext P12.faceG
  have rb : K.lap f₁.X.1 b.1 = raw f₁.X b := raw_b H P12 (by omega)
    (fun t t1 lo hi => M.between H.fr H.loss d Q.full Q.earlier t t1 lo hi) (V := V) rfl (by rw [eV]; exact on)
    (by show K.lap f₁.X.1 c.1 < K.lap f₁.X.1 b.1; unfold dst at fin₁ o₁; omega)
  -- step 5
  have E₁ := Q.ends i f₁ Q.first P12.faceF
  have E₂ := Q.ends (i + 1) f₂ Q.second P12.faceG
  have E₃ := Q.ends (i + 2) f₃ Q.third P23.faceG
  have start := Q.run.run.start
  have big := Nat.mul_le_mul_right U.length size
  have iv : (0 : Int) ≤ i * v := Int.mul_nonneg (by omega) (by omega)
  have y1 : (s + ((i + 1 : Nat) : Int) * v + ((k * U.length : Nat) : Int)).toNat = (s + (i : Int) * v + ((k * U.length : Nat) : Int)).toNat + v := by
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
  have y2 : (s + ((i + 2 : Nat) : Int) * v + ((k * U.length : Nat) : Int)).toNat = (s + (i : Int) * v + ((k * U.length : Nat) : Int)).toNat + v + v := by
    rw [Int.natCast_add, show ((2 : Nat) : Int) = 1 + 1 by rfl, Int.add_mul, Int.add_mul, Int.one_mul]; omega
  have off := Q.run.run.offsetM (M := m) (i := i + 2) (by omega) (by have := Q.count; have := Q.j1; omega)
  have U1 : U.length ≤ v := by have := Nat.le_mul_of_pos_left U.length (show 0 < k by omega); have := Q.run.run.fits; omega
  obtain ⟨q1, _, q3⟩ := three_sights six Q.mv Q.run.run.late.per Q.base (by rw [← y2]; omega) (Q.first.name.trans Q.second.name.symm)
    (Q.second.name.trans Q.third.name.symm) P12.apart P23.apart E₁ (by rw [← y1]; exact E₂) (by rw [← y2]; exact E₃)
  have a1 := P12.sight_next H
  have a2 : K.lap f₁.X.1 f₂.X.1 = K.lap f₁.X.1 b.1 := P12.price_next H (by omega)
  have a3 := P23.sight_next H
  have a4 : K.lap f₂.X.1 f₃.X.1 = K.lap f₂.X.1 b.1 := P23.price_next H (by omega)
  have q3 : K.lap f₂.X.1 f₃.X.1 - f₂.zero = K.lap f₁.X.1 f₂.X.1 - f₁.zero := q3
  refine L.no_raw fit (by omega) ?_
  show K.lap f₂.X.1 b.1 = raw f₂.X b
  omega

end Paths.Scene.Measure
