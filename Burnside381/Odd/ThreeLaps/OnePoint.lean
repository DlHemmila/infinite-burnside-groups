import Burnside381.Odd.ThreeLaps.CopyShift
import Burnside381.Odd.Long.LongRow

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-!
# Long runs, E3: the case U is impossible

`Strip97`: the strip with three missed copies and the run `S` on them, as `f₁, f₂, f₃`, all read from the end toward `b`.

`Strip97.one_point`: if `S` has at least 36 laps, there is no point `c` with the finish price on the line of `f₁` and the start price on the line of `f₃`.
-/

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {a b u z c t : Point C} {w : Int → A} {v k m i j : Nat} {s h : Int} {U P D : List A} {X Y Z : Observer C} {f f₀ f₁ f₂ f₃ : Mounted C (C.pt a.1) (C.pt b.1)}

/-- A run seen in full from the back end of `X`, and a point whose departure on it is `l` laps beyond its boundary: the point follows the run for `l` laps. -/
theorem follows_of_dep [Ungapped O] (F : Faced f) (ne : f.X ≠ X) (full : f.B.opens (C.ln X.1).back f.B.k) (size : O.d ≤ f.B.k) {l : Nat} (hl : O.d ≤ l)
    (far : f.B.flip.q + (l : Int) * (C.ln f.X.1).p ≤ atPoint f.X t) : ∃ n : C.Dir X.1, C.Way f.X.1 n.1 ∧ Follows X t n l := by
  obtain ⟨n₀, full⟩ := full
  have ray : ∃ U₀, f.B.flip.L.IsRay (C.pt t.1) (atPoint f.X t) U₀ := by
    obtain ⟨_, h⟩ := point_dep f.X t
    obtain ⟨U₀, h⟩ := h _ (Nat.le_refl _)
    exact ⟨U₀, by rw [F.line]; exact h⟩
  obtain ⟨U₀, ray⟩ := ray
  have pe : f.B.flip.L.p = (C.ln f.X.1).p := by rw [F.line]
  let n : C.Dir X.1 := ⟨f.B.flip.L, f.X.1, f.X.2, distinct ne, f.way.rev⟩
  refine ⟨n, f.way.rev, Policy.shown_cut X.2 n hl (q := f.B.flip.q) ⟨0, fun _ _ => ⟨f.B.flip.phase, n₀, fun i hi => ?_⟩⟩⟩
  obtain ⟨r, V, g⟩ := f.B.flip.L.rev.exists_ray ((C.ln X.1).back i)
  have low := f.B.flip.rear_bound (f.B.flip_rear.mpr (full i hi)) size g
  refine Line.bridge g ray f.B.flip.phase ?_ (by rw [pe]; exact far) hl
  have : ((f.B.flip.k : Int) - f.B.k) * f.B.flip.L.p = 0 := by
    have : f.B.flip.k = f.B.k := rfl
    rw [this, Int.sub_self, Int.zero_mul]
  omega

/-- A point with `l` laps of the run toward `b` follows the run for `l` laps, seen from `X`. -/
theorem follows_of_rear [Ungapped O] (ne : f.X ≠ X) (full : f.B.opens (C.ln X.1).back f.B.k) {l : Nat} (hl : O.d ≤ l) (lk : l ≤ f.B.k)
    (seen : f.B.rear l (C.pt t.1)) : ∃ n : C.Dir X.1, n.1 = f.B.L.rev ∧ Follows X t n l := by
  let n : C.Dir X.1 := ⟨f.B.flip.L, f.X.1, f.X.2, distinct ne, f.way.rev⟩
  have sh := f.B.flip.through (m := l) ((f.B.closes_flip _).mpr full) (f.B.flip_front.mpr seen) lk (Nat.le_refl _) (by show f.B.k + l ≤ l + f.B.k; omega) hl
  exact ⟨n, rfl, Policy.shown_cut X.2 n hl ⟨0, fun _ _ => sh⟩⟩

structure Strip97 (K : Policy C) (h : Int) (a b u z : Point C) (P : List A) (w : Int → A) (v : Nat) (D U : List A) (k : Nat) (s : Int) (m i j : Nat)
    (f₁ f₂ f₃ : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  range : Range97 K h
  full : C.Full
  mv : ∀ t, ∃ F, Moves C t F
  orient : Oriented C
  run : LongRun R w v U k s
  base : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ (seg w 0 (m * v) ++ D)
  count : m = i + 3 + j
  i1 : 1 ≤ i
  j1 : 1 ≤ j
  first : Placed P s v U k i f₁
  second : Placed P s v U k (i + 1) f₂
  third : Placed P s v U k (i + 2) f₃
  face : Faced f₁
  missU : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (i * v + 1)
  missZ : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j * v + 1)

namespace Strip97
variable {K : Policy C} (Q : Strip97 K h a b u z P w v D U k s m i j f₁ f₂ f₃)
include Q

theorem faces : Faced f₂ ∧ Faced f₃ :=
  ⟨turned_same Q.orient Q.face (Q.first.name.trans Q.second.name.symm), turned_same Q.orient Q.face (Q.first.name.trans Q.third.name.symm)⟩

theorem pairs : Pair k f₁ f₂ ∧ Pair k f₂ f₃ := by
  have d := Q.range.six
  have size := Q.run.size
  have cm := Q.count
  have i1 := Q.i1
  have j1 := Q.j1
  have strip := Q.base
  rw [← List.append_assoc] at strip
  have cap : ∀ {c : Nat} {f : Mounted C (C.pt a.1) (C.pt b.1)}, 1 ≤ c → c + 2 ≤ m → Placed P s v U k c f → f.B.bounded (f.B.k + 1) :=
    fun c1 cm pf => Q.run.bounded strip pf c1 cm (by rw [pf.count]; omega)
  exact ⟨⟨size, Q.first.count, Q.second.count, Placed.apartM Q.run.run (by omega) Q.first Q.second i1 (by omega) strip,
      Q.first.period.trans Q.second.period.symm, Q.first.before Q.second Q.run.run.fits, Q.face, Q.faces.1, cap i1 (by omega) Q.first, cap (by omega) (by omega) Q.second⟩,
    ⟨size, Q.second.count, Q.third.count, Placed.apartM Q.run.run (by omega) Q.second Q.third (by omega) (by omega) strip,
      Q.second.period.trans Q.third.period.symm, Q.second.before Q.third Q.run.run.fits, Q.faces.1, Q.faces.2, cap (by omega) (by omega) Q.second,
      cap (by omega) (by omega) Q.third⟩⟩

theorem missed (cu : ∃ n, C.Way f₁.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt u.1)) (cz : ∃ n, C.Way f₃.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt z.1)) :
    ThreeMissed a b u z P w v D U k s m i j f₁ f₃ :=
  ⟨Q.run, Q.base, Q.count, Q.i1, Q.j1, Q.first, Q.third, cu, cz, Q.missU, Q.missZ⟩

theorem ends (c : Nat) (f : Mounted C (C.pt a.1) (C.pt b.1)) (pf : Placed P s v U k c f) (F : Faced f) : EndsAt P (s + c * v + ((k * U.length : Nat) : Int)).toNat f := by
  refine ⟨?_, F⟩
  have h1 := pf.start
  have h2 := Q.run.run.start
  have big := Nat.mul_le_mul_right U.length Q.run.size
  have cv : (0 : Int) ≤ c * v := Int.mul_nonneg (by omega) (by omega)
  unfold Tile.en
  rw [pf.name, pf.count]; omega

/-- The two later copies are neighbors in the sense of E2. -/
theorem later : Neighbors P s v U k m (i + 1) 0 f₂ f₃ :=
  ⟨Q.second.name, Q.second.count, by rw [Q.second.start, Nat.zero_mul]; simp, Q.third, .inl (by omega), by have := Q.count; have := Q.j1; omega, by decide⟩

theorem earlier : Neighbors P s v U k m i 0 f₁ f₂ :=
  ⟨Q.first.name, Q.first.count, by rw [Q.first.start, Nat.zero_mul]; simp, Q.second, .inl Q.i1, by have := Q.count; omega, by decide⟩

/-- The last `k - 1` laps of the copy before the first missed one. -/
theorem previous {e : Nat} (ie : i = e + 1) : ∃ f₀ : Mounted C (C.pt a.1) (C.pt b.1), Neighbors P s v U k m e 1 f₀ f₁ ∧ Faced f₀ ∧ f₀.B.Before f₁.B ∧
    EndsAt P (s + e * v + ((k * U.length : Nat) : Int)).toNat f₀ := by
  subst ie
  have size := Q.run.size
  have T := Q.run.run
  have h2 := T.start
  have U0 := cur_pos R T.cur
  have fits := T.fits
  have big := Nat.mul_le_mul_right U.length size
  have cv : (0 : Int) ≤ e * v := Int.mul_nonneg (by omega) (by omega)
  have st := Q.first.start
  have off := T.offsetM (M := m) (i := e + 1) (by omega) (by have := Q.count; omega)
  rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul] at st off
  have ksum : k * U.length = U.length + (k - 1) * U.length := by
    conv => lhs; rw [show k = 1 + (k - 1) by omega]
    rw [Nat.add_mul, Nat.one_mul]
  have cut : seg w (s + e * v + (U.length : Int)) ((k - 1) * U.length) = wpow U (k - 1) := by
    have c := T.copies e
    rw [ksum, seg_add, show k = 1 + (k - 1) by omega, wpow_add, show 1 + (k - 1) - 1 = k - 1 by omega] at c
    exact (List.append_inj c (by rw [length_seg, length_wpow, Nat.one_mul])).2
  obtain ⟨p, t, le, sg⟩ := seg_between w 0 (s + e * v + (U.length : Int)) (m * v) ((k - 1) * U.length) (by omega) (by omega)
  rw [cut] at sg
  have word : O.pref ((C.pt a.1)⁻¹ * C.pt b.1) = P ++ p ++ (wpow U (k - 1) ++ (t ++ D)) := by
    rw [Q.base, sg]; simp only [List.append_assoc]
  obtain ⟨f₀, n₀, c₀, p₀, _⟩ := mount Q.full (by have := Q.range.six; omega) T.cur word
  have F₀ : Faced f₀ := turned_same Q.orient Q.face (Q.first.name.trans n₀.symm)
  have len : (f₀.B.P.length : Int) = P.length + (s + e * v) + U.length := by rw [p₀, List.length_append]; omega
  have en : (f₀.B.en : Int) = P.length + (s + e * v) + ((k * U.length : Nat) : Int) := by
    unfold Tile.en; rw [n₀, c₀]; omega
  refine ⟨f₀, ⟨n₀, by rw [c₀]; omega, by rw [Nat.one_mul]; exact len, Q.first, .inr rfl, by have := Q.count; omega, by decide⟩, F₀, Tile.before_of_le ?_, ⟨by omega, F₀⟩⟩
  unfold Tile.st; omega

end Strip97

variable [Ungapped O] [Narrow O] {six : 6 ≤ O.d}

/-- **(E3)** The case U is impossible. `c` is the point with both prices, `u` and `z` are the outer ends. -/
theorem Strip97.one_point (Q : Strip97 (Policy.safePolicy C six) h a b u z P w v D U k s m i j f₁ f₂ f₃) (k36 : 36 ≤ k)
    (fin : (views111 (Policy.safePolicy C six)).Spent h a b f₁.X c) (st : (views111 (Policy.safePolicy C six)).Spent h b a f₃.X c)
    (su : (views111 (Policy.safePolicy C six)).Spent h b a f₁.X u) (sz : (views111 (Policy.safePolicy C six)).Spent h a b f₃.X z)
    (o₁ : dst ((Policy.safePolicy C six).lap f₁.X.1 a.1) ((Policy.safePolicy C six).lap f₁.X.1 b.1) ≤ h)
    (o₃ : dst ((Policy.safePolicy C six).lap f₃.X.1 b.1) ((Policy.safePolicy C six).lap f₃.X.1 a.1) ≤ h)
    (spin₁ : dst ((Policy.safePolicy C six).lap f₁.X.1 u.1) ((Policy.safePolicy C six).lap f₁.X.1 c.1) = 2 * h + 1)
    (spin₃ : dst ((Policy.safePolicy C six).lap f₃.X.1 c.1) ((Policy.safePolicy C six).lap f₃.X.1 z.1) = 2 * h + 1) : False := by
  let K := Policy.safePolicy C six
  have H := Q.range
  have d := H.six
  have de : O.d = O.e + 1 := rfl
  have top : K.top = 26 := H.top
  have half := H.half
  have o₁ : dst (K.lap f₁.X.1 a.1) (K.lap f₁.X.1 b.1) ≤ h := o₁
  have o₃ : dst (K.lap f₃.X.1 b.1) (K.lap f₃.X.1 a.1) ≤ h := o₃
  have spin₃ : dst (K.lap f₃.X.1 c.1) (K.lap f₃.X.1 z.1) = 2 * h + 1 := spin₃
  obtain ⟨P12, P23⟩ := Q.pairs
  have k1 := P12.first
  have k2 := P12.second
  have k3 := P23.second
  have fin₁ : dst (K.lap f₁.X.1 b.1) (K.lap f₁.X.1 c.1) ≤ h ∧ h < dst (K.lap f₁.X.1 a.1) (K.lap f₁.X.1 c.1) ∧ K.lap f₁.X.1 c.1 ≠ K.lap f₁.X.1 b.1 :=
    ⟨fin.near, fin.far, fin.price_far.2⟩
  have st₃ : dst (K.lap f₃.X.1 a.1) (K.lap f₃.X.1 c.1) ≤ h ∧ h < dst (K.lap f₃.X.1 b.1) (K.lap f₃.X.1 c.1) ∧ K.lap f₃.X.1 c.1 ≠ K.lap f₃.X.1 a.1 :=
    ⟨st.near, st.far, st.price_far.2⟩
  have pr₁ : K.lap f₁.X.1 b.1 < K.lap f₁.X.1 a.1 := P12.faceF.prices K (by omega)
  have pr₃ : K.lap f₃.X.1 b.1 < K.lap f₃.X.1 a.1 := P23.faceG.prices K (by omega)
  have see₃ : f₂.B.opens (C.ln f₃.X.1).back f₂.B.k := P23.before.front (P23.faceG.home (by omega))
  -- the caps 30 and 25
  have n31 : ¬ f₂.B.front 31 (C.pt c.1) := fun op =>
    fin₁.2.2 (f₂.B.lock K (by omega) f₂.way P12.apart.symm (P12.look H) op (by omega) (by omega) (by omega)).symm
  have n26 : ¬ f₂.B.rear 26 (C.pt c.1) := fun op =>
    st₃.2.2 (f₂.B.flip.lock K (by omega) f₂.way.rev P23.apart ((f₂.B.closes_flip _).mpr see₃) (f₂.B.flip_front.mpr op) (by show 26 ≤ f₂.B.k; omega)
      (Nat.le_refl _) (by show f₂.B.k + K.top ≤ 26 + f₂.B.k; omega)).symm
  have f1 : f₂.B.front 1 (C.pt c.1) := (f₂.B.split H.fr (i := 1) (j := 26) (by decide) (by decide) (by omega) _).resolve_right n26
  have r1 : f₂.B.rear 1 (C.pt c.1) := (f₂.B.split H.fr (i := 31) (j := 1) (by decide) (by decide) (by omega) _).resolve_left n31
  have f6 : f₂.B.front 6 (C.pt c.1) := (f₂.B.split3 H.loss f1 r1 (i := 6) (j := 26) (by omega)).resolve_right n26
  -- the outer arms, and the cuts of `u` and `z`
  have arm₁ : dst (K.lap f₁.X.1 c.1) (K.lap f₁.X.1 b.1) ≤ O.d + 3 :=
    f₂.B.price_near K f₂.way f₁.way P12.apart.symm (Mounted.sees_all (f := f₁) (g := f₂) (by omega) P12.before.starts97) f6 (by omega) (Nat.le_refl _) (by omega)
  have arm₃ : dst (K.lap f₃.X.1 c.1) (K.lap f₃.X.1 a.1) ≤ O.d + 3 := by
    have e := raw_of_last P23.faceG P23.apart (by omega) (by omega) P23.before (Nat.le_of_eq P23.per.symm) r1
    have h1 := point_cost10 K f₃.X c
    have h2 := point_cost10 K f₃.X a
    unfold dst; omega
  have cu := Spent.outside_end K H.fit (by omega) fin su spin₁ o₁ (by omega)
  have cz : ∃ n, C.Way f₃.X.1 n ∧ LikeEnd O n (C.pt a.1) (C.pt b.1) (C.pt z.1) := by
    obtain ⟨n, way, e⟩ := Spent.outside_end K H.fit (by omega) st sz (by unfold dst at spin₃ ⊢; omega) o₃ (by omega)
    exact ⟨n, way, e.swap⟩
  have M := Q.missed cu cz
  -- `c` does not follow `Y` for eleven laps, seen from `Z`
  have pb : K.lap f₃.X.1 f₂.X.1 = K.lap f₃.X.1 a.1 := P23.price_back H
  have up₃ : K.lap f₃.X.1 a.1 < K.lap f₃.X.1 c.1 := by unfold dst at st₃ o₃; omega
  have no11 : ∀ n : C.Dir f₃.X.1, C.Way f₂.X.1 n.1 → ¬ Follows f₃.X c n 11 := by
    intro n way on
    have q : K.lap f₃.X.1 c.1 ≤ K.lap f₃.X.1 f₂.X.1 := M.not_above Q.later H.fr H.loss d six Q.full P23.faceG way on
    omega
  have n11 : ¬ f₂.B.rear 11 (C.pt c.1) := fun op => by
    obtain ⟨n, e, on⟩ := follows_of_rear P23.apart see₃ (l := 11) (by omega) (by omega) op
    exact no11 n (by rw [e]; exact f₂.way.rev) on
  have depY : raw f₂.X c ≤ f₂.zero + 11 := by
    have z0 := P23.faceF.zero_mul
    apply Line.up_iff.mpr
    apply Int.le_of_not_gt
    intro out
    rw [Int.add_mul] at out
    obtain ⟨n, way, on⟩ := follows_of_dep P23.faceF P23.apart see₃ (by omega) (t := c) (l := 11) (by omega) (by omega)
    exact no11 n way on
  -- the counts
  have f14 : f₂.B.front (k - 14) (C.pt c.1) := (f₂.B.split9 H.fr H.loss d (i := k - 14) (j := 11) (by omega) (by decide) (by omega) _).resolve_right n11
  have k44 : k ≤ 44 := by
    apply Nat.le_of_not_gt
    intro out
    exact n31 (f₂.B.less (by omega) f14)
  have depX : raw f₁.X c = raw f₁.X b :=
    congrArg (C.ln f₁.X.1).up (f₂.B.depLock f₂.way P12.apart.symm (P12.look H) f14 (by omega) (by omega) (by omega))
  have sY : sight f₂.X f₁.X ≤ f₂.zero + 40 := by
    have near : ¬ K.top + 4 ≤ dst (sight f₂.X f₁.X) (raw f₂.X c) := fun far =>
      fin₁.2.2 ((fixed35 K P12.apart.symm far).symm.trans (P12.price_next H (by omega)))
    unfold dst at near; omega
  have low := P12.faceF.low (by omega) P12.capF
  have run := P12.faceF.spread (by omega) P12.capF
  have cc := point_cost10 K f₁.X c
  have raised : h + 1 ≤ K.lap f₁.X.1 a.1 - raw f₁.X b := by unfold dst at fin₁ o₁; omega
  have notraw : K.lap f₁.X.1 a.1 ≠ raw f₁.X a := by omega
  -- `a` is raised on `X` by the copy before
  obtain ⟨e, ie⟩ : ∃ e, i = e + 1 := ⟨i - 1, by have := Q.i1; omega⟩
  obtain ⟨f₀, N, F₀, before, E₀⟩ := Q.previous ie
  obtain ⟨ab, _, k0, _, per⟩ := N.facts Q.run Q.base d
  obtain ⟨n, n1, on⟩ := follows_of_rear (t := a) ab (before.front (P12.faceF.home (by omega))) (l := f₀.B.k) (by omega) (Nat.le_refl _) f₀.B.rear_base
  have way : C.Way f₀.X.1 n.1 := by rw [n1]; exact f₀.way.rev
  have on11 : Follows f₁.X a n (O.d + O.e) := on.mono (by omega)
  have pn : n.1.p = (C.ln f₀.X.1).p := by rw [n1, Line.rev_p, F₀.p_eq]
  have e1 : raw f₁.X a = exit f₁.X n := (on.mono (show (O.d : Int) ≤ f₀.B.k by omega)).raw_eq
  have pa : K.lap f₁.X.1 a.1 = sight f₁.X f₀.X := by
    rcases Follows.price six (by rw [pn]; omega) on11 with h1 | ⟨_, h1⟩ | ⟨r, h1, h2⟩
    · exact absurd h1 notraw
    · have h1 : K.lap f₁.X.1 a.1 = max (exit f₁.X n) (exit f₁.X n.rev) := h1
      have e2 : exit f₁.X n.rev = sight f₁.X f₀.X := by
        have dp : Dep (C.ln f₁.X.1) (C.ln f₀.X.1).back ((tree f₁.X.2).D n.rev.e) := by
          have es : n.rev.e.1 = (C.ln f₀.X.1).back := by rw [n.e_rev, n1, F₀]
          have mov : ∀ y, Dep (C.ln f₁.X.1) n.rev.e.1 y → Dep (C.ln f₁.X.1) (C.ln f₀.X.1).back y := fun y h => by rw [es] at h; exact h
          exact mov _ (n.rev.e.dep f₁.X.2).choose_spec
        show (C.ln f₁.X.1).up _ = (C.ln f₁.X.1).up _
        rw [dp.unique (line_dep ab.symm)]
      omega
    · exfalso
      have wr : ¬ C.Way f₀.X.1 r.1 := by
        intro v
        rcases way_dir ab v with x | x <;> rcases way_dir ab way with y | y
        · exact h2.ne (x.trans y.symm)
        · exact h2.ne_rev (x.trans (by rw [y]; exact (Dir.rev_rev _).symm))
        · exact h2.ne_rev (x.trans (by rw [y]; rfl))
        · exact h2.ne (x.trans y.symm)
      exact M.no_third N H.fr H.loss d six Q.full P12.faceF ⟨n, r, way, on11, wr, h1, h2⟩
  -- one copy further
  have E₁ := Q.ends i f₁ Q.first P12.faceF
  have E₂ := Q.ends (i + 1) f₂ Q.second P12.faceG
  have size := Q.run.size
  have start := Q.run.run.start
  have big := Nat.mul_le_mul_right U.length size
  have ev : (0 : Int) ≤ e * v := Int.mul_nonneg (by omega) (by omega)
  have y1 : (s + (i : Int) * v + ((k * U.length : Nat) : Int)).toNat = (s + (e : Int) * v + ((k * U.length : Nat) : Int)).toNat + v := by
    rw [ie, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
  have y2 : (s + ((i + 1 : Nat) : Int) * v + ((k * U.length : Nat) : Int)).toNat = (s + (e : Int) * v + ((k * U.length : Nat) : Int)).toNat + v + v := by
    rw [ie, Int.natCast_add, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.add_mul, Int.one_mul]; omega
  have off := Q.run.run.offsetM (M := m) (i := i + 1) (by omega) (by have := Q.count; omega)
  have U1 : U.length ≤ v := by have := Nat.le_mul_of_pos_left U.length (show 0 < k by omega); have := Q.run.run.fits; omega
  have shift := (three_sights six Q.mv Q.run.run.late.per Q.base (by rw [← y2]; omega) (N.name.trans Q.first.name.symm)
    (Q.first.name.trans Q.second.name.symm) ab P12.apart E₀ (by rw [← y1]; exact E₁) (by rw [← y2]; exact E₂)).2.1
  omega

end Paths.Scene.Measure
