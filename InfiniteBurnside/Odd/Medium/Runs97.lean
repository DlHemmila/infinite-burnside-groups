import InfiniteBurnside.Odd.Medium.Help97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! # The run of largest period in a later word, 15 to 24 laps -/

variable [model121 : Paths.Scene.ReadingModel]

namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {w : Int → A} {v k m j i l : Nat} {s t : Int}
    {U V W P D Y J : List A} {a b x y : G}

def NoLong (R : Ranks O) (w : Int → A) :=
  ∀ V, R.Cur V → ∀ j, seg w j (25*V.length) ≠ wpow V 25

structure Peak (R : Ranks O) (w : Int → A) (v : Nat) (U : List A) (k : Nat) (s : Int) : Prop where
  run : RoundRun97 R w v U k s
  size : 15 ≤ k
  small : k < 25
  max : ∀ t : Int, seg w t ((k+1)*U.length) ≠ wpow U (k+1)
  longest : ∀ V t, R.Cur V → seg w t (15*V.length) = wpow V 15 → V.length ≤ U.length

theorem bounded_peak97 {k : Nat} (P : Nat → Prop) (bound : ∀ k, P k → k ≤ v)
    (start : P k) : ∃ j, P j ∧ ∀ m, P m → m ≤ j := by
  by_cases all : ∀ m, P m → m ≤ k
  · exact ⟨k,start,all⟩
  have : ∃ m, P m ∧ k < m := by
    apply Classical.byContradiction
    exact fun n => all fun m p => Nat.le_of_not_lt (fun lt => n ⟨m,p,lt⟩)
  obtain ⟨m,p,ge⟩ := this
  have := bound m p
  exact bounded_peak97 P bound p
termination_by v-k

theorem peak (witness : ∃ U t, RoundRun97 R w v U 15 t)
    (short : NoLong R w) : ∃ U k s, Peak R w v U k s := by
  obtain ⟨V,t,r⟩ := witness
  let p := fun l => ∃ W j, R.Cur W ∧ seg w j (15*W.length) = wpow W 15 ∧ W.length = l
  have bound : ∀ k, p k → k ≤ v := by
    rintro k ⟨W,j,u,h,rfl⟩
    have := fitsTurn97 r.late u (by decide : 2 ≤ 15) h
    omega
  obtain ⟨_,⟨U,i,u,f,rfl⟩,best⟩ := bounded_peak97 p bound (k:=V.length) ⟨_,_,r.cur,r.pow,rfl⟩
  let q := fun k => k < 25 ∧ ∃ j, seg w j (k*U.length) = wpow U k
  have step : q 15 := ⟨by decide,i,f⟩
  obtain ⟨k,⟨lt,j,pow⟩,high⟩ := bounded_peak97 q (v:=25) (fun k p => Nat.le_of_lt p.1) step
  have h := high 15 step
  obtain ⟨s,run⟩ := roundRun (w:=w) (v:=v) r.late u (by omega : 2 ≤ k) pow
  refine ⟨U,k,s,run,h,lt,?_,fun L t a b => best _ ⟨L,t,a,b,rfl⟩⟩
  intro t g
  by_cases n : k+1 = 25
  · rw [n] at g;exact short _ u _ g
  have := high (k+1) ⟨by omega,t,g⟩
  omega

def Longest (R : Ranks O) (w : Int → A) (p : Nat) :=
  ∀ V t, R.Cur V → seg w t (15*V.length) = wpow V 15 → V.length ≤ p

theorem Longest.reverse (bound : Longest R w k) :
    Longest R (rv S.bar w) k := by
  intro V t c h
  rw [seg_rv] at h
  have eq := congrArg S.winv h
  rw [S.winv_winv,S.winv_wpow] at eq
  have := bound _ (-t-↑(15*V.length)) (R.cur_inv _ c) (by rwa [S.length_winv])
  rwa [S.length_winv] at this

theorem NoLong.reverse (short : NoLong R w) : NoLong R (rv S.bar w) := by
  intro V cur i eq
  rw [seg_rv] at eq
  have h := congrArg S.winv eq
  rw [S.winv_winv,S.winv_wpow] at h
  apply short _ (R.cur_inv _ cur) (-i-↑(25*V.length))
  rwa [S.length_winv]

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {w : Int → A} {v k : Nat} {U V : List A} {x s y h t : Int}

/-- A maximal periodic interval `[x, y)` of `w` with `k` laps, the first one at `s`. -/
structure Spot (R : Ranks O) (w : Int → A) (v : Nat) (U : List A) (k : Nat) (x s y : Int) : Prop where
  cur : R.Cur U
  size : 15 ≤ k
  small : k < 25
  fits : k * U.length ≤ v
  pow : seg w s (k * U.length) = wpow U k
  xl : s - U.length < x
  xs : x ≤ s
  yl : s + ((k * U.length : Nat) : Int) ≤ y
  yu : y < s + ((k * U.length : Nat) : Int) + U.length
  per : ∀ i, x ≤ i → i + U.length < y → w i = w (i + U.length)
  left : w (x - 1) ≠ w (x - 1 + U.length)
  right : w (y - U.length) ≠ w y
  longest : Longest R w U.length

theorem cur_pos97 (R : Ranks O) (c : R.Cur U) : 0 < U.length :=
  List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ c))

/-- The first failure of a property. -/
theorem first_fail (P : Nat → Prop) (n : Nat) (h : ¬ ∀ j, j < n → P j) :
    ∃ m, m < n ∧ ¬ P m ∧ ∀ j, j < m → P j := by
  induction n with
  | zero => exact absurd (fun j hj => by omega) h
  | succ n ih =>
    by_cases a : ∀ j, j < n → P j
    · refine ⟨n, by omega, fun p => h fun j hj => ?_, a⟩
      by_cases e : j = n
      · rw [e]; exact p
      · exact a j (by omega)
    · obtain ⟨m, b, c⟩ := ih a
      exact ⟨m, by omega, c⟩

/-- A periodic interval that starts with a lap is a power. -/
theorem pow_of_per (n : Nat) (lap : seg w s U.length = U)
    (per : ∀ i, s ≤ i → i + U.length < s + ((n * U.length : Nat) : Int) → w i = w (i + U.length)) :
    seg w s (n * U.length) = wpow U n := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    have e : ((n + 1) * U.length : Nat) = n * U.length + U.length := Nat.succ_mul _ _
    have h := ih (fun i a b => per i a (by rw [e]; omega))
    rw [e, seg_add, h, wpow_succ']
    congr 1
    -- the last lap is the first one, moved
    have go : ∀ m, m ≤ n → seg w (s + ((m * U.length : Nat) : Int)) U.length = U := by
      intro m
      induction m with
      | zero => intro _; rw [Nat.zero_mul]; simpa using lap
      | succ m ihm =>
        intro hm
        have r := ihm (by omega)
        have em : ((m + 1) * U.length : Nat) = m * U.length + U.length := Nat.succ_mul _ _
        have le := Nat.mul_le_mul_right U.length hm
        conv => rhs; rw [← r]
        apply seg_congr
        intro i hi
        have := per (s + ((m * U.length : Nat) : Int) + i) (by omega) (by omega)
        rw [this]
        congr 1; omega
    exact go n (Nat.le_refl _)

theorem inside_per (k0 : 0 < k) (pow : seg w s (k * U.length) = wpow U k) {i : Int} (a : s ≤ i)
    (b : i + U.length < s + ((k * U.length : Nat) : Int)) : w i = w (i + U.length) :=
  local_per97 k0 pow i a (by omega)

theorem Peak.spot (p : Peak R w v U k s) : ∃ x y, Spot R w v U k x s y := by
  have u0 := cur_pos97 R p.run.cur
  have k0 : 0 < k := by have := p.size; omega
  have lap := (first_last97 k0 p.run.pow)
  have inner : ∀ i, s ≤ i → i + U.length < s + ((k * U.length : Nat) : Int) → w i = w (i + U.length) :=
    fun i a b => inside_per k0 p.run.pow a b
  have e : ((k + 1) * U.length : Nat) = k * U.length + U.length := Nat.succ_mul _ _
  have sz := Nat.mul_le_mul_right U.length (show 1 ≤ k by omega)
  rw [Nat.one_mul] at sz
  obtain ⟨m, m1, m2, m3⟩ := first_fail (fun j => w (s - 1 - j) = w (s - 1 - j + U.length)) U.length (by
    intro all
    apply p.max (s - U.length)
    have per : ∀ i, s - U.length ≤ i → i + U.length < s + ((k * U.length : Nat) : Int) →
        w i = w (i + U.length) := by
      intro i a b
      by_cases c : s ≤ i
      · exact inner i c b
      · have := all (s - 1 - i).toNat (by omega)
        simp only at this
        rwa [show s - 1 - ((s - 1 - i).toNat : Int) = i by omega] at this
    apply pow_of_per (k + 1)
    · conv => rhs; rw [← lap.1]
      apply seg_congr
      intro i hi
      rw [per (s - U.length + i) (by omega) (by omega)]
      congr 1; omega
    · intro i a b; exact per i a (by rw [e] at b; omega))
  obtain ⟨m', m1', m2', m3'⟩ := first_fail (fun j => w (s + ((k * U.length : Nat) : Int) + j - U.length) =
      w (s + ((k * U.length : Nat) : Int) + j)) U.length (by
    intro all
    apply p.max s
    apply pow_of_per (k + 1) lap.1
    intro i a b
    by_cases c : i + U.length < s + ((k * U.length : Nat) : Int)
    · exact inner i a c
    · have := all (i + U.length - (s + ((k * U.length : Nat) : Int))).toNat (by rw [e] at b; omega)
      simp only at this
      rwa [show s + ((k * U.length : Nat) : Int) +
        ((i + U.length - (s + ((k * U.length : Nat) : Int))).toNat : Int) = i + U.length by omega,
        show i + (U.length : Int) - U.length = i by omega] at this)
  refine ⟨s - m, s + ((k * U.length : Nat) : Int) + m', p.run.cur, p.size, p.small, p.run.fits, p.run.pow,
    by omega, by omega, by omega, by omega, ?_, ?_, ?_, fun V t c q => p.longest V t c q⟩
  · intro i a b
    by_cases c : s ≤ i
    · by_cases d : i + U.length < s + ((k * U.length : Nat) : Int)
      · exact inner i c d
      · have := m3' (i + U.length - (s + ((k * U.length : Nat) : Int))).toNat (by omega)
        rwa [show s + ((k * U.length : Nat) : Int) +
          ((i + U.length - (s + ((k * U.length : Nat) : Int))).toNat : Int) = i + U.length by omega,
          show i + (U.length : Int) - U.length = i by omega] at this
    · have := m3 (s - 1 - i).toNat (by omega)
      rwa [show s - 1 - ((s - 1 - i).toNat : Int) = i by omega] at this
  · rwa [show s - (m : Int) - 1 = s - 1 - m by omega]
  · exact m2'

/-- Translation by whole copies of the later lap. -/
theorem Spot.shift (sp : Spot R w v U k x s y) (per : Per w v) (j : Int) :
    Spot R w v U k (x + j * v) (s + j * v) (y + j * v) := by
  have W : ∀ i, w (i + j * v) = w i := fun i => per.add_mul i j
  have a := sp.xl; have b := sp.xs; have c := sp.yl; have d := sp.yu
  refine ⟨sp.cur, sp.size, sp.small, sp.fits, by rw [seg_per per]; exact sp.pow, by omega, by omega,
    by omega, by omega, ?_, ?_, ?_, sp.longest⟩
  · intro i h1 h2
    have := sp.per (i - j * v) (by omega) (by omega)
    rw [← W (i - j * v), ← W (i - j * v + U.length)] at this
    rwa [show i - j * v + j * v = i by omega, show i - j * v + U.length + j * v = i + U.length by omega] at this
  · have := sp.left
    rw [← W (x - 1), ← W (x - 1 + U.length)] at this
    rwa [show x - 1 + j * v = x + j * v - 1 by omega,
      show x - 1 + (U.length : Int) + j * v = x + j * v - 1 + U.length by omega] at this
  · have := sp.right
    rw [← W (y - U.length), ← W y] at this
    rwa [show y - (U.length : Int) + j * v = y + j * v - U.length by omega] at this

/-- The same run, read backwards. -/
theorem Spot.reverse (sp : Spot R w v U k x s y) :
    Spot R (rv S.bar w) v (S.winv U) k (-y) (-(s + ((k * U.length : Nat) : Int))) (-x) := by
  have a := sp.xl; have b := sp.xs; have c := sp.yl; have d := sp.yu
  have inj : ∀ {p q : A}, S.bar p = S.bar q → p = q := by
    intro p q e
    have := congrArg S.bar e
    rwa [S.bar_bar, S.bar_bar] at this
  refine ⟨R.cur_inv _ sp.cur, sp.size, sp.small, by rw [S.length_winv]; exact sp.fits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.length_winv, seg_rv]
    rw [show - -(s + ((k * U.length : Nat) : Int)) - ((k * U.length : Nat) : Int) = s by omega, sp.pow, S.winv_wpow]
  · rw [S.length_winv]; omega
  · omega
  · rw [S.length_winv]; omega
  · rw [S.length_winv]; omega
  · intro i h1 h2
    rw [S.length_winv] at h2 ⊢
    unfold rv
    congr 1
    have := sp.per (-(i + U.length) - 1) (by omega) (by omega)
    rw [this]; congr 1; omega
  · rw [S.length_winv]
    unfold rv
    intro e
    apply sp.right
    have := inj e
    rw [show -(-y - 1) - 1 = y by omega, show -(-y - 1 + (U.length : Int)) - 1 = y - U.length by omega] at this
    exact this.symm
  · rw [S.length_winv]
    unfold rv
    intro e
    apply sp.left
    have := inj e
    rw [show -(-x - (U.length : Int)) - 1 = x - 1 + U.length by omega, show - -x - 1 = x - 1 by omega] at this
    exact this.symm
  · have := sp.longest.reverse
    rw [S.length_winv]; exact this

theorem Spot.pos (sp : Spot R w v U k x s y) : 0 < U.length := cur_pos97 R sp.cur

/-- Two current laps have one length if seven laps of the one lie on a line of the other. -/
theorem same_len (d : O.d = 6) {L : Line O} {δ : Int} (cu : R.Cur U) (cl : R.Cur L.V)
    (pu : seg w t (6 * U.length) = wpow U 6)
    (on : ∀ i, t ≤ i → i < t + ((6 * U.length : Nat) : Int) → w i = L.lab (i + δ)) : U.length = L.p := by
  have u0 := cur_pos97 R cu
  have v0 := L.p_pos
  have lv := L.length_V
  have sg : seg w t (6 * U.length) = seg L.lab (t + δ) (6 * U.length) := by
    apply seg_congr
    intro i hi
    rw [on (t + i) (by omega) (by omega)]; congr 1; omega
  rcases Nat.lt_trichotomy U.length L.p with lt | e | lt
  · exfalso
    obtain ⟨n, P, Q, e⟩ := L.seg_in_pow (t + δ) (6 * U.length)
    rw [← sg, pu] at e
    refine R.shorter U L.V cu cl (by omega) n P Q ?_
    rw [d]; exact e
  · exact e
  · exfalso
    have lap := (first_last97 (by decide : 0 < 6) pu).1
    refine lap_no_border97 (w := w) (s := t) (i := U.length - L.p) R (k := U.length) (by rw [lap]; exact R.cur_lap _ cu)
      (by omega) (by omega) ?_
    apply seg_congr
    intro i hi'
    rw [on (t + i) (by omega) (by omega), on _ (by omega) (by omega)]
    have := L.per (t + i + δ)
    rw [← this]; congr 1; omega

theorem Spot.seven (sp : Spot R w v U k x s y) : seg w s (6 * U.length) = wpow U 6 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 6 ≤ k by have := sp.size; omega)
  have := sp.pow
  rw [hr, Nat.add_mul, seg_add, wpow_add] at this
  exact (List.append_inj this (by rw [length_seg, length_wpow])).1

/-- A current line cannot cover seven laps of a maximal run together with the letter before it. -/
theorem Spot.clash (sp : Spot R w v U k x s y) (d : O.d = 6) {L : Line O} {δ : Int} (cl : R.Cur L.V)
    (on : ∀ i, x - 1 ≤ i → i < s + ((6 * U.length : Nat) : Int) → w i = L.lab (i + δ)) : False := by
  have a := sp.xl; have b := sp.xs
  have u0 := sp.pos
  have e := same_len d sp.cur cl sp.seven (fun i h1 h2 => on i (by omega) h2)
  apply sp.left
  rw [on (x - 1) (Int.le_refl _) (by omega), on (x - 1 + U.length) (by omega) (by omega)]
  have := L.per (x - 1 + δ)
  rw [← this, e]; congr 1; omega

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Words (Per)
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : Observer C} {a b c u : Point C} {K : Policy C}
    {w : Int → A} {v k : Nat} {U P D : List A} {x s y : Int}

/-- A run of `w`, as a tile on the path. -/
theorem Spot.tile (sp : Spot R w v U k x s y) (d : O.d = 6) (full : C.Full) {g z : G}
    (base : O.pref (g⁻¹ * z) = P ++ (seg w 0 (6 * v) ++ D)) {n : Nat} (hn : (n : Int) = s)
    (fit : n + k * U.length ≤ 6 * v) :
    ∃ f : Mounted97 C g z, f.B.L.V = U ∧ f.B.k = k ∧ f.B.P = P ++ seg w 0 n ∧
      f.B.T = seg w (s + ((k * U.length : Nat) : Int)) (6 * v - (n + k * U.length)) ++ D := by
  apply mount97 full (by have := sp.size; omega) sp.cur
  have e : 6 * v = n + (k * U.length + (6 * v - (n + k * U.length))) := by omega
  rw [base]
  conv => lhs; rw [e]
  rw [seg_add, seg_add, Int.zero_add, hn, sp.pow]
  simp only [List.append_assoc]

end Paths.Scene.Measure
