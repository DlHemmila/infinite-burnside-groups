import InfiniteBurnside.Odd.Frame.Burnside.Basis.Words
import InfiniteBurnside.Odd.Frame.Burnside.Words.Periods

set_option autoImplicit false

/-!
# Segments of a two-sided sequence

A periodic line is read as a two-sided sequence of letters `s : Int → A`.
`sg s lo hi` is the word between the positions `lo` and `hi`.  Stating
everything by positions leaves the bookkeeping to linear arithmetic.
-/

namespace Paths

open Words (Per)

variable {A : Type}

/-- The `n` letters of `s` from the position `lo` on. -/
def seg (s : Int → A) : Int → Nat → List A
  | _, 0 => []
  | lo, n + 1 => s lo :: seg s (lo + 1) n

theorem seg_zero (s : Int → A) (lo : Int) : seg s lo 0 = [] := rfl

theorem seg_succ (s : Int → A) (lo : Int) (n : Nat) :
    seg s lo (n + 1) = s lo :: seg s (lo + 1) n := rfl

theorem length_seg (s : Int → A) (lo : Int) (n : Nat) : (seg s lo n).length = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => rw [seg_succ, List.length_cons, ih]

theorem seg_add (s : Int → A) (lo : Int) (m n : Nat) :
    seg s lo (m + n) = seg s lo m ++ seg s (lo + m) n := by
  induction m generalizing lo with
  | zero =>
    have e : lo + ((0 : Nat) : Int) = lo := by omega
    rw [Nat.zero_add, e]
    rfl
  | succ m ih =>
    have e1 : m + 1 + n = (m + n) + 1 := by omega
    have e2 : lo + ((m + 1 : Nat) : Int) = lo + 1 + (m : Int) := by omega
    rw [e1, seg_succ, seg_succ, ih, e2, List.cons_append]

theorem seg_succ' (s : Int → A) (lo : Int) (n : Nat) :
    seg s lo (n + 1) = seg s lo n ++ [s (lo + n)] := by
  rw [seg_add]
  rfl

theorem seg_congr {s t : Int → A} {lo lo' : Int} {n : Nat}
    (h : ∀ i : Nat, i < n → s (lo + i) = t (lo' + i)) : seg s lo n = seg t lo' n := by
  induction n generalizing lo lo' with
  | zero => rfl
  | succ n ih =>
    rw [seg_succ, seg_succ]
    have h0 : s lo = t lo' := by
      have := h 0 (by omega)
      simpa using this
    rw [h0]
    congr 1
    apply ih
    intro i hi
    have := h (i + 1) (by omega)
    have e1 : lo + ((i + 1 : Nat) : Int) = lo + 1 + i := by omega
    have e2 : lo' + ((i + 1 : Nat) : Int) = lo' + 1 + i := by omega
    rw [e1, e2] at this
    exact this

/-- A period moves a segment onto an equal one. -/
theorem seg_per {s : Int → A} {p : Int} (h : Per s p) (lo k : Int) (n : Nat) :
    seg s (lo + k * p) n = seg s lo n := by
  apply seg_congr
  intro i _
  have e : lo + k * p + (i : Int) = lo + i + k * p := by omega
  rw [e]
  exact h.add_mul _ _

/-- Whole periods are powers of the lap. -/
theorem seg_pow {s : Int → A} {p : Nat} (h : Per s (p : Int)) (lo : Int) (k : Nat) :
    seg s lo (k * p) = wpow (seg s lo p) k := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    have e : (k + 1) * p = p + k * p := by rw [Nat.succ_mul]; omega
    rw [e, seg_add, wpow_succ]
    congr 1
    have := seg_per h lo 1 (k * p)
    rw [Int.one_mul] at this
    rw [this, ih]

/-- The longest part of a word that reads the sequence from `lo`. -/
theorem exists_dep (s : Int → A) (lo : Int) (T : List A) :
    ∃ (n : Nat) (R : List A), T = seg s lo n ++ R ∧ ∀ x R', R = x :: R' → x ≠ s (lo + n) := by
  induction T generalizing lo with
  | nil => exact ⟨0, [], rfl, fun x R' h => nomatch h⟩
  | cons x T ih =>
    by_cases hx : x = s lo
    · obtain ⟨n, R, e, hR⟩ := ih (lo + 1)
      refine ⟨n + 1, R, ?_, ?_⟩
      · rw [seg_succ, List.cons_append, ← e, hx]
      · intro y R' h
        have := hR y R' h
        have e2 : lo + ((n + 1 : Nat) : Int) = lo + 1 + n := by omega
        rw [e2]
        exact this
    · refine ⟨0, x :: T, rfl, ?_⟩
      intro y R' h
      have e2 : lo + ((0 : Nat) : Int) = lo := by omega
      rw [e2]
      have : x = y := by
        injection h
      rw [← this]
      exact hx

/-- The word of `s` between the positions `lo` and `hi`. -/
def sg (s : Int → A) (lo hi : Int) : List A := seg s lo (hi - lo).toNat

theorem sg_self (s : Int → A) (lo : Int) : sg s lo lo = [] := by
  unfold sg
  rw [show (lo - lo).toNat = 0 by omega]
  rfl

theorem length_sg (s : Int → A) {lo hi : Int} (h : lo ≤ hi) :
    ((sg s lo hi).length : Int) = hi - lo := by
  unfold sg
  rw [length_seg]
  omega

theorem sg_split (s : Int → A) {lo mid hi : Int} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    sg s lo hi = sg s lo mid ++ sg s mid hi := by
  unfold sg
  have e : (hi - lo).toNat = (mid - lo).toNat + (hi - mid).toNat := by omega
  have e2 : lo + ((mid - lo).toNat : Int) = mid := by omega
  rw [e, seg_add, e2]

theorem sg_cons (s : Int → A) {lo hi : Int} (h : lo < hi) :
    sg s lo hi = s lo :: sg s (lo + 1) hi := by
  unfold sg
  have e : (hi - lo).toNat = (hi - (lo + 1)).toNat + 1 := by omega
  rw [e, seg_succ]

theorem sg_snoc (s : Int → A) {lo hi : Int} (h : lo < hi) :
    sg s lo hi = sg s lo (hi - 1) ++ [s (hi - 1)] := by
  unfold sg
  have e : (hi - lo).toNat = (hi - 1 - lo).toNat + 1 := by omega
  have e2 : lo + (((hi - 1 - lo).toNat : Nat) : Int) = hi - 1 := by omega
  rw [e, seg_succ', e2]

theorem sg_eq_seg (s : Int → A) (lo : Int) (n : Nat) : sg s lo (lo + n) = seg s lo n := by
  unfold sg
  rw [show (lo + (n : Int) - lo).toNat = n by omega]

theorem seg_eq_sg (s : Int → A) (lo : Int) (n : Nat) : seg s lo n = sg s lo (lo + n) :=
  (sg_eq_seg s lo n).symm

theorem sg_per {s : Int → A} {p : Int} (h : Per s p) (lo hi k : Int) :
    sg s (lo + k * p) (hi + k * p) = sg s lo hi := by
  unfold sg
  rw [show (hi + k * p - (lo + k * p)).toNat = (hi - lo).toNat by omega]
  exact seg_per h lo k _

/-- Two readings of the same word that follow the sequence for different
lengths: the shorter one continues with the next letter of the sequence. -/
theorem sg_append_eq {s : Int → A} {lo e e' : Int} {R R' : List A}
    (h : sg s lo e ++ R = sg s lo e' ++ R') (h1 : lo ≤ e) (h2 : e < e') :
    ∃ R₀, R = s e :: R₀ := by
  rw [sg_split s h1 (Int.le_of_lt h2), sg_cons s h2, List.append_assoc] at h
  exact ⟨_, List.append_cancel_left h⟩

/-- The reversed sequence, each letter replaced by its opposite. -/
def rv (bar : A → A) (s : Int → A) : Int → A := fun i => bar (s (-i - 1))

open Words (Per)

/-- If a word starts with `X` and with `L`, and `X` is not longer, then `L`
starts with `X`. -/
theorem prefix_cut {X Y L T : List A} (h : X ++ Y = L ++ T) (hlen : X.length ≤ L.length) :
    ∃ M, L = X ++ M ∧ Y = M ++ T := by
  have front : L.take X.length = X := by
    rw [← List.take_append_of_le_length (l₂ := T) hlen, ← h, List.take_left]
  have cut : L = X ++ L.drop X.length := by
    calc L = L.take X.length ++ L.drop X.length := (List.take_append_drop _ _).symm
      _ = X ++ L.drop X.length := by rw [front]
  refine ⟨L.drop X.length, cut, List.append_cancel_left (as := X) ?_⟩
  rw [← List.append_assoc, ← cut, h]

/-- If a word ends with `T` and with `Y`, and `Y` is not longer, then `T` ends
with `Y`. -/
theorem suffix_cut {X Y L T : List A} (h : L ++ T = X ++ Y) (hlen : Y.length ≤ T.length) :
    ∃ M, T = M ++ Y ∧ X = L ++ M := by
  have total := congrArg List.length h
  rw [List.length_append, List.length_append] at total
  obtain ⟨M, hX, hT⟩ := prefix_cut h (by omega)
  exact ⟨M, hT, hX⟩

/-- Equal readings of two sequences give equal letters. -/
theorem seg_inj {s t : Int → A} {lo lo' : Int} {n : Nat} (h : seg s lo n = seg t lo' n) :
    ∀ i : Nat, i < n → s (lo + i) = t (lo' + i) := by
  induction n generalizing lo lo' with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    intro i hi
    rw [seg_succ, seg_succ] at h
    injection h with h0 h1
    cases i with
    | zero =>
      have e1 : lo + ((0 : Nat) : Int) = lo := by omega
      have e2 : lo' + ((0 : Nat) : Int) = lo' := by omega
      rw [e1, e2]
      exact h0
    | succ i =>
      have h2 := ih h1 i (by omega)
      have e1 : lo + ((i + 1 : Nat) : Int) = lo + 1 + i := by omega
      have e2 : lo' + ((i + 1 : Nat) : Int) = lo' + 1 + i := by omega
      rw [e1, e2]
      exact h2

/-- The periodic sequence with a given lap. -/
theorem exists_seq {V : List A} (hV : V ≠ []) :
    ∃ w : Int → A, Per w V.length ∧ seg w 0 V.length = V := by
  obtain ⟨a, V', hV'⟩ : ∃ a V', V = a :: V' := by
    cases V with
    | nil => exact absurd rfl hV
    | cons a V' => exact ⟨a, V', rfl⟩
  have hpos : 0 < V.length := by rw [hV']; exact Nat.succ_pos _
  refine ⟨fun x => (V[(x % (V.length : Int)).toNat]?).getD a, ?_, ?_⟩
  · intro i
    show (V[((i + V.length) % (V.length : Int)).toNat]?).getD a = _
    rw [Int.add_emod_right]
  · apply List.ext_getElem
    · rw [length_seg]
    · intro i h1 h2
      have key : ∀ (s : Int → A) (n : Nat) (lo : Int) (i : Nat) (h : i < (seg s lo n).length),
          (seg s lo n)[i] = s (lo + i) := by
        intro s n
        induction n with
        | zero =>
          intro lo i h
          exact absurd h (Nat.not_lt_zero _)
        | succ n ih =>
          intro lo i h
          cases i with
          | zero =>
            show s lo = s (lo + ((0 : Nat) : Int))
            congr 1
            omega
          | succ i =>
            have h' : i < (seg s (lo + 1) n).length := by
              rw [length_seg] at h ⊢
              omega
            show (seg s (lo + 1) n)[i] = _
            rw [ih (lo + 1) i h']
            congr 1
            omega
      rw [key]
      have e : ((0 : Int) + i) % (V.length : Int) = i := by
        rw [Int.zero_add]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      show (V[(((0 : Int) + i) % (V.length : Int)).toNat]?).getD a = _
      rw [e, Int.toNat_natCast, List.getElem?_eq_getElem h2]
      rfl

end Paths

/-!
# The requirements on the old group

`Old S` is a group with letters `S`, one preferred word for each element, and a
set of laps.  A mark is `d` consecutive copies of a lap.

* The preferred word of `g` has value `g`; the identity has the empty word; the
  preferred word of `g⁻¹` is the inverse word.
* Coverage.  In the triangle with vertices `1`, `g`, `g * h`, a mark on the side
  from `1` to `g * h` has its first letter on the common start with the side to
  `g`, or its last letter on the common end with the side from `g`.  Every side
  of every triangle has this form, after a translation.
* Splicing.  From preferred `P Uᵈ T` and `Q Uᵈ T'` follows preferred `P Uᵏ T'`
  for every `k ≥ d`.

One orientation of each lap also satisfies `Deep`, the one-lap
strengthening of the first alternative of coverage.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type}

/-- A marked interval has one extra lap on the common start whenever
the last letter fails on the other side of the triangle. -/
def Deep (pref : G → List A) (d : Nat) (U : List A) : Prop :=
  ∀ g h P T, pref (g * h) = P ++ wpow U d ++ T →
    (∃ x U' R, U = x :: U' ∧ pref g = (P ++ U) ++ x :: R) ∨
    (∃ U' y L, U = U' ++ [y] ∧ pref h = L ++ y :: T)

/-- The number of laps of the construction is `f + 3`. -/
class Turns where
  f : Nat

def Turns.d [T₀ : Turns] : Nat := T₀.f + 3

structure Old (S : Gens G A) where
  /-- a mark has `e + 1` laps, at least two -/
  e : Nat
  e_pos : 2 ≤ e
  /-- the preferred word of an element -/
  pref : G → List A
  ev_pref : ∀ g, S.ev (pref g) = g
  pref_one : pref 1 = []
  pref_inv : ∀ g, pref g⁻¹ = S.winv (pref g)
  /-- the laps whose marks are tested: the designated laps of the circles of
  the ranks not yet filled, in both directions -/
  Lap : List A → Prop
  lap_ne : ∀ U, Lap U → U ≠ []
  lap_inv : ∀ U, Lap U → Lap (S.winv U)
  direction : ∀ U, Lap U → Deep pref (e + 1) U ∨ Deep pref (e + 1) (S.winv U)
  cover : ∀ g h P U T, Lap U → pref (g * h) = P ++ wpow U (e + 1) ++ T →
    (∃ x U' R, U = x :: U' ∧ pref g = P ++ x :: R) ∨
    (∃ U' y L, U = U' ++ [y] ∧ pref h = L ++ y :: T)
  splice : ∀ U P T Q T', Lap U →
    pref (S.ev (P ++ wpow U (e + 1) ++ T)) = P ++ wpow U (e + 1) ++ T →
    pref (S.ev (Q ++ wpow U (e + 1) ++ T')) = Q ++ wpow U (e + 1) ++ T' →
    ∀ k, (e + 1) ≤ k → pref (S.ev (P ++ wpow U k ++ T')) = P ++ wpow U k ++ T'

namespace Old

variable {S : Gens G A} (O : Old S)

/-- The number of laps in a mark. -/
def d : Nat := O.e + 1

theorem d_pos : 0 < O.d := Nat.succ_pos _

/-- `d` laps are `e` laps and one more. -/
theorem d_mul (x : Int) : (O.d : Int) * x = O.e * x + x := by
  unfold d; rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

theorem e_pred (x : Int) : ((O.e - 1 : Nat) : Int) * x = O.e * x - x := by
  have := O.e_pos
  rw [Int.natCast_sub (by omega), Int.sub_mul, Int.natCast_one, Int.one_mul]

theorem e_two (p : Nat) : 2 * (p : Int) ≤ O.e * p :=
  Int.mul_le_mul_of_nonneg_right (by have := O.e_pos; omega) (by omega)

theorem two_le (p : Nat) : 2 * p ≤ O.d * p := by
  have h := O.e_pos
  exact Nat.mul_le_mul_right p (by unfold d; omega)

/-- A word is preferred when it is the preferred word of its value. -/
def Pref (w : List A) : Prop := O.pref (S.ev w) = w

/-- A word without a mark. -/
def Free (E : List A) : Prop := ∀ U, O.Lap U → ∀ X Y, E ≠ X ++ wpow U O.d ++ Y

theorem pref_pref (g : G) : O.Pref (O.pref g) := by
  unfold Pref
  rw [O.ev_pref]

variable {O}

theorem Pref.eq {w : List A} (h : O.Pref w) : O.pref (S.ev w) = w := h

/-- Two preferred words with the same value are equal. -/
theorem Pref.unique {u v : List A} (hu : O.Pref u) (hv : O.Pref v) (h : S.ev u = S.ev v) :
    u = v := by
  rw [← hu.eq, ← hv.eq, h]

/-- A preferred word with a known value is the preferred word of that value. -/
theorem Pref.eq_pref {u : List A} (hu : O.Pref u) {g : G} (h : S.ev u = g) : O.pref g = u := by
  rw [← h]
  exact hu

theorem Pref.inv {w : List A} (h : O.Pref w) : O.Pref (S.winv w) := by
  unfold Pref
  rw [S.ev_winv, O.pref_inv, h.eq]

theorem Pref.eq_nil {w : List A} (h : O.Pref w) (e : S.ev w = 1) : w = [] := by
  have := h.eq
  rw [e, O.pref_one] at this
  exact this.symm

/-- Coverage for three preferred words that form a triangle. -/
theorem Pref.cover {w u v P U T : List A} (hw : O.Pref w) (hu : O.Pref u) (hv : O.Pref v)
    (e : S.ev w = S.ev u * S.ev v) (hU : O.Lap U) (d : w = P ++ wpow U O.d ++ T) :
    (∃ x U' R, U = x :: U' ∧ u = P ++ x :: R) ∨
    (∃ U' y L, U = U' ++ [y] ∧ v = L ++ y :: T) := by
  have h := O.cover (S.ev u) (S.ev v) P U T hU (by rw [← e, hw.eq, d]; rfl)
  rw [hu.eq, hv.eq] at h
  exact h

theorem Pref.deep {w u v P U T : List A} (hw : O.Pref w) (hu : O.Pref u) (hv : O.Pref v)
    (e : S.ev w = S.ev u * S.ev v) (hU : Deep O.pref O.d U) (d : w = P ++ wpow U O.d ++ T) :
    (∃ x U' R, U = x :: U' ∧ u = (P ++ U) ++ x :: R) ∨
    (∃ U' y L, U = U' ++ [y] ∧ v = L ++ y :: T) := by
  have h := hU (S.ev u) (S.ev v) P T (by rw [← e, hw.eq, d])
  rw [hu.eq, hv.eq] at h
  exact h

/-- A block with one spare copy on each side behaves like a mark
one lap shorter. The direction choice can be made separately for
each lap. -/
theorem Pref.backDeep {w u v P U T : List A} (hw : O.Pref w) (hu : O.Pref u) (hv : O.Pref v)
    (e : S.ev w = S.ev u * S.ev v) (backward : Deep O.pref O.d (S.winv U))
    (d : w = P ++ wpow U O.d ++ T) :
    (∃ x U' R, U = x :: U' ∧ u = P ++ x :: R) ∨
    (∃ U' y L, U = U' ++ [y] ∧ v = L ++ y :: (U ++ T)) := by
  · have val : S.ev (S.winv w) = S.ev (S.winv v) * S.ev (S.winv u) := by
      rw [S.ev_winv, e, mul_inv_rev, S.ev_winv, S.ev_winv]
    have rev : S.winv w = S.winv T ++ wpow (S.winv U) O.d ++ S.winv P := by
      rw [d, S.winv_append, S.winv_append, S.winv_wpow, List.append_assoc]
    rcases hw.inv.deep hv.inv hu.inv val backward rev with ⟨x, R, B, hx, h⟩ | ⟨R, y, B, hy, h⟩
    · right
      refine ⟨S.winv R, S.bar x, S.winv B, ?_, ?_⟩
      · have h₁ := congrArg S.winv hx
        rwa [S.winv_winv, S.winv_cons] at h₁
      · have h₁ := congrArg S.winv h
        rw [S.winv_winv, S.winv_append, S.winv_cons, S.winv_append, S.winv_winv, S.winv_winv] at h₁
        rw [h₁, List.append_assoc, List.singleton_append]
    · left
      refine ⟨S.bar y, S.winv R, S.winv B, ?_, ?_⟩
      · have h₁ := congrArg S.winv hy
        rwa [S.winv_winv, S.winv_append, S.winv_singleton, List.singleton_append] at h₁
      · have h₁ := congrArg S.winv h
        rw [S.winv_winv, S.winv_append, S.winv_cons, S.winv_winv] at h₁
        rw [h₁, List.append_assoc, List.singleton_append]

theorem Pref.eitherDeep {w u v P U T : List A} (hw : O.Pref w) (hu : O.Pref u) (hv : O.Pref v)
    (e : S.ev w = S.ev u * S.ev v) (hU : O.Lap U)
    (d : w = P ++ wpow U O.d ++ T) (pre : (∃ B, P = B ++ U) ∨ Deep O.pref O.d (S.winv U)) :
    (∃ x U' R, U = x :: U' ∧ u = P ++ x :: R) ∨
    (∃ U' y L, U = U' ++ [y] ∧ v = L ++ y :: (U ++ T)) := by
  rcases pre with pre | back
  · rcases O.direction U hU with forward | backward
    · obtain ⟨B, rfl⟩ := pre
      apply hw.deep hu hv e forward
      rw [d]
      unfold Old.d
      conv => lhs; rw [wpow_succ']
      conv => rhs; rw [wpow_succ]
      simp only [List.append_assoc]
    · exact hw.backDeep hu hv e backward d
  · exact hw.backDeep hu hv e back d

theorem Pref.splice {U P T Q T' : List A} (hU : O.Lap U)
    (h1 : O.Pref (P ++ wpow U O.d ++ T)) (h2 : O.Pref (Q ++ wpow U O.d ++ T'))
    {k : Nat} (hk : O.d ≤ k) : O.Pref (P ++ wpow U k ++ T') :=
  O.splice U P T Q T' hU h1 h2 k hk

/-- A lap whose mark occurs is not its own inverse: two more laps would not change
the value. -/
theorem Pref.winv_ne {U P T : List A} (h : O.Pref (P ++ wpow U O.d ++ T)) (hU : O.Lap U) :
    S.winv U ≠ U := by
  intro he
  have h1 := Pref.splice hU h h (k := O.d + 2) (by omega)
  have h2 : S.ev (wpow U 2) = 1 := by
    have h5 := congrArg S.ev he
    rw [S.ev_winv] at h5
    rw [wpow_succ, wpow_succ, wpow_zero, List.append_nil, S.ev_append]
    calc S.ev U * S.ev U = (S.ev U)⁻¹ * S.ev U := by rw [h5]
      _ = 1 := inv_mul _
  have h3 := h1.unique h (by
    rw [wpow_add]
    simp only [S.ev_append]
    rw [h2, mul_one])
  have h4 := congrArg List.length h3
  simp only [List.length_append, length_wpow, Nat.add_mul] at h4
  have h6 : 0 < U.length := by
    cases U with
    | nil => exact absurd rfl (O.lap_ne _ hU)
    | cons _ _ => exact Nat.succ_pos _
  omega

end Old

end Paths
