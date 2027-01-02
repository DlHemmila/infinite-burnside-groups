import InfiniteBurnside.Even.Signal
import InfiniteBurnside.Even.ThueMorse

/-!
# The clock

The signals of an object `z` on `X` are the lines with 27 laps on the common end `Pi X z`, in the order of their places. Each of them has a gate (`gt`): 46 laps if it is
overhanging (`Overhang`), and otherwise 27 or 39 laps by the Thue-Morse sequence. `Ps` says that it is passed.

The value of a line `V` (`Vl`) comes from the last line that both ends of `V` see and at least one of them passes. If there is none, it is the mean of the two positions.
The reading of `z` (`Rd`) is the value of the last signal that `z` passes, and the position of `z` if there is none.
-/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- A line with a larger period begins earlier and still runs after eight laps of `U`. -/
def Overhang (X : ℤ → S.E) (t : ℤ → Option S.E) (U : ℤ → S.E) (a : ℤ) : Prop :=
  ∃ W b, Sg X t W b ∧ b < a ∧ per U < per W ∧ On t W b (a + 8 * per U)

/-- The earlier lines with the same period that count for the gate. -/
def Ct (X : ℤ → S.E) (t : ℤ → Option S.E) (r : ℕ) (a : ℤ) : Set ℤ :=
  {b | b < a ∧ (∃ W, Sg X t W b ∧ per W = r ∧ ¬ Overhang X t W b) ∧ ∀ W' b', Sg X t W' b' → b < b' → b' < a → per W' ≤ r}

/-- The gate. -/
noncomputable def gt (X : ℤ → S.E) (t : ℤ → Option S.E) (U : ℤ → S.E) (a : ℤ) : ℤ :=
  if Overhang X t U a then 46 else if EWords.tm (Ct X t (per U) a).ncard then 39 else 27

def Ps (X : ℤ → S.E) (t : ℤ → Option S.E) (U : ℤ → S.E) (a : ℤ) : Prop := Sg X t U a ∧ On t U a (a + gt X t U a * per U)

/-- Both ends of `V` see `U`. -/
def Cs (X V U : ℤ → S.E) (a : ℤ) : Prop := Sg X (Pi X (.nd V)) U a ∧ Sg X (Pi X (.nd (rvl V))) U a

/-- Both ends of `V` see `U`, and one of them passes it. -/
def Pb (X V U : ℤ → S.E) (a : ℤ) : Prop := Cs X V U a ∧ (Ps X (Pi X (.nd V)) U a ∨ Ps X (Pi X (.nd (rvl V))) U a)

/-- `v` is the value of the line `V`. -/
inductive Vl (X : ℤ → S.E) : (ℤ → S.E) → ℤ → Prop
  | ini (V : ℤ → S.E) : (∀ U a, ¬ Pb X V U a) → Vl X V (bt X (.nd V) + bt X (.nd (rvl V)))
  | nx (V U : ℤ → S.E) (a v : ℤ) : Pb X V U a → (∀ U' a', Pb X V U' a' → a' ≤ a) → Vl X U v → Vl X V v

/-- On finite signal lists this is the last passed value (or twice the base).
The stable-tail formulation also allows prefix transfer for arbitrary ok objects. -/
def Rd (X : ℤ → S.E) (z : Obj S) (v : ℤ) : Prop :=
  (∃ U a, Ps X (Pi X z) U a ∧ (∀ U' a', Ps X (Pi X z) U' a' → a < a' → Vl X U' v) ∧ Vl X U v) ∨ ((∀ U a, ¬ Ps X (Pi X z) U a) ∧ v = 2 * bt X z)

variable {X : ℤ → S.E} {t t' : ℤ → Option S.E} {f f' U V W : ℤ → S.E} {a a' b e r v v' : ℤ} {z z' : Obj S}

theorem gt_cases : gt X t U a = 27 ∨ gt X t U a = 39 ∨ gt X t U a = 46 := by unfold gt; split <;> [simp; (split <;> simp)]

theorem gt_mul (X : ℤ → S.E) (t : ℤ → Option S.E) (U : ℤ → S.E) (a : ℤ) :
    gt X t U a * per U = 27 * per U ∨ gt X t U a * per U = 39 * per U ∨ gt X t U a * per U = 46 * per U := by
  rcases gt_cases (X := X) (t := t) (U := U) (a := a) with h | h | h <;> rw [h] <;> simp

theorem ps_46 (h : Sg X t U a) (h' : On t U a (a + 46 * per U)) : Ps X t U a :=
  ⟨h, h'.mono le_rfl (by have := gt_mul X t U a; omega)⟩

/-! The gate depends only on the path up to the first 27 laps. -/
theorem sg_loc (R : Rules S n) (ht : ∀ q < e, t' q = t q) (hU : Sg X t U a) (he : a + 27 * per U ≤ e) (hb : b ≤ a) :
    Sg X t' W b ↔ Sg X t W b := by
  have pU := hU.1.1.pos
  have key : ∀ {t t' : ℤ → Option S.E}, (∀ q < e, t' q = t q) → Sg X t U a → Sg X t W b → Sg X t' W b := by
    intro t t' ht hU h
    have pW := h.1.1.pos
    rcases lt_or_eq_of_le hb with c | c
    · have := (sg_two R h hU c h.2.2.1).2
      exact h.loc (by omega) ht
    · subst c; rw [sg_eq R h hU]; exact hU.loc he ht
  exact ⟨key (fun q hq => (ht q hq).symm) (hU.loc he ht), key ht hU⟩

theorem ov_loc (R : Rules S n) (ht : ∀ q < e, t' q = t q) (hU : Sg X t U a) (he : a + 27 * per U ≤ e) (hb : b ≤ a) (hW : Sg X t W b) :
    Overhang X t' W b ↔ Overhang X t W b := by
  have pU := hU.1.1.pos
  have pW := hW.1.1.pos
  have l : b + 8 * per W ≤ e := by
    rcases lt_or_eq_of_le hb with c | c
    · have := (sg_two R hW hU c hW.2.2.1).2; omega
    · subst c; rw [sg_eq R hW hU]; omega
  constructor <;> rintro ⟨Z, c, h1, h2, h3, h4⟩
  · exact ⟨Z, c, (sg_loc R ht hU he (by omega)).mp h1, h2, h3, fun q h5 h6 => by rw [← ht q (by omega)]; exact h4 q h5 h6⟩
  · exact ⟨Z, c, (sg_loc R ht hU he (by omega)).mpr h1, h2, h3, fun q h5 h6 => by rw [ht q (by omega)]; exact h4 q h5 h6⟩

theorem gt_loc (R : Rules S n) (ht : ∀ q < e, t' q = t q) (hU : Sg X t U a) (he : a + 27 * per U ≤ e) : gt X t' U a = gt X t U a := by
  have h1 := ov_loc R ht hU he le_rfl hU
  have h2 : Ct X t' (per U) a = Ct X t (per U) a := by
    ext b
    constructor
    · rintro ⟨k1, ⟨W, k2, k3, k4⟩, k5⟩
      have k2' := (sg_loc R ht hU he k1.le).mp k2
      exact ⟨k1, ⟨W, k2', k3, fun h => k4 ((ov_loc R ht hU he k1.le k2').mpr h)⟩, fun W' b' k6 k7 k8 =>
        k5 W' b' ((sg_loc R ht hU he k8.le).mpr k6) k7 k8⟩
    · rintro ⟨k1, ⟨W, k2, k3, k4⟩, k5⟩
      exact ⟨k1, ⟨W, (sg_loc R ht hU he k1.le).mpr k2, k3, fun h => k4 ((ov_loc R ht hU he k1.le k2).mp h)⟩, fun W' b' k6 k7 k8 =>
        k5 W' b' ((sg_loc R ht hU he k8.le).mp k6) k7 k8⟩
  unfold gt; rw [h2]; simp only [h1]

/-! Uniqueness -/
theorem Vl.uniq (R : Rules S n) (h : Vl X V v) : ∀ {v'}, Vl X V v' → v = v' := by
  induction h with
  | ini V h =>
    intro v' h'
    cases h' with
    | ini _ _ => rfl
    | nx _ U a _ k _ _ => exact (h U a k).elim
  | nx V U a v k m _ ih =>
    intro v' h'
    cases h' with
    | ini _ k' => exact (k' U a k).elim
    | nx _ U' a' _ k' m' h' =>
      have : a = a' := le_antisymm (m' U a k) (m U' a' k')
      subst this
      have : U = U' := sg_eq R k.1.1 k'.1.1
      subst this; exact ih h'

theorem Rd.uniq (R : Rules S n) {v v' : ℤ} (h : Rd X z v) (h' : Rd X z v') : v = v' := by
  rcases h with ⟨U, a, k, m, h⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨U', a', k', m', h'⟩ | ⟨h', rfl⟩
  · rcases lt_trichotomy a a' with ha | ha | ha
    · exact (m U' a' k' ha).uniq R h'
    · subst ha
      have := sg_eq R k.1 k'.1
      subst this; exact h.uniq R h'
    · exact h.uniq R (m' U a k ha)
  · exact (h' U a k).elim
  · exact (h U' a' k').elim
  · rfl

/-- The last one of a bounded family. -/
theorem last_of {P : (ℤ → S.E) → ℤ → Prop} {Q : ℤ} (hQ : ∀ U a, P U a → a ≤ Q) : (∀ U a, ¬ P U a) ∨ ∃ U a, P U a ∧ ∀ U' a', P U' a' → a' ≤ a := by
  by_cases h : ∃ U a, P U a
  · right
    obtain ⟨m, ⟨U, h1⟩, hm⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ U, P U m) ⟨Q, fun m hm => by obtain ⟨U, h⟩ := hm; exact hQ U m h⟩
      (by obtain ⟨U, a, h⟩ := h; exact ⟨a, U, h⟩)
    exact ⟨U, m, h1, fun U' a' h' => hm a' ⟨U', h'⟩⟩
  · left; push_neg at h; exact h

theorem run_tr (R : Rules S n) (ht : ∀ q < e, t' q = t q) (h : Sg X t f a) (h' : Sg X t f' a') (hl : a < a')
    (he : a' + 27 * per f' ≤ e) (y : ℤ) : On t' f a y ↔ On t f a y := by
  have p' := h'.1.1.pos
  constructor
  · intro h1
    by_contra hc
    have : e < y := by
      by_contra hy; exact hc (fun q h2 h3 => by rw [← ht q (by omega)]; exact h1 q h2 h3)
    have := (sg_two R h h' hl (e := e) (fun q h2 h3 => by rw [← ht q h3]; exact h1 q h2 (by omega))).2
    omega
  · intro h1 q h2 h3
    have := (sg_two R h h' hl h1).2
    rw [ht q (by omega)]; exact h1 q h2 h3

end EB
