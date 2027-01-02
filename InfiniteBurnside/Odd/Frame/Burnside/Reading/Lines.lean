import InfiniteBurnside.Odd.Frame.Burnside.Reading.Translation

set_option autoImplicit false

/-!
# The scene of all points and all current lines

A current lap `U` whose mark occurs has a line through every vertex `g`, with
phase vertices `g Uᵏ`.  Of a lap and its inverse one is chosen as the direction
(`Pos`), the same everywhere, so that the directions are carried along by
translations.  A line of the scene is a chosen lap with a class of phase
vertices.

* `allScene`: the scene; `allScene_full`: it has all current lines.
* `act`, `act_moves`: the group acts on it.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-! ### A member of a class -/

noncomputable def pickRep {β : Type} {s : Setoid β} (q : Quotient s) : β :=
  Classical.choose (Quotient.exists_rep q)

theorem pickRep_eq {β : Type} {s : Setoid β} (q : Quotient s) : Quotient.mk s (pickRep q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

theorem pickRep_mk {β : Type} {s : Setoid β} (a : β) : s.r (pickRep (Quotient.mk s a)) a :=
  Quotient.exact (pickRep_eq (Quotient.mk s a))

/-! ### The vertices along a two-sided word -/

/-- The value of the word from `0` to `i`. -/
def vt (S : Gens G A) (w : Int → A) (i : Int) : G :=
  if 0 ≤ i then S.ev (seg w 0 i.toNat) else (S.ev (seg w i (-i).toNat))⁻¹

theorem vt_zero (S : Gens G A) (w : Int → A) : vt S w 0 = 1 := by
  unfold vt
  rw [if_pos (Int.le_refl 0)]
  rfl

theorem vt_step (S : Gens G A) (w : Int → A) (i : Int) :
    vt S w (i + 1) = vt S w i * S.gen (w i) := by
  unfold vt
  by_cases h : 0 ≤ i
  · rw [if_pos h, if_pos (by omega)]
    have e : (i + 1).toNat = i.toNat + 1 := by omega
    have e2 : (0 : Int) + (i.toNat : Int) = i := by omega
    rw [e, seg_succ', S.ev_append, S.ev_singleton, e2]
  · rw [if_neg h]
    have e : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
    rw [e, seg_succ, S.ev_cons]
    by_cases h1 : 0 ≤ i + 1
    · rw [if_pos h1]
      have e1 : (i + 1).toNat = 0 := by omega
      have e2 : (-(i + 1)).toNat = 0 := by omega
      rw [e1, e2]
      show (1 : G) = (S.gen (w i) * 1)⁻¹ * S.gen (w i)
      rw [mul_one, inv_mul]
    · rw [if_neg h1]
      group

/-- A walk is determined by its letters and one vertex. -/
theorem walk_ext {f g : Int → G} {lab : Int → A} (hf : ∀ i, f (i + 1) = f i * S.gen (lab i))
    (hg : ∀ i, g (i + 1) = g i * S.gen (lab i)) (h0 : f 0 = g 0) : ∀ i, f i = g i := by
  have up : ∀ k : Nat, f k = g k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [e, hf, hg, ih]
  have down : ∀ k : Nat, f (-(k : Int)) = g (-(k : Int)) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have e : -(k : Int) = -((k + 1 : Nat) : Int) + 1 := by omega
      rw [e, hf, hg] at ih
      exact mul_right_cancel ih
  intro i
  by_cases h : 0 ≤ i
  · have e : i = (i.toNat : Int) := by omega
    rw [e]
    exact up _
  · have e : i = -((-i).toNat : Int) := by omega
    rw [e]
    exact down _

theorem vt_move (S : Gens G A) {w : Int → A} {p : Nat} (h : Per w p) (k x : Int) :
    vt S w (k * p) * vt S w x = vt S w (x + k * p) := by
  refine walk_ext (S := S) (lab := w) (f := fun x => vt S w (k * p) * vt S w x)
    (g := fun x => vt S w (x + k * p)) ?_ ?_ ?_ x
  · intro i
    show vt S w (k * p) * vt S w (i + 1) = vt S w (k * p) * vt S w i * S.gen (w i)
    rw [vt_step, mul_assoc]
  · intro i
    show vt S w (i + 1 + k * p) = vt S w (i + k * p) * S.gen (w i)
    have e : i + 1 + k * (p : Int) = i + k * p + 1 := by omega
    rw [e, vt_step, h.add_mul]
  · show vt S w (k * p) * vt S w 0 = vt S w (0 + k * p)
    rw [vt_zero, mul_one, Int.zero_add]

/-! ### One direction for each line -/

/-- A lap and its inverse. -/
def dirSetoid (S : Gens G A) : Setoid (List A) where
  r := fun U V => U = V ∨ U = S.winv V
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro U V (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, S.winv_winv])
    · rintro U V W (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inr (by rw [h, h'])
      · exact Or.inl (by rw [h, h', S.winv_winv])

/-- The chosen direction. -/
noncomputable def pick (S : Gens G A) (U : List A) : List A :=
  pickRep (Quotient.mk (dirSetoid S) U)

theorem pick_or (S : Gens G A) (U : List A) : pick S U = U ∨ pick S U = S.winv U :=
  pickRep_mk (s := dirSetoid S) U

theorem pick_winv (S : Gens G A) (U : List A) : pick S (S.winv U) = pick S U := by
  unfold pick
  congr 1
  exact Quotient.sound (s := dirSetoid S) (Or.inr rfl)

def Pos (S : Gens G A) (U : List A) : Prop := pick S U = U

theorem pos_or (S : Gens G A) (U : List A) : Pos S U ∨ Pos S (S.winv U) := by
  rcases pick_or S U with h | h
  · exact Or.inl h
  · right
    unfold Pos
    rw [pick_winv]
    exact h

namespace Scene

variable {R : Ranks O}

/-- Use a direction with deep coverage, breaking ties only when both work. -/
def StrongPos (O : Old S) (U : List A) : Prop :=
  Deep O.pref O.d U ∧ (Deep O.pref O.d (S.winv U) → Pos S U)

theorem strong_or {U : List A} (lap : O.Lap U) :
    StrongPos O U ∨ StrongPos O (S.winv U) := by
  by_cases a : Deep O.pref O.d U
  · by_cases b : Deep O.pref O.d (S.winv U)
    · rcases pos_or S U with h | h
      · exact .inl ⟨a, fun _ => h⟩
      · exact .inr ⟨b, fun _ => h⟩
    · exact .inl ⟨a, fun c => (b c).elim⟩
  · refine .inr ⟨(O.direction _ lap).resolve_left a, ?_⟩
    rw [S.winv_winv]
    exact fun c => (a c).elim

def Good (R : Ranks O) (U : List A) : Prop :=
  R.Cur U ∧ (∃ P T, O.Pref (P ++ wpow U O.d ++ T)) ∧ StrongPos O U

variable (R) in
/-- A line with a marked phase vertex. -/
def Raw : Type := {U : List A // Good R U} × G

namespace Raw

variable (r : Raw R)

theorem ne : r.1.1 ≠ [] := O.lap_ne _ (R.cur_lap _ r.1.2.1)

/-- The letters. -/
noncomputable def w : Int → A := (exists_seq r.ne).choose

theorem w_per : Per r.w r.1.1.length := (exists_seq r.ne).choose_spec.1

theorem w_lap : seg r.w 0 r.1.1.length = r.1.1 := (exists_seq r.ne).choose_spec.2

/-- The line. -/
noncomputable def ln : Line O where
  vtx := fun i => r.2 * vt S r.w i
  lab := r.w
  p := r.1.1.length
  p_pos := by
    have := r.ne
    cases h : r.1.1 with
    | nil => exact absurd h this
    | cons _ _ => exact Nat.succ_pos _
  step := fun i => by rw [vt_step, mul_assoc]
  per := r.w_per
  lap := by rw [r.w_lap]; exact R.cur_lap _ r.1.2.1
  W := r.1.2.2.1.choose
  Z := r.1.2.2.1.choose_spec.choose
  cross := by rw [r.w_lap]; exact r.1.2.2.1.choose_spec.choose_spec

theorem ln_V : r.ln.V = r.1.1 := r.w_lap

theorem ln_vtx (x : Int) : r.ln.vtx x = r.2 * vt S r.w x := rfl

theorem ln_zero : r.ln.vtx 0 = r.2 := by rw [ln_vtx, vt_zero, mul_one]

/-- The same lap at another vertex. -/
def at_ (g : G) : Raw R := (r.1, g)

/-- Translates, with the phase vertex moved by `u` laps. -/
theorem trans (t g : G) (u : Int) (h : g = t * (r.2 * vt S r.w (u * r.1.1.length))) :
    Line.Trans t r.ln (r.at_ g).ln u where
  p := rfl
  lab := fun _ => rfl
  W := rfl
  Z := rfl
  vtx := fun x => by
    show g * vt S r.w x = t * (r.2 * vt S r.w (x + u * r.1.1.length))
    rw [← vt_move S r.w_per, h]
    simp only [mul_assoc]

end Raw

variable (R) in
/-- The phase vertices of one line. -/
def rawSetoid : Setoid (Raw R) where
  r := fun a b => a.1 = b.1 ∧ ∃ u : Int, b.2 = a.2 * vt S a.w (u * a.1.1.length)
  iseqv := by
    refine ⟨fun a => ⟨rfl, 0, ?_⟩, ?_, ?_⟩
    · rw [Int.zero_mul, vt_zero, mul_one]
    · rintro ⟨U, g⟩ ⟨V, h⟩ ⟨e, u, hu⟩
      have e' : U = V := e
      subst e'
      refine ⟨rfl, -u, ?_⟩
      have h1 := vt_move S (Raw.w_per (U, g)) u (-u * U.1.length)
      have e2 : -u * (U.1.length : Int) + u * U.1.length = 0 := by rw [Int.neg_mul]; omega
      rw [e2, vt_zero] at h1
      show g = h * _
      have h2 : h = g * vt S (Raw.w (U, g)) (u * U.1.length) := hu
      rw [h2, mul_assoc]
      show g = g * (vt S (Raw.w (U, g)) (u * U.1.length) *
        vt S (Raw.w (U, g)) (-u * U.1.length))
      rw [h1, mul_one]
    · rintro ⟨U, g⟩ ⟨V, h⟩ ⟨V', k⟩ ⟨e, u, hu⟩ ⟨e', u', hu'⟩
      have e1 : U = V := e
      have e2 : V = V' := e'
      subst e1 e2
      refine ⟨rfl, u' + u, ?_⟩
      have h1 := vt_move S (Raw.w_per (U, g)) u (u' * U.1.length)
      have h2 : h = g * vt S (Raw.w (U, g)) (u * U.1.length) := hu
      have h3 : k = h * vt S (Raw.w (U, g)) (u' * U.1.length) := hu'
      show k = g * vt S (Raw.w (U, g)) ((u' + u) * U.1.length)
      rw [Int.add_mul]
      have h4 : vt S (Raw.w (U, g)) (u * U.1.length) * vt S (Raw.w (U, g)) (u' * U.1.length) =
        vt S (Raw.w (U, g)) (u' * U.1.length + u * U.1.length) := h1
      rw [← h4, h3, h2, mul_assoc]

variable (R) in
/-- The points and the current lines. -/
inductive Obj : Type
  | point (g : G)
  | line (q : Quotient (rawSetoid R))

variable (r₀ : Raw R)

/-- The line of an object; for a point some line, never used. -/
noncomputable def objLn : Obj R → Line O
  | .point _ => r₀.ln
  | .line q => (pickRep q).ln

def objPt : Obj R → G
  | .point g => g
  | .line _ => 1

def IsLine : Obj R → Prop
  | .point _ => False
  | .line _ => True

theorem isLine_iff (z : Obj R) : IsLine z ↔ ∃ q, z = .line q := by
  cases z with
  | point g => exact ⟨fun h => h.elim, fun ⟨_, h⟩ => nomatch h⟩
  | line q => exact ⟨fun _ => ⟨q, rfl⟩, fun _ => trivial⟩

/-- Two lines with phase vertices that are one path are in one class. -/
theorem raw_shift {a b : Raw R} {s : Int} (h : Line.Shift a.ln b.ln s) :
    (rawSetoid R).r a b := by
  obtain ⟨hp, u, hu⟩ := R.shift_phase h
  have hV : a.1.1 = b.1.1 := by
    rw [← a.ln_V, ← b.ln_V]
    unfold Line.V
    rw [hp]
    apply seg_congr
    intro i _
    rw [h.2, hu, a.ln.per.add_mul]
  refine ⟨Subtype.ext hV, u, ?_⟩
  have h1 := h.1 0
  rw [b.ln_zero, Int.zero_add, hu] at h1
  exact h1

/-- A line of the scene is not the reverse of a line of the scene. -/
theorem raw_not_rev (a b : Raw R) (s : Int) : ¬ Line.Shift a.ln b.ln.rev s := by
  intro h
  obtain ⟨hp, u, hu⟩ := R.shift_phase h
  have hV : b.ln.rev.V = a.ln.V := by
    unfold Line.V
    rw [hp]
    apply seg_congr
    intro i _
    rw [h.2, hu, a.ln.per.add_mul]
  rw [b.ln.rev_V, b.ln_V, a.ln_V] at hV
  have h1 : pick S a.1.1 = a.1.1 := a.1.2.2.2.2 (by rw [← hV, S.winv_winv]; exact b.1.2.2.2.1)
  have h2 : pick S b.1.1 = b.1.1 := b.1.2.2.2.2 (by rw [hV]; exact a.1.2.2.2.1)
  rw [← hV, pick_winv, h2] at h1
  obtain ⟨P, T, hocc⟩ := b.1.2.2.1
  exact hocc.winv_ne (R.cur_lap _ b.1.2.1) h1.symm

/-- The scene of all points and current lines. -/
noncomputable def allScene : Scene R (Obj R) where
  line := IsLine
  ln := objLn r₀
  pt := objPt
  cur := by
    intro X hX
    obtain ⟨q, rfl⟩ := (isLine_iff X).mp hX
    show R.Cur (pickRep q).ln.V
    rw [Raw.ln_V]
    exact (pickRep q).1.2.1
  deep := by
    intro X hX
    obtain ⟨q, rfl⟩ := (isLine_iff X).mp hX
    show Deep O.pref O.d (pickRep q).ln.V
    rw [Raw.ln_V]
    exact (pickRep q).1.2.2.2.1
  differ := by
    intro X Y hX hY ne
    obtain ⟨q, rfl⟩ := (isLine_iff X).mp hX
    obtain ⟨q', rfl⟩ := (isLine_iff Y).mp hY
    refine ⟨fun s hs => ne ?_, fun s hs => raw_not_rev _ _ s hs⟩
    have h1 := raw_shift hs
    have h2 : q = q' := by
      rw [← pickRep_eq q, ← pickRep_eq q']
      exact Quotient.sound (s := rawSetoid R) h1
    rw [h2]

theorem allScene_full : (allScene r₀).Full := by
  -- a chosen lap at a vertex
  have key : ∀ (U : List A) (hg : Good R U) (g : G), ∃ (q : Quotient (rawSetoid R)) (x : Int),
      (pickRep q).ln.Phase x ∧ (pickRep q).ln.V = U ∧ (pickRep q).ln.vtx x = g := by
    intro U hg g
    obtain ⟨a, ha⟩ : ∃ a : Raw R, a = (⟨U, hg⟩, g) := ⟨_, rfl⟩
    refine ⟨Quotient.mk (rawSetoid R) a, ?_⟩
    have h := pickRep_mk (s := rawSetoid R) a
    obtain ⟨b, hb⟩ : ∃ b, b = pickRep (Quotient.mk (rawSetoid R) a) := ⟨_, rfl⟩
    rw [← hb] at h ⊢
    obtain ⟨h1, u, h2⟩ := h
    refine ⟨u * b.1.1.length, ⟨u, rfl⟩, ?_, ?_⟩
    · rw [b.ln_V, h1, ha]
    · rw [b.ln_vtx, ← h2, ha]
  intro U P T hU hocc g
  rcases strong_or (R.cur_lap U hU) with hpos | hpos
  · obtain ⟨q, x, h1, h2, h3⟩ := key U ⟨hU, ⟨P, T, hocc⟩, hpos⟩ g
    exact ⟨.line q, _, x, trivial, Or.inl rfl, h1, h2, h3⟩
  · have hocc' : O.Pref (S.winv T ++ wpow (S.winv U) O.d ++ S.winv P) := by
      have := hocc.inv
      rw [S.winv_append, S.winv_append, S.winv_wpow, ← List.append_assoc] at this
      exact this
    obtain ⟨q, x, h1, h2, h3⟩ := key (S.winv U) ⟨R.cur_inv _ hU, ⟨_, _, hocc'⟩, hpos⟩ g
    refine ⟨.line q, _, -x, trivial, Or.inr rfl, Line.rev_phase _ h1, ?_, ?_⟩
    · show (pickRep q).ln.rev.V = U
      rw [Line.rev_V, h2, S.winv_winv]
    · show (pickRep q).ln.rev.vtx (-x) = g
      rw [Line.rev_vtx, Int.neg_neg, h3]

/-! ### The action of the group -/

/-- The translate of a class. -/
def actLine (t : G) : Quotient (rawSetoid R) → Quotient (rawSetoid R) :=
  Quotient.lift (s := rawSetoid R) (fun a => Quotient.mk (rawSetoid R) (a.at_ (t * a.2))) (by
    rintro ⟨U, g⟩ ⟨V, h⟩ ⟨e, u, hu⟩
    have e' : U = V := e
    subst e'
    apply Quotient.sound (s := rawSetoid R)
    refine ⟨rfl, u, ?_⟩
    have h2 : h = g * vt S (Raw.w (U, g)) (u * U.1.length) := hu
    show t * h = t * g * vt S (Raw.w (U, g)) (u * U.1.length)
    rw [h2, mul_assoc])

/-- The action of `t` on the objects. -/
def act (t : G) : Obj R → Obj R
  | .point g => .point (t * g)
  | .line q => .line (actLine t q)

theorem act_one (z : Obj R) : act 1 z = z := by
  cases z with
  | point g => exact congrArg Obj.point (one_mul g)
  | line q =>
    refine congrArg Obj.line ?_
    induction q using Quotient.ind with
    | _ a =>
      show Quotient.mk (rawSetoid R) (a.at_ (1 * a.2)) = Quotient.mk (rawSetoid R) a
      rw [one_mul]
      rfl

theorem act_mul (t t' : G) (z : Obj R) : act t (act t' z) = act (t * t') z := by
  cases z with
  | point g => exact congrArg Obj.point (mul_assoc t t' g).symm
  | line q =>
    refine congrArg Obj.line ?_
    induction q using Quotient.ind with
    | _ a =>
      show Quotient.mk (rawSetoid R) (a.at_ (t * (t' * a.2))) =
        Quotient.mk (rawSetoid R) (a.at_ (t * t' * a.2))
      rw [mul_assoc]

theorem act_line_iff (t : G) (z : Obj R) : IsLine (act t z) ↔ IsLine z := by
  cases z <;> exact Iff.rfl

/-- The chosen line of the translate is the translate, with the phase vertex
moved by some laps. -/
theorem act_ln (t : G) (q : Quotient (rawSetoid R)) :
    ∃ u, Line.Trans t (pickRep q).ln (pickRep (actLine t q)).ln u := by
  obtain ⟨a, ha⟩ : ∃ a : Raw R, a = pickRep q := ⟨_, rfl⟩
  have hq : actLine t q = Quotient.mk (rawSetoid R) (a.at_ (t * a.2)) := by
    conv => lhs; rw [← pickRep_eq q, ← ha]
    rfl
  have h := (rawSetoid R).symm (pickRep_mk (s := rawSetoid R) (a.at_ (t * a.2)))
  rw [← hq] at h
  obtain ⟨b, hb⟩ : ∃ b : Raw R, b = pickRep (actLine t q) := ⟨_, rfl⟩
  rw [← hb] at h ⊢
  rw [← ha]
  obtain ⟨h1, u, h2⟩ := h
  obtain ⟨V, k⟩ := b
  have h1' : a.1 = V := h1
  subst h1'
  refine ⟨u, a.trans t k u ?_⟩
  have h3 : k = t * a.2 * vt S a.w (u * a.1.1.length) := h2
  rw [h3, mul_assoc]

theorem act_moves (t : G) : Moves (allScene r₀) t (act t) where
  line_iff := act_line_iff t
  inj := by
    intro z w h
    have h1 := congrArg (act t⁻¹) h
    rw [act_mul, act_mul, inv_mul, act_one, act_one] at h1
    exact h1
  surj := fun w => ⟨act t⁻¹ w, by rw [act_mul, mul_inv, act_one]⟩
  pt := by
    intro z hz
    cases z with
    | point g => rfl
    | line q => exact absurd trivial hz
  ln := by
    intro z hz
    cases z with
    | point g => exact hz.elim
    | line q => exact act_ln t q

end Scene

end Paths
