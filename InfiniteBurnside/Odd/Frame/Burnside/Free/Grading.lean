import InfiniteBurnside.Odd.Frame.Burnside.Free.Laps

set_option autoImplicit false

/- Recursion on the length of a circle. At each length take a mark of
   greatest already assigned grade, if one exists, and enclose it. Use the
   predicate of the orbit as the key for choice, so rotation and reversal
   cannot choose different answers. -/
namespace Paths.Free
open Odd (Word)
variable [T₀ : Turns]
abbrev Key := Word → Prop
abbrev Table := Word → Word × Nat

def Hit (c : Key) (f : Table) (u : Word) (i : Nat) : Prop :=
  ∃ z v, c v ∧ Domain z ∧ z.length < v.length ∧
    (u = (f z).1 ∨ u = rev (f z).1) ∧ i = (f z).2 ∧
    u.length = z.length ∧ i < u.length ∧ Bare u ∧
    ∃ j x y, wpow v j = x ++ wpow u (T₀.f+3) ++ y

def Design (c : Key) (f : Table) (w : Word) (j : Nat) : Prop :=
  c w ∧ Bare w ∧ j < w.length ∧
  (∀ u i, Hit c f u i → i < j) ∧
  (0 < j → ∃ u i x y, Hit c f u i ∧ j = i + 1 ∧ w = x ++ wpow u (T₀.f+3) ++ y)

private theorem maximum (p : Nat → Prop) {n : Nat} (ex : ∃ i, p i)
    (b : ∀ i, p i → i < n) : ∃ i, p i ∧ ∀ j, p j → j ≤ i := by
  induction n with
  | zero => obtain ⟨i, h⟩ := ex; exact False.elim (Nat.not_lt_zero i (b i h))
  | succ n ih =>
    by_cases h : p n
    · exact ⟨n, h, fun j hj => Nat.le_of_lt_succ (b j hj)⟩
    exact ih fun i hi => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (b i hi)) (by
      intro e; exact h (e ▸ hi))

variable {u v w : Word}

theorem design_exists (d : Domain v) (f : Table) :
    ∃ p : Word × Nat, Design (Same v) f p.1 p.2 := by
  by_cases h : ∃ i u, Hit (Same v) f u i
  · have bound : ∀ i, (∃ u, Hit (Same v) f u i) → i < v.length := by
      rintro i ⟨u, z, t, e, _, l, _, _, p, q, _⟩
      have := e.len
      omega
    obtain ⟨i, ⟨u, g⟩, top⟩ := maximum _ h bound
    have saved := g
    obtain ⟨z, t, e, _, l, _, _, p, q, b, k, x, y, m⟩ := g
    have hv := e.len
    obtain ⟨w, r, bw, hx⟩ := wrap (d.move e) (T₀.f+2) (.inl (by omega : u.length < t.length))
      (List.length_pos_iff.mp (by omega)) b m
    have hw := r.len
    obtain ⟨a, c, ec⟩ := hx
    refine ⟨(w, i + 1), e.trans (.inl r), bw, ?_, ?_, ?_⟩
    · change i + 1 < w.length; omega
    · exact fun U j jh => Nat.lt_succ_of_le (top j ⟨U, jh⟩)
    · exact fun _ => ⟨u, i, a, c, saved, rfl, ec⟩
  obtain ⟨w, r, b⟩ := some_bare d
  exact ⟨(w, 0), .inl r, b, (d.move (.inl r)).pos, fun u i e => False.elim (h ⟨i, u, e⟩),
    fun p => False.elim (Nat.lt_irrefl 0 p)⟩

noncomputable def pick (c : Key) (f : Table) : Word × Nat :=
  open Classical in
  if h : ∃ p : Word × Nat, Design c f p.1 p.2 then h.choose else ([], 0)

noncomputable def config (v : Word) : Word × Nat :=
  pick (Same v) (fun z => if _ : z.length < v.length then config z else ([], 0))
termination_by v.length

noncomputable def before (n : Nat) : Table :=
  fun z => if z.length < n then config z else ([], 0)

theorem step_cfg (v : Word) : config v = pick (Same v) (before v.length) := by
  rw [config]
  unfold before
  congr 1

theorem Same.cfg (h : Same u v) : config u = config v := by
  rw [step_cfg u, step_cfg v, h.eq, h.len]

theorem spec (d : Domain v) :
    Design (Same v) (before v.length) (config v).1 (config v).2 := by
  rw [step_cfg]
  have e := design_exists d (before v.length)
  unfold pick
  rw [dif_pos e]
  exact e.choose_spec

def Lap (v : Word) := Domain v ∧ (v = (config v).1 ∨ v = rev (config v).1)
noncomputable def grade (v : Word) := (config v).2

theorem Lap.choose (d : Domain v) : Lap (config v).1 := by
  have h := (spec d).1
  exact ⟨d.move h, Or.inl (congrArg Prod.fst h.cfg)⟩

theorem Lap.flip (h : Lap v) : Lap (rev v) := by
  refine ⟨h.1.move (.inv _), ?_⟩
  rw [←(Same.inv v).cfg]
  rcases h.2 with h | h
  · exact .inr (congrArg rev h)
  · exact .inl ((congrArg rev h).trans (rev_rev _))

theorem Lap.bare (h : Lap v) : Bare v := by
  have b := (spec h.1).2.1
  rcases h.2 with h | h
  · exact h.symm ▸ b
  · exact h.symm ▸ b.inv

theorem Lap.unique (h : Lap u) (k : Lap v) (r : Rot u v) : u = v := by
  have e := Same.cfg (.inl r)
  have j := h.2
  rw [e] at j
  have bad : v = rev u → u = v := by
    intro p
    exact False.elim (h.1.directed (p ▸ r))
  rcases j with j | j <;> rcases k.2 with g | g
  · exact j.trans g.symm
  · exact bad (g.trans (congrArg rev j.symm))
  · exact bad (g.trans ((rev_rev _).symm.trans (congrArg rev j.symm)))
  · exact j.trans g.symm

theorem rises (a : Lap u) (b : Lap v) (l : u.length < v.length)
    {k : Nat} {x y : Word} (e : wpow v k = x ++ wpow u (T₀.f+3) ++ y) : grade u < grade v := by
  have g := spec a.1
  have low : grade u < u.length := Nat.lt_of_lt_of_le g.2.2.1 (Nat.le_of_eq g.1.len.symm)
  apply (spec b.1).2.2.2.1 u
  refine ⟨u, v, .refl _, a.1, l, ?_, ?_, rfl, low, a.bare, k, x, y, e⟩
  · simpa only [before, if_pos l] using a.2
  · simp only [before, if_pos l, grade]

theorem prior (a : Lap v) (p : 0 < grade v) :
    ∃ u x y, Lap u ∧ grade v = grade u + 1 ∧ v = x ++ wpow u (T₀.f+3) ++ y := by
  obtain ⟨u, i, x, y, ⟨z, t, h, d, l, g, ei, _⟩, m, e⟩ := (spec a.1).2.2.2.2 p
  have lt := Nat.lt_of_lt_of_le l (Nat.le_of_eq h.len.symm)
  simp only [before, if_pos lt] at g ei
  have base := Lap.choose d
  have q := (spec d).1
  have us : Same z u ∧ Lap u := by
    rcases g with g | g
    · rw [g]; exact ⟨q, base⟩
    · rw [g]; exact ⟨q.trans (.inv _), base.flip⟩
  have c : grade v = grade u + 1 := by unfold grade; rw [m, ei, ← us.1.cfg]
  rcases a.2 with r | r
  · exact ⟨u, x, y, us.2, c, r.trans e⟩
  refine ⟨rev u, rev y, rev x, us.2.flip, ?_, ?_⟩
  · unfold grade; rw [←(Same.inv u).cfg]; exact c
  have f : rev (wpow u (T₀.f+3)) = wpow (rev u) (T₀.f+3) := S.winv_wpow _ _
  rw [r, e, rev_add, rev_add, f, List.append_assoc]

theorem no_fold {v : Word} (h : Red v) (e : v = rev v) : v = [] := by
  cases ev : v with
  | nil => rfl
  | cons a w =>
    rw [ev] at h e
    by_cases ne : w = []
    · subst w
      exact False.elim (opposite a (List.cons.inj e).1.symm)
    obtain ⟨b, p, rfl⟩ := split_last ne
    rw [rev_cons, rev_add, rev_cons] at e
    have eq : a = Odd.opp b ∧ p ++ [b] = rev p ++ [Odd.opp a] := List.cons.inj e
    have k := (List.append_inj eq.2 (rev_len p).symm).1
    have n := no_fold h.tail.left k
    subst p
    exact False.elim (h.1 ((congrArg Odd.opp eq.1).trans (twice _)))
termination_by v.length
decreasing_by rw [ev]; simp; omega

def first : Old S := tree Lap (fun _ h => h.1.ne) (fun _ h => h.flip)
noncomputable def grading : Grades first where
  ht := grade
  clean := by
    intro P T Q h e
    have r : Red (P ++ T ++ Q) := reduced h
    exact no_fold r.left.right e
  rev := fun u _ => (congrArg Prod.snd (Same.inv u).cfg).symm
  bare := fun _ h => Lap.bare h
  phase := fun x y a b => Lap.unique a b ⟨x, y, rfl, rfl⟩
  shorter := fun _ _ a b eq lt _ _ _ e => Nat.ne_of_lt (rises a b lt e) eq
  prev := fun _ => prior

end Paths.Free

/- A shortest word whose positive power is conjugate to z gives a
   primitive, cyclically reduced circle with both orientations distinct. -/
namespace Paths.Free
open Odd (Word Letter)
variable [T₀ : Turns]

variable {u v : Word} {z : FG}

theorem separated (h : Red v) (ne : v ≠ []) : ¬ Rot v (rev v) := by
  rintro ⟨x, y, rfl, e⟩
  rw [rev_add] at e
  obtain ⟨ey, ex⟩ := List.append_inj e (rev_len y)
  exact ne (by rw [no_fold h.left ex.symm, no_fold h.right ey.symm]; rfl)

theorem red_circle (ne : v ≠ []) (h : ∀ w, Rot v w → Red w) : Red (v ++ v) := by
  have d := h v (Rot.refl v)
  cases v with
  | nil => contradiction
  | cons a w =>
    by_cases nw : w = []
    · subst w; exact ⟨opposite _, d⟩
    obtain ⟨b, p, rfl⟩ := split_last nw
    have c : Red ((p ++ [b]) ++ [a]) := h _ ⟨[a], p ++ [b], rfl, rfl⟩
    rw [List.append_assoc] at c
    have e := Red.join (u := a :: p) (v := [b]) (w := [a]) d c.right (by simp)
    have t := Red.join (u := (a :: (p ++ [b]))) (v := [a]) (w := p ++ [b]) e d (by simp)
    rw [List.append_assoc] at t
    exact t

def Represents (z : FG) (v : Word) : Prop :=
  ∃ a m, 0 < m ∧ z * a = a * gpow (S.ev v) m

theorem Represents.base (z : FG) : Represents z z.val :=
  ⟨1, 1, by decide, by rw [pref_ev, gpow, gpow, one_mul]⟩

theorem Represents.rot (h : Represents z v) (r : Rot v u) : Represents z u := by
  obtain ⟨x, y, rfl, rfl⟩ := r
  obtain ⟨a, m, hm, e⟩ := h
  have k : S.ev (x ++ y) * S.ev x = S.ev x * S.ev (y ++ x) := by
    rw [S.ev_append, S.ev_append, mul_assoc]
  exact ⟨a * S.ev x, m, hm, by rw [← mul_assoc, e, mul_assoc, gp_swap k, ← mul_assoc]⟩

theorem Represents.flip (h : Represents z v) : Represents z⁻¹ (rev v) := by
  obtain ⟨a, m, hm, e⟩ := h
  have ev : S.ev (rev v) = (S.ev v)⁻¹ := S.ev_winv _
  refine ⟨a, m, hm, ?_⟩
  rw [ev, gp_inv]
  apply mul_left_cancel (a := z)
  rw [mul_inv_left, ← mul_assoc, e, mul_assoc, mul_inv, mul_one]

theorem Represents.short {k : Nat} (h : Represents z (wpow v k)) (ne : z ≠ 1) : Represents z v := by
  obtain ⟨a, m, hm, e⟩ := h
  rw [S.ev_wpow, gp_mul] at e
  refine ⟨a, m * k, ?_, e⟩
  apply Nat.pos_of_ne_zero
  intro q
  rw [q, gpow, mul_one] at e
  exact ne (mul_right_cancel (e.trans (one_mul a).symm))

def Minimal (z : FG) (v : Word) : Prop :=
  Represents z v ∧ ∀ w, Represents z w → v.length ≤ w.length

theorem min_root (z : FG) : ∃ v, Minimal z v := by
  obtain ⟨j, _, _, ⟨v, ev, d⟩, lo⟩ :=
    Words.exists_least (fun i => ∃ v : Word, (v.length : Int) = i ∧ Represents z v)
      (lo := 0) (hi := z.val.length) (by omega) ⟨z.val, rfl, Represents.base z⟩
  refine ⟨v, d, fun w h => ?_⟩
  exact Nat.le_of_not_lt fun k => lo w.length (by omega) (by omega) ⟨w, rfl, h⟩

theorem Minimal.move (h : Minimal z v) (r : Rot v u) : Minimal z u :=
  ⟨h.1.rot r, fun t d => r.len ▸ h.2 t d⟩

theorem Minimal.flip (h : Minimal z v) : Minimal z⁻¹ (rev v) := by
  refine ⟨h.1.flip, fun w k => ?_⟩
  have a := k.flip
  rw [inv_inv] at a
  simpa only [rev_len] using (show (rev v).length ≤ (rev w).length by
    rw [rev_len v]; exact h.2 _ a)

theorem Minimal.red (h : Minimal z v) : Red v := by
  have t := h.1
  obtain ⟨a, m, hm, e⟩ := t
  have k := h.2 (S.ev v).val ⟨a, m, hm, by rw [pref_ev]; exact e⟩
  exact (lower v).2 (Nat.le_antisymm (lower v).1 k)

theorem Minimal.good (h : Minimal z v) (ne : z ≠ 1) :
    v ≠ [] ∧ ¬ Rot v (rev v) ∧ ∀ x k, v = wpow x k → v.length ≤ x.length := by
  have r : v ≠ [] := by
    intro e
    obtain ⟨a, m, _, f⟩ := h.1
    rw [e, S.ev_nil, gp_unit, mul_one] at f
    exact ne (mul_right_cancel (f.trans (one_mul a).symm))
  exact ⟨r, separated h.red r, fun x k e => h.2 x ((show Represents z (wpow x k) from
    e ▸ h.1).short ne)⟩

theorem Minimal.domain (h : Minimal z v) (ne : z ≠ 1) : Domain v := by
  intro u e
  rcases e with e | e
  · exact (h.move e).good ne
  apply (h.flip.move e).good
  intro a
  exact ne (by simpa only [inv_inv, inv_one] using congrArg (fun y : FG => y⁻¹) a)

theorem period_tree (n : Nat) : first.Periods n := by
  intro z hz
  have ne : z ≠ 1 := fun h => hz (by rw [h, gp_unit])
  obtain ⟨v, m⟩ := min_root z
  have d := m.domain ne
  obtain ⟨u, r, h⟩ : ∃ u, Rot v u ∧ Lap u := by
    rcases (spec d).1 with r | r
    · exact ⟨_, r, Lap.choose d⟩
    exact ⟨_, by simpa only [rev_rev] using r.inv, (Lap.choose d).flip⟩
  have j := m.move r
  have sq := red_circle h.1.ne fun _ k => (j.move k).red
  obtain ⟨a, k, p, e⟩ := j.1
  refine ⟨u, [], [], a, k, h, ?_, p, e⟩
  change (S.ev ([] ++ wpow u (T₀.f+3) ++ [])).val = [] ++ wpow u (T₀.f+3) ++ []
  rw [List.nil_append, List.append_nil]
  exact fixed (sq.powers h.1.ne (T₀.f+3))

end Paths.Free
