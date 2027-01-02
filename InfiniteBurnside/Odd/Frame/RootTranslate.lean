import InfiniteBurnside.Odd.Frame.RootCoordinate
import InfiniteBurnside.Odd.Frame.Jump
import InfiniteBurnside.Odd.Frame.Burnside.Reading.Translation

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The shift of a display in the real groups, part one

`lab_eq`, `way_eq`, `trans_of_vtx`: a line is determined by its lap and one phase vertex.
`splice_shift`: paths which pass a mark of `n` and paths which pass the translated mark agree
equally far.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line

/-- Two lines with one lap have the same letters. -/
theorem lab_eq {m n : Line O} (h : m.V = n.V) (x : Int) : m.lab x = n.lab x := by
  have hp : m.p = n.p := by rw [← m.length_V, h, n.length_V]
  have hn : Per n.lab (m.p : Int) := by rw [hp]; exact n.per
  refine same_period m.p_pos m.per hn (fun y h0 h1 => ?_) x
  have e : seg m.lab 0 m.p = seg n.lab 0 m.p := by
    have := h
    unfold V at this
    rw [← hp] at this
    exact this
  have := seg_get e (x := y) h0 (by omega)
  simpa only [Int.zero_add] using this

/-- Lines with one lap and one common phase vertex are shifts of each other. -/
theorem shift_of_vtx {m n : Line O} (h : m.V = n.V) {q q' : Int} (hq : m.Phase q)
    (hq' : n.Phase q') (hv : m.vtx q = n.vtx q') : Shift m n (q - q') := by
  apply Runs.shift
  refine ⟨hv, seg_congr (fun i _ => ?_)⟩
  rw [m.lab_phase hq, n.lab_phase hq', lab_eq h]

/-- Cut two words with a common beginning. -/
theorem take_beyond {P T T' : List A} {k r : Nat} (hk : k = P.length + r) :
    (P ++ T).take k = (P ++ T').take k ↔ T.take r = T'.take r := by
  subst hk
  rw [List.take_append, List.take_append]
  have e1 : P.length + r - P.length = r := by omega
  rw [e1, List.take_of_length_le (by omega : P.length ≤ P.length + r)]
  exact ⟨fun h => List.append_cancel_left h, fun h => by rw [h]⟩

variable {ℓ n n' : Line O} {s₁ s₂ : Nat → G} {t : G}

/-- A path that passes the first mark of the run on `n`, with a prefix that does not
depend on the destination. -/
theorem Run.first_mark (ρ : Run ℓ n) {s : Nat → G}
    (h : Agree ℓ s n.rev.back (ρ.at (ρ.q + O.d * n.p))) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ T,
      ℓ.far i (s j) = (ρ.U i ++ sg n.lab ρ.s ρ.q) ++ wpow n.V O.d ++ T := by
  have hs := ρ.q_ge
  obtain ⟨j₀, hr⟩ := ρ.read (by lomega : ρ.s ≤ ρ.q + O.d * n.p) h (Int.le_refl _)
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨i₀, hr⟩ := hr j hj
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨T, f⟩ := hr i hi
  exact ⟨T, by rw [f, ρ.split_mark ρ.q_phase hs]⟩

/-- Paths which pass a mark of `n` agree as far as the translated ones after the
translated mark. -/
theorem splice_shift (ρ : Run ℓ n) (τ : Run ℓ n') (hV : n'.V = n.V)
    (hv : n'.vtx τ.q = t * n.vtx ρ.q) {v c : Int} (hat : τ.at τ.q = ρ.at ρ.q + v)
    (h₁ : Agree ℓ s₁ n.rev.back (ρ.at (ρ.q + O.d * n.p)))
    (h₂ : Agree ℓ s₂ n.rev.back (ρ.at (ρ.q + O.d * n.p)))
    (hc : ρ.at (ρ.q + O.d * n.p) ≤ c) :
    Agree ℓ s₁ s₂ c ↔ Agree ℓ (fun j => t * s₁ j) (fun j => t * s₂ j) (c + v) := by
  have hs := ρ.q_ge
  have ht := τ.q_ge
  have hp : n'.p = n.p := by rw [← n'.length_V, hV, n.length_V]
  have lm : (wpow n.V O.d).length = O.d * n.p := by rw [length_wpow, n.length_V]
  have em : ((O.d * n.p : Nat) : Int) = O.d * n.p := Int.natCast_mul _ _
  -- the translated paths
  have far : ∀ s : Nat → G, Agree ℓ s n.rev.back (ρ.at (ρ.q + O.d * n.p)) →
      ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ T,
        ℓ.far i (s j) = ((ρ.U i ++ sg n.lab ρ.s ρ.q) ++ wpow n.V O.d) ++ T ∧
        ℓ.far i (t * s j) = ((τ.U i ++ sg n'.lab τ.s τ.q) ++ wpow n.V O.d) ++ T := by
    intro s h
    obtain ⟨j₀, r⟩ := ρ.first_mark h
    obtain ⟨j₁, r'⟩ := τ.first_mark (Agree.refl ℓ n'.rev.back _)
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨i₀, r⟩ := r j hj
    obtain ⟨i₁, r'⟩ := r' j₁ (Nat.le_refl _)
    refine ⟨i₀ + i₁ + ρ.i₁ + τ.i₁, fun i hi => ?_⟩
    obtain ⟨T, f⟩ := r i (by omega)
    obtain ⟨T', f'⟩ := r' i (by omega)
    refine ⟨T, f, ?_⟩
    have p := ℓ.far_pref i (s j)
    have p' := ℓ.far_pref i (n'.rev.back j₁)
    rw [f] at p
    rw [f', hV] at p'
    have q := Old.Pref.splice n.lapV p' p (Nat.le_refl O.d)
    apply ℓ.far_eq q
    have e1 := ρ.src_at (i := i) (by omega) hs
    have e2 := τ.src_at (i := i) (by omega) ht
    have e3 := O.ev_pref ((ℓ.back i)⁻¹ * s j)
    have e4 : O.pref ((ℓ.back i)⁻¹ * s j) = _ := f
    rw [e4, List.append_assoc, S.ev_append] at e3
    have e5 : S.ev ℓ.W * ((ℓ.vtx (ℓ.pos i))⁻¹ * (t * s j)) = (ℓ.back i)⁻¹ * (t * s j) := by
      unfold back; group
    rw [e5]
    apply mul_left_cancel (a := ℓ.back i)
    rw [mul_inv_left, List.append_assoc, S.ev_append, ← mul_assoc, e2, hv, ← e1, mul_assoc,
      mul_assoc, e3, mul_inv_left]
  obtain ⟨a₁, F₁⟩ := far s₁ h₁
  obtain ⟨a₂, F₂⟩ := far s₂ h₂
  have cut : ∀ i, ρ.i₁ + τ.i₁ + (-c).toNat + (-(c + v)).toNat ≤ i → ∃ r : Nat,
      ℓ.idx i c = ((ρ.U i ++ sg n.lab ρ.s ρ.q) ++ wpow n.V O.d).length + r ∧
      ℓ.idx i (c + v) = ((τ.U i ++ sg n'.lab τ.s τ.q) ++ wpow n.V O.d).length + r := by
    intro i hi
    have l1 := ρ.len_to (i := i) (by omega) hs
    have l2 := τ.len_to (i := i) (by omega) ht
    refine ⟨(c - ρ.at (ρ.q + O.d * n.p)).toNat, ?_, ?_⟩
    · rw [List.length_append (bs := wpow n.V O.d), lm]
      unfold idx
      unfold Run.at at *
      omega
    · rw [List.length_append (bs := wpow n.V O.d), lm]
      unfold idx
      unfold Run.at at *
      omega
  constructor
  · rintro ⟨j₀, H⟩
    refine ⟨j₀ + a₁ + a₂, fun j hj => ?_⟩
    obtain ⟨b₁, F₁⟩ := F₁ j (by omega)
    obtain ⟨b₂, F₂⟩ := F₂ j (by omega)
    obtain ⟨i₀, H⟩ := H j (by omega)
    refine ⟨i₀ + b₁ + b₂ + (ρ.i₁ + τ.i₁ + (-c).toNat + (-(c + v)).toNat), fun i hi => ?_⟩
    obtain ⟨T₁, x₁, y₁⟩ := F₁ i (by omega)
    obtain ⟨T₂, x₂, y₂⟩ := F₂ i (by omega)
    obtain ⟨r, k1, k2⟩ := cut i (by omega)
    have := H i (by omega)
    rw [x₁, x₂, take_beyond k1] at this
    show (ℓ.far i (t * s₁ j)).take _ = (ℓ.far i (t * s₂ j)).take _
    rw [y₁, y₂, take_beyond k2]
    exact this
  · rintro ⟨j₀, H⟩
    refine ⟨j₀ + a₁ + a₂, fun j hj => ?_⟩
    obtain ⟨b₁, F₁⟩ := F₁ j (by omega)
    obtain ⟨b₂, F₂⟩ := F₂ j (by omega)
    obtain ⟨i₀, H⟩ := H j (by omega)
    refine ⟨i₀ + b₁ + b₂ + (ρ.i₁ + τ.i₁ + (-c).toNat + (-(c + v)).toNat), fun i hi => ?_⟩
    obtain ⟨T₁, x₁, y₁⟩ := F₁ i (by omega)
    obtain ⟨T₂, x₂, y₂⟩ := F₂ i (by omega)
    obtain ⟨r, k1, k2⟩ := cut i (by omega)
    have : (ℓ.far i (t * s₁ j)).take _ = (ℓ.far i (t * s₂ j)).take _ := H i (by omega)
    rw [y₁, y₂, take_beyond k2] at this
    rw [x₁, x₂, take_beyond k1]
    exact this

end Line

namespace Scene

variable {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

/-- A directed line of the scene is determined by its lap and one phase vertex. -/
theorem way_eq {Y Y' : α} {m n : Line O} (lY : C.line Y) (lY' : C.line Y') (hm : C.Way Y m)
    (hn : C.Way Y' n) {s : Int} (h : Line.Shift m n s) : m = n := by
  by_cases hY : Y = Y'
  · subst hY
    rcases hm with a | a <;> rcases hn with b | b
    · rw [a, b]
    · rw [a, b] at h; exact absurd h (R.not_shift_rev _ s)
    · have hb : n = m.rev := by rw [a, b, Line.rev_rev]
      rw [hb] at h; exact absurd h (R.not_shift_rev _ s)
    · rw [a, b]
  · have hd := C.differ Y Y' lY lY' hY
    exfalso
    rcases hm with a | a <;> rcases hn with b | b <;> rw [a, b] at h
    · exact hd.1 s h
    · exact hd.2 s h
    · exact hd.rev_left.1 s h
    · exact hd.rev_left.2 s h

/-- The translate of a line, found by its lap and one phase vertex. -/
theorem trans_of_vtx {t : G} {f : α → α} (F : Moves C t f) {n n' : C.Dir X} (hV : n'.1.V = n.1.V)
    {q q' : Int} (hq : n.1.Phase q) (hq' : n'.1.Phase q') (hv : n'.1.vtx q' = t * n.1.vtx q) :
    ∃ u, Line.Trans t n.1 n'.1 u := by
  obtain ⟨Y, lY, _, wY⟩ := n.2
  obtain ⟨Y', lY', _, wY'⟩ := n'.2
  obtain ⟨u, T⟩ := F.ln Y lY
  have lf := (F.line_iff Y).mpr lY
  obtain ⟨m, u', wm, T'⟩ : ∃ (m : Line O) (u' : Int), C.Way (f Y) m ∧ Line.Trans t n.1 m u' := by
    rcases wY with e | e
    · exact ⟨C.ln (f Y), u, .inl rfl, by rw [e]; exact T⟩
    · exact ⟨(C.ln (f Y)).rev, -u, .inr rfl, by rw [e]; exact T.rev⟩
  have hm : m.V = n'.1.V := T'.V.trans hV.symm
  have pm : m.Phase (q + (-u') * m.p) := by
    have : m.Phase q := by
      obtain ⟨k, hk⟩ := hq
      exact ⟨k, by rw [T'.p]; exact hk⟩
    exact this.add _
  have e : m.vtx (q + (-u') * m.p) = n'.1.vtx q' := by
    rw [T'.vtx, hv, T'.p]
    congr 2
    rw [Int.neg_mul]; omega
  have := way_eq lf lY' wm wY' (Line.shift_of_vtx hm pm hq' e)
  exact ⟨u', by rw [← this]; exact T'⟩

/-- Two translates of one line are equal. -/
theorem trans_unique {t : G} {n a b : C.Dir X} {u u' : Int} (ha : Line.Trans t n.1 a.1 u)
    (hb : Line.Trans t n.1 b.1 u') : a = b := by
  obtain ⟨Y, lY, _, wY⟩ := a.2
  obtain ⟨Y', lY', _, wY'⟩ := b.2
  apply Subtype.ext
  refine way_eq lY lY' wY wY' (s := 0 + (-u) * a.1.p - (0 + (-u') * b.1.p))
    (Line.shift_of_vtx (ha.V.trans hb.V.symm) (a.1.phase_zero.add _) (b.1.phase_zero.add _) ?_)
  rw [ha.vtx, hb.vtx, ha.p, hb.p]
  congr 2
  rw [Int.neg_mul, Int.neg_mul]; omega

open Classical in
/-- Translation of the directed lines, as far as the translate is not `X`. -/
noncomputable def move (t : G) (n : C.Dir X) : C.Dir X :=
  if h : ∃ n' : C.Dir X, ∃ u, Line.Trans t n.1 n'.1 u then h.choose else n

theorem move_eq {t : G} {n n' : C.Dir X} {u : Int} (h : Line.Trans t n.1 n'.1 u) :
    move t n = n' := by
  have ex : ∃ n' : C.Dir X, ∃ u, Line.Trans t n.1 n'.1 u := ⟨n', u, h⟩
  unfold move
  rw [dif_pos ex]
  obtain ⟨u', h'⟩ := ex.choose_spec
  exact trans_unique h' h

end Scene
end Paths
