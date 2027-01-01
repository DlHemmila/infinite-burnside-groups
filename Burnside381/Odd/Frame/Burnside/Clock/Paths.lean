import Burnside381.Odd.Frame.Burnside.Clock.Trace
import Burnside381.Odd.Frame.Burnside.Clock.Agreement
import Burnside381.Odd.Frame.Burnside.Clock.Rounding

set_option autoImplicit false

/-!
# The tree of the paths from one end of a line

For a line `X` of a scene the paths from its backward end form a `Clock.Tree` (`tree`): the directed
lines are the other current lines in both directions, the destinations are the points and the
ends of these lines.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type}

open Words (Per)

/-- Two readings of one word agree where they overlap. -/
theorem mid {f g : Int → A} {A₁ C₁ A₂ C₂ : List A} {a₁ b₁ a₂ b₂ u₁ u₂ : Int} {k : Nat}
    (h : A₁ ++ sg f a₁ b₁ ++ C₁ = A₂ ++ sg g a₂ b₂ ++ C₂)
    (h1 : a₁ ≤ u₁) (h1' : u₁ + k ≤ b₁) (h2 : a₂ ≤ u₂) (h2' : u₂ + k ≤ b₂)
    (hl : (A₁.length : Int) + (u₁ - a₁) = A₂.length + (u₂ - a₂)) :
    seg f u₁ k = seg g u₂ k := by
  rw [sg_split f h1 (by omega : u₁ ≤ b₁), sg_split f (by omega : u₁ ≤ u₁ + k) h1',
    sg_split g h2 (by omega : u₂ ≤ b₂), sg_split g (by omega : u₂ ≤ u₂ + k) h2',
    sg_eq_seg, sg_eq_seg] at h
  have h3 : (A₁ ++ sg f a₁ u₁) ++ (seg f u₁ k ++ (sg f (u₁ + k) b₁ ++ C₁)) =
      (A₂ ++ sg g a₂ u₂) ++ (seg g u₂ k ++ (sg g (u₂ + k) b₂ ++ C₂)) := by
    simpa only [List.append_assoc] using h
  have l1 := length_sg f h1
  have l2 := length_sg g h2
  obtain ⟨_, h4⟩ := List.append_inj h3 (by
    rw [List.length_append, List.length_append]
    omega)
  exact (List.append_inj h4 (by rw [length_seg, length_seg])).1

/-- Two sequences of one period that agree on a period agree everywhere. -/
theorem same_period {s t : Int → A} {p : Nat} (hp : 0 < p) (hs : Per s p) (ht : Per t p)
    (h : ∀ x : Int, 0 ≤ x → x < p → s x = t x) (x : Int) : s x = t x := by
  obtain ⟨y, k, h1, h2, h3⟩ := window (n := (p : Int)) (by omega) 0 x
  rw [h3, hs.add_mul, ht.add_mul]
  exact h y h1 (by omega)

theorem per_shift {s : Int → A} {p : Int} (h : Per s p) (c : Int) : Per (fun x => s (c + x)) p := by
  intro i
  show s (c + (i + p)) = s (c + i)
  rw [← Int.add_assoc]
  exact h (c + i)

theorem seg_get {s t : Int → A} {a b : Int} {k : Nat} (h : seg s a k = seg t b k) {x : Int}
    (h0 : 0 ≤ x) (h1 : x < k) : s (a + x) = t (b + x) := by
  have h2 := seg_inj h x.toNat (by omega)
  have e : ((x.toNat : Nat) : Int) = x := by omega
  rw [e] at h2
  exact h2

namespace Line

variable {ℓ m n : Line O} {c : Int}

/-- The overlap of two runs, as a common stretch. -/
theorem Run.overlap (ρ : Run ℓ m) (τ : Run ℓ n) (h : Agree ℓ m.rev.back n.rev.back c)
    {q : Int} (hs : ρ.s ≤ q) {x : Nat} (h1 : τ.σ ≤ ρ.at q) (h2 : ρ.at (q + x) ≤ c) :
    Runs m n q (τ.s + (ρ.at q - τ.σ)) x := by
  obtain ⟨j₀, hr⟩ := ρ.read (by omega : ρ.s ≤ q + x) h.symm h2
  obtain ⟨j, hj⟩ : ∃ j, j = j₀ + τ.j₁ + (τ.s + (ρ.at (q + x) - τ.σ)).toNat := ⟨_, rfl⟩
  obtain ⟨i₀, hr⟩ := hr j (by omega)
  let i := i₀ + ρ.i₁ + τ.i₁
  obtain ⟨T, f⟩ := hr i (by omega)
  obtain ⟨hle, w⟩ := τ.word i j (by omega) (by omega)
  have l1 := ρ.len i (by omega)
  have l2 := τ.len i (by omega)
  have hpj := n.pos_le j
  have hb : τ.s + (ρ.at q - τ.σ) + x ≤ -(n.pos j) := by
    unfold Run.at at hj ⊢
    omega
  have hl : ((ρ.U i).length : Int) + (q - ρ.s) =
      (τ.U i).length + (τ.s + (ρ.at q - τ.σ) - τ.s) := by
    unfold Run.at
    omega
  have hseg := mid (f.symm.trans w) hs (Int.le_refl _) (by omega) hb hl
  refine ⟨?_, hseg⟩
  -- the same vertex: the two prefixes are one word
  have hpre := f.symm.trans w
  rw [sg_split m.lab hs (by omega : q ≤ q + x),
    sg_split n.lab (by omega : τ.s ≤ τ.s + (ρ.at q - τ.σ)) (by omega)] at hpre
  have h3 : (ρ.U i ++ sg m.lab ρ.s q) ++ (sg m.lab q (q + x) ++ T) =
      (τ.U i ++ sg n.lab τ.s (τ.s + (ρ.at q - τ.σ))) ++
        (sg n.lab (τ.s + (ρ.at q - τ.σ)) (-(n.pos j)) ++ n.Z) := by
    simpa only [List.append_assoc] using hpre
  have l3 := length_sg m.lab hs
  have l4 := length_sg n.lab (by omega : τ.s ≤ τ.s + (ρ.at q - τ.σ))
  have h4 := (List.append_inj h3 (by
    rw [List.length_append, List.length_append]
    omega)).1
  rw [← ρ.src_at (i := i) (by omega) hs, h4, τ.src_at (i := i) (by omega) (by omega)]

end Line

theorem Dep.unique {ℓ : Line O} {s : Nat → G} {e e' : Int} (h : Dep ℓ s e) (h' : Dep ℓ s e') :
    e = e' := by
  obtain ⟨j₀, h⟩ := h
  obtain ⟨j₁, h'⟩ := h'
  obtain ⟨_, r⟩ := h (j₀ + j₁) (by omega)
  obtain ⟨_, r'⟩ := h' (j₀ + j₁) (by omega)
  exact (r.unique r').1

namespace Scene

variable (C : Scene R α)

/-- The directed current lines other than `X`. -/
def Dir (X : α) : Type := {n : Line O // ∃ Y, C.line Y ∧ Y ≠ X ∧ C.Way Y n}

/-- The destinations. -/
def Dest (X : α) : Type := {s : Nat → G // ∃ z, z ≠ X ∧ C.At z s}

variable {C} {X : α}

theorem Way.rev {Y : α} {n : Line O} (h : C.Way Y n) : C.Way Y n.rev := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · rw [Line.rev_rev]
    exact Or.inl rfl

theorem Way.cur {Y : α} {n : Line O} (h : C.Way Y n) (hY : C.line Y) : R.Cur n.V := by
  rcases h with rfl | rfl
  · exact C.cur Y hY
  · rw [Line.rev_V]
    exact R.cur_inv _ (C.cur Y hY)

def Dir.rev (n : C.Dir X) : C.Dir X :=
  ⟨n.1.rev, by
    obtain ⟨Y, h1, h2, h3⟩ := n.2
    exact ⟨Y, h1, h2, h3.rev⟩⟩

theorem Dir.rev_rev (n : C.Dir X) : n.rev.rev = n := Subtype.ext n.1.rev_rev

theorem Dir.cur (n : C.Dir X) : R.Cur n.1.V := by
  obtain ⟨Y, h1, _, h3⟩ := n.2
  exact h3.cur h1

theorem Dir.differ (hX : C.line X) (n : C.Dir X) : Line.Differ (C.ln X) n.1 := by
  obtain ⟨Y, h1, h2, h3⟩ := n.2
  have hd := C.differ X Y hX h1 (Ne.symm h2)
  rcases h3 with h | h
  · rw [h]
    exact hd
  · rw [h]
    exact hd.rev_right

theorem Dir.not_shift {m n : C.Dir X} (h : m ≠ n) (s : Int) : ¬ Line.Shift m.1 n.1 s := by
  obtain ⟨Y, l1, _, w1⟩ := m.2
  obtain ⟨Y', l2, _, w2⟩ := n.2
  by_cases hY : Y = Y'
  · subst hY
    rcases w1 with a | a <;> rcases w2 with b | b
    · exact absurd (Subtype.ext (a.trans b.symm)) h
    · rw [a, b]
      exact R.not_shift_rev _ s
    · have hb : n.1 = m.1.rev := by rw [a, b, Line.rev_rev]
      rw [hb]
      exact R.not_shift_rev _ s
    · exact absurd (Subtype.ext (a.trans b.symm)) h
  · have hd := C.differ Y Y' l1 l2 hY
    rcases w1 with a | a <;> rcases w2 with b | b <;> rw [a, b]
    · exact hd.1 s
    · exact hd.2 s
    · exact hd.rev_left.1 s
    · exact hd.rev_left.2 s

/-- The forward end of a directed line. -/
def Dir.e (n : C.Dir X) : C.Dest X :=
  ⟨n.1.rev.back, by
    obtain ⟨Y, h1, h2, h3⟩ := n.2
    exact ⟨Y, h2, h3.at_end C h1⟩⟩

theorem Dir.e_rev (n : C.Dir X) : n.rev.e.1 = n.1.back := by
  show n.1.rev.rev.back = n.1.back
  rw [Line.rev_rev]

noncomputable def Dir.run (hX : C.line X) (n : C.Dir X) : Line.Run (C.ln X) n.1 :=
  Classical.choice (Line.exists_run (n.differ hX))

theorem Dest.dep (hX : C.line X) (s : C.Dest X) : ∃ e, Dep (C.ln X) s.1 e := by
  obtain ⟨z, h1, h2⟩ := s.2
  exact C.dep_exists hX h1 h2

theorem Dir.birth (hX : C.line X) (n : C.Dir X) :
    ∃ b, ∀ c, Line.Agree (C.ln X) n.e.1 n.rev.e.1 c ↔ c ≤ b := by
  obtain ⟨e, he⟩ := n.e.dep hX
  obtain ⟨e', he'⟩ := n.rev.e.dep hX
  obtain ⟨c, hc⟩ := Line.agree_low he he'
  refine exists_last (fun _ _ h hc => h.mono hc) hc (hi := (n.run hX).at ((n.run hX).q + O.d * n.1.p)) ?_
  rw [n.e_rev]
  exact (n.run hX).early

/-- The coordinate of the birth. -/
noncomputable def Dir.b (hX : C.line X) (n : C.Dir X) : Int := (n.birth hX).choose

theorem Dir.b_spec (hX : C.line X) (n : C.Dir X) (c : Int) :
    Line.Agree (C.ln X) n.e.1 n.rev.e.1 c ↔ c ≤ n.b hX := (n.birth hX).choose_spec c

theorem Dir.b_rev (hX : C.line X) (n : C.Dir X) : n.rev.b hX = n.b hX := by
  have e : n.rev.rev.e.1 = n.e.1 := congrArg (fun m : C.Dir X => m.e.1) n.rev_rev
  have a1 := (n.rev.b_spec hX _).mpr (Int.le_refl _)
  rw [e] at a1
  have a2 := (n.b_spec hX _).mp a1.symm
  have a3 := ((n.b_spec hX _).mpr (Int.le_refl _)).symm
  rw [← e] at a3
  have a4 := (n.rev.b_spec hX _).mp a3
  omega

namespace Vis

theorem seg_power (n : Line O) {q : Int} (hq : n.Phase q) (k : Nat) :
    seg n.lab q (k * n.p) = wpow n.V k := by
  obtain ⟨u, hu⟩ := id hq
  have e : q = 0 + u * n.p := by omega
  rw [e, seg_per n.per, seg_pow n.per]
  rfl

/-- A whole lap of a line is on no other line with a lap that is not longer. -/
theorem one_lap (hX : C.line X) (l n : C.Dir X) {c i : Int} (hne : l ≠ n) (hp : n.1.p ≤ l.1.p)
    (h : Line.Agree (C.ln X) l.e.1 n.e.1 c) (hi : 0 ≤ i)
    (h1 : (n.run hX).σ ≤ (l.run hX).at (l.run hX).q + i * l.1.p)
    (h2 : (l.run hX).at (l.run hX).q + (i + 1) * l.1.p ≤ c) : False := by
  have hq := (l.run hX).q_phase.add i
  have hip : (0 : Int) ≤ i * l.1.p := Int.mul_nonneg hi (by omega)
  have hs := (l.run hX).q_ge
  rw [Int.add_mul, Int.one_mul] at h2
  have hr := (l.run hX).overlap (n.run hX) h (q := (l.run hX).q + i * l.1.p) (x := l.1.p)
    (by omega) (by unfold Line.Run.at at h1 ⊢; omega) (by unfold Line.Run.at at h2 ⊢; omega)
  obtain ⟨c', hc'⟩ : ∃ c', c' = (n.run hX).s + ((l.run hX).at ((l.run hX).q + i * l.1.p) -
    (n.run hX).σ) := ⟨_, rfl⟩
  rw [← hc'] at hr
  obtain ⟨hv, hl⟩ := hr
  have hpl := l.1.p_pos
  have hpn := n.1.p_pos
  by_cases he : n.1.p = l.1.p
  · -- one period: the lines are the same
    have hs1 := per_shift l.1.per ((l.run hX).q + i * l.1.p)
    have hs2 := per_shift n.1.per c'
    rw [he] at hs2
    have hall := same_period hpl hs1 hs2 (fun x h0 h1 => seg_get hl h0 h1)
    have hrun : Line.Runs l.1 n.1 ((l.run hX).q + i * l.1.p) c' (l.1.p + n.1.p) :=
      ⟨hv, seg_congr (fun j _ => hall j)⟩
    exact Dir.not_shift hne _ hrun.shift
  · -- a shorter one is a border
    obtain ⟨r, hr⟩ : ∃ r, l.1.p = n.1.p + r := ⟨l.1.p - n.1.p, by omega⟩
    have hV : l.1.V = seg n.1.lab c' l.1.p := by
      have h3 := seg_power l.1 hq 1
      rw [Nat.one_mul, wpow_succ, wpow_zero, List.append_nil] at h3
      rw [← h3, hl]
    have c1 : l.1.V = seg n.1.lab c' r ++ seg n.1.lab (c' + r) n.1.p := by
      have e : l.1.p = r + n.1.p := by omega
      rw [hV, e, seg_add]
    have c2 : l.1.V = seg n.1.lab c' n.1.p ++ seg n.1.lab c' r := by
      have h4 := seg_per n.1.per c' 1 r
      rw [Int.one_mul] at h4
      rw [hV, hr, seg_add, h4]
    exact R.unbordered l.1.V l.1.lapV _ _ _ (seg_ne_nil _ _ (by omega)) (seg_ne_nil _ _ hpn) c1 c2

end Vis

/-- Required uniformly over all observers, so translation does not change it. -/
def Synchronized (C : Scene R α) : Prop :=
  ∀ (X : α) (l : C.line X) (m n : C.Dir X) (i : Int), m ≠ n → (O.d : Int) ≤ i →
    Line.Agree (C.ln X) m.e.1 n.e.1 ((m.run l).at (m.run l).q + (i + 2 * O.e) * m.val.p) →
    (m.run l).at (m.run l).q + i * m.val.p ≤ n.b l

/-- The tree of the paths from the backward end of `X`. -/
noncomputable def tree (hX : C.line X) : Clock.Tree (C.Dir X) (C.Dest X) where
  d := O.d
  d_pos := by have := O.d_pos; omega
  d_three := by have := O.e_pos; unfold Old.d; omega
  d_two := by have := O.e_pos; unfold Old.d; omega
  p_rev := fun _ => rfl
  one := fun l n _ _ ne hp => Vis.one_lap hX l n ne (by omega)
  agree := fun s t c => Line.Agree (C.ln X) s.1 t.1 c
  refl := fun s c => Line.Agree.refl _ s.1 c
  symm := fun _ _ _ h => h.symm
  trans := fun _ _ _ _ h h' => h.trans h'
  mono := fun _ _ _ _ h hc => h.mono hc
  e := Dir.e
  rev := Dir.rev
  p := fun n => n.1.p
  a := fun n => (n.run hX).at (n.run hX).q
  σ := fun n => (n.run hX).σ
  b := fun n => n.b hX
  p_pos := fun n => by have := n.1.p_pos; omega
  start := fun n => by
    have := (n.run hX).q_ge
    unfold Line.Run.at
    omega
  birth := fun n c => n.b_spec hX c
  b_rev := fun n => n.b_rev hX
  rev_rev := Dir.rev_rev
  early := by
    intro n
    have h1 := (n.b_spec hX _).mpr (Int.le_refl _)
    have h2 := (n.run hX).early
    apply Int.not_le.mp
    intro hle
    rw [n.e_rev] at h1
    apply h2
    refine h1.mono ?_
    unfold Line.Run.at at hle ⊢
    omega
  only := by
    intro m n c i hne h hi hs hc
    have hip : (0 : Int) ≤ i * m.1.p := Int.mul_nonneg hi (by omega)
    have hq := (m.run hX).q_ge
    rw [Int.add_mul] at hc
    refine (m.run hX).only (n.run hX) h ((m.run hX).q_phase.add i) (by omega)
      (fun c' => R.no_mark_on m.cur n.cur (Dir.not_shift hne) ((m.run hX).q_phase.add i)) ?_ ?_
    · unfold Line.Run.at at hs ⊢
      omega
    · unfold Line.Run.at at hc ⊢
      omega
  gap := by
    intro m n c i h hi hb hc hs
    have hip : (0 : Int) ≤ i * m.1.p := Int.mul_nonneg hi (by omega)
    have hq := (m.run hX).q_ge
    rw [Int.add_mul] at hc hs
    have h1 := (n.run hX).gap (m.run hX) h ((m.run hX).q_phase.add i) (by omega)
      (by unfold Line.Run.at at hc ⊢; omega) (by unfold Line.Run.at at hs ⊢; omega)
    rw [← n.e_rev] at h1
    have h2 := (n.b_spec hX _).mp h1
    unfold Line.Run.at at h2 hb
    omega
  inner := by
    intro m n c i h hi hb hc hs
    have hp := m.1.p_pos
    have hip : (m.1.p : Int) ≤ i * m.1.p :=
      by simpa only [Int.one_mul] using Int.mul_le_mul_of_nonneg_right hi
           (show (0 : Int) ≤ m.1.p by omega)
    have hq := (m.run hX).q_ge
    have he := O.e_pos
    have plus : ((O.e - 1 + 1 : Nat) : Int) = (O.d : Int) - 1 := by unfold Old.d; omega
    rw [Int.add_mul] at hc
    rw [Int.sub_mul, Int.add_mul, Int.one_mul] at hs
    have h1 := (n.run hX).gap_width (k := O.e - 1) (m.run hX) h
      ((m.run hX).q_phase.add i) (by omega)
      (by unfold Line.Run.at at hc ⊢; omega) (.inr ⟨by omega, by omega⟩)
      (by unfold Line.Run.at at hs ⊢; rw [plus, Int.sub_mul, Int.one_mul]; omega)
    rw [← n.e_rev] at h1
    have h2 := (n.b_spec hX _).mp h1
    unfold Line.Run.at at h2 hb
    omega
  D := fun s => (s.dep hX).choose
  dep := fun s t _ h hc => h.dep (s.dep hX).choose_spec (t.dep hX).choose_spec hc
  off := by
    intro n
    have h1 := (n.run hX).off (n.e.dep hX).choose_spec (fun c' q hq hr =>
      R.no_mark_on n.cur (C.cur X hX) (n.differ hX).symm.1 hq hr.symm)
    unfold Line.Run.at at h1 ⊢
    omega

section

variable (hX : C.line X) (d₀ : Nat) (J : Line O → Int) (hJ : ∀ n, (O.d : Int) ≤ J n)

/-- The two departures of `X` toward a line are less than `2 t` apart. -/
theorem ends_tight (hd : 0 < d₀) (n : C.Dir X) :
    (C.ln X).kap d₀ ((tree hX).D n.e) <
      (C.ln X).kap d₀ ((tree hX).D n.rev.e) +
        (((O.e : Int) + O.d) * ((d₀ : Int) * (C.ln X).p) + (C.ln X).p) := by
  have hdf := n.differ hX
  obtain ⟨e₁, R₁, j₁, _, h₁⟩ := hdf.ray_end
  obtain ⟨e₂, R₂, j₂, _, h₂⟩ := hdf.rev_right.ray_end
  have hc := (R.one_cost (C.deep X hX) hd (C.cur X hX) n.cur hdf h₁ h₂).1
  have d1 : (tree hX).D n.rev.e = e₁ := by
    apply Dep.unique (n.rev.e.dep hX).choose_spec
    rw [n.e_rev]
    exact ⟨j₁, fun j hj => ⟨_, h₁ j hj⟩⟩
  have d2 : (tree hX).D n.e = e₂ :=
    Dep.unique (n.e.dep hX).choose_spec ⟨j₂, fun j hj => ⟨_, h₂ j hj⟩⟩
  have hp := (C.ln X).p_pos
  rw [d1, d2]
  omega

end

end Scene
end Paths
