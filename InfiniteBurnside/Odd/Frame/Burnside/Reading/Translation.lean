import InfiniteBurnside.Odd.Frame.Burnside.Reading.Comparison
import InfiniteBurnside.Odd.Frame.Burnside.Reading.Matching

set_option autoImplicit false

/-!
# Translations carry the coordinates along

`Trans t ℓ m u`: the line `m` is the translate of `ℓ` by `t`, with the phase
vertex moved by `u` laps.  `Moves C t f`: the map `f` of the objects of a scene
is the action of `t`.

`Moves.value`: the assigned value of `f z` on `f X` is the value of `z` on `X`
up to `u` laps, where `u` is the change of the phase vertex of `X`.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line

structure Trans (t : G) (ℓ m : Line O) (u : Int) : Prop where
  p : m.p = ℓ.p
  lab : ∀ x, m.lab x = ℓ.lab x
  W : m.W = ℓ.W
  Z : m.Z = ℓ.Z
  vtx : ∀ x, m.vtx x = t * ℓ.vtx (x + u * ℓ.p)

variable {t : G} {ℓ m n n' : Line O} {u u' : Int} {s w : Nat → G} {c : Int}

namespace Trans

theorem rev (h : Trans t ℓ m u) : Trans t ℓ.rev m.rev (-u) where
  p := h.p
  lab := fun x => by rw [m.rev_lab, ℓ.rev_lab, h.lab]
  W := by rw [m.rev_W, ℓ.rev_W, h.Z]
  Z := by rw [m.rev_Z, ℓ.rev_Z, h.W]
  vtx := fun x => by
    rw [m.rev_vtx, ℓ.rev_vtx, ℓ.rev_p, h.vtx]
    have e : -x + u * (ℓ.p : Int) = -(x + -u * ℓ.p) := by
      rw [Int.neg_mul]
      omega
    rw [e]

theorem pos (h : Trans t ℓ m u) (i : Nat) : m.pos i = ℓ.pos i := by
  unfold Line.pos
  rw [h.p]

theorem pos_move (h : Trans t ℓ m u) {i i' : Nat} (hi : (i' : Int) = i - u) :
    m.pos i + u * ℓ.p = ℓ.pos i' := by
  rw [h.pos]
  unfold Line.pos
  rw [hi, Int.sub_mul]
  omega

theorem back (h : Trans t ℓ m u) {i i' : Nat} (hi : (i' : Int) = i - u) :
    m.back i = t * ℓ.back i' := by
  unfold Line.back
  rw [h.vtx, h.pos_move hi, h.W, mul_assoc]

theorem far (h : Trans t ℓ m u) {i i' : Nat} (hi : (i' : Int) = i - u) (z : G) :
    m.far i (t * z) = ℓ.far i' z := by
  unfold Line.far
  rw [h.back hi]
  congr 1
  group

theorem idx (h : Trans t ℓ m u) {i i' : Nat} (hi : (i' : Int) = i - u) (c : Int) :
    m.idx i c = ℓ.idx i' (c + u * ℓ.p) := by
  have := h.pos_move hi
  unfold Line.idx
  rw [h.W]
  congr 1
  omega

/-- Agreement is carried along. -/
theorem agree (h : Trans t ℓ m u) :
    Agree m (fun j => t * s j) (fun j => t * w j) c ↔ Agree ℓ s w (c + u * ℓ.p) := by
  constructor
  · rintro ⟨j₀, H⟩
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨i₀, H⟩ := H j hj
    refine ⟨i₀ + (-u).toNat, fun i' hi' => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Nat, (i' : Int) = i - u := ⟨(i' + u).toNat, by omega⟩
    have h1 := H i (by omega)
    rw [h.idx hi, h.far hi, h.far hi] at h1
    exact h1
  · rintro ⟨j₀, H⟩
    refine ⟨j₀, fun j hj => ?_⟩
    obtain ⟨i₀, H⟩ := H j hj
    refine ⟨i₀ + u.toNat, fun i hi => ?_⟩
    obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i - u := ⟨(i - u).toNat, by omega⟩
    rw [h.idx hi', h.far hi', h.far hi']
    exact H i' (by omega)

theorem dep (h : Trans t ℓ m u) {e : Int} (hd : Dep ℓ s e) :
    Dep m (fun j => t * s j) (e - u * ℓ.p) := by
  obtain ⟨j₀, hd⟩ := hd
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨R, hR⟩ := hd j hj
  obtain ⟨i₀, hr⟩ := hR.reads
  have hlab : ∀ x, ℓ.lab (x + u * ℓ.p) = m.lab x := fun x => by rw [h.lab, ℓ.per.add_mul]
  refine ⟨R, ?_, i₀ + u.toNat, fun i hi => ?_⟩
  · intro x R' hx hc
    apply hR.stop x R' hx
    rw [hc, ← hlab]
    congr 1
    omega
  · obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i - u := ⟨(i - u).toNat, by omega⟩
    obtain ⟨l, f⟩ := hr i' (by omega)
    have hp := h.pos_move hi'
    refine ⟨by omega, ?_⟩
    rw [h.far hi', f, h.W]
    congr 2
    have e1 : ℓ.pos i' = m.pos i + u * ℓ.p := hp.symm
    have e2 : e = e - u * ℓ.p + u * ℓ.p := by omega
    rw [e1]
    conv => lhs; rw [e2]
    rw [sg_per ℓ.per]
    unfold sg
    exact seg_congr (fun x _ => (h.lab _).symm)

theorem sg_lab (h : Trans t ℓ m u) (lo hi : Int) : sg m.lab lo hi = sg ℓ.lab lo hi := by
  unfold sg
  exact seg_congr (fun x _ => h.lab _)

theorem V (h : Trans t ℓ m u) : m.V = ℓ.V := by
  unfold Line.V
  rw [h.p]
  exact seg_congr (fun x _ => h.lab _)

theorem phase (h : Trans t ℓ m u) {q : Int} (hq : m.Phase q) : ℓ.Phase (q + u * ℓ.p) := by
  obtain ⟨k, hk⟩ := hq
  exact ⟨k + u, by rw [hk, h.p, Int.add_mul]⟩

theorem rev_back (h : Trans t n n' u') {j j' : Nat} (hj : (j' : Int) = j + u') :
    n'.rev.back j = t * n.rev.back j' := by
  apply h.rev.back
  omega

/-- The run on a translate, along the paths from a translate. -/
theorem run (h : Trans t ℓ m u) (h' : Trans t n n' u') (ρ : Run ℓ n) :
    ∃ ρ' : Run m n', ρ'.s = ρ.s - u' * n.p ∧ ρ'.σ = ρ.σ - u * ℓ.p := by
  have hsg : ∀ x : Int, sg n'.lab (ρ.s - u' * n.p) (x - u' * n.p) = sg n.lab ρ.s x := by
    intro x
    rw [h'.sg_lab]
    have e1 : ρ.s - u' * n.p = ρ.s + (-u') * n.p := by rw [Int.neg_mul]; omega
    have e2 : x - u' * n.p = x + (-u') * n.p := by rw [Int.neg_mul]; omega
    rw [e1, e2, sg_per n.per]
  refine ⟨{
    s := ρ.s - u' * n.p
    σ := ρ.σ - u * ℓ.p
    U := fun i => ρ.U ((i : Int) - u).toNat
    i₁ := ρ.i₁ + u.toNat
    j₁ := ρ.j₁ + (-u').toNat
    len := ?_
    word := ?_
    last := ?_
    src := ?_
    mark := ?_ }, rfl, rfl⟩
  · intro i hi
    obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i - u := ⟨(i - u).toNat, by omega⟩
    have e : ((i : Int) - u).toNat = i' := by omega
    have := ρ.len i' (by omega)
    have := h.pos_move hi'
    rw [e, h.W]
    omega
  · intro i j hi hj
    obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i - u := ⟨(i - u).toNat, by omega⟩
    obtain ⟨j', hj'⟩ : ∃ j' : Nat, (j' : Int) = j + u' := ⟨(j + u').toNat, by omega⟩
    have e : ((i : Int) - u).toNat = i' := by omega
    obtain ⟨l, w⟩ := ρ.word i' j' (by omega) (by omega)
    have hp : -(n'.pos j) = -(n.pos j') - u' * n.p := by
      rw [h'.pos]
      unfold Line.pos
      rw [hj', Int.add_mul]
      omega
    refine ⟨by omega, ?_⟩
    rw [h'.rev_back hj', h.far hi', w, e, hp, hsg, h'.Z]
  · intro i hi
    obtain ⟨L, x, h1, h2⟩ := ρ.last ((i : Int) - u).toNat (by omega)
    refine ⟨L, x, h1, ?_⟩
    rw [h'.lab]
    have e : ρ.s - u' * (n.p : Int) - 1 = ρ.s - 1 + (-u') * n.p := by rw [Int.neg_mul]; omega
    rw [e, n.per.add_mul]
    exact h2
  · intro i hi
    obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i - u := ⟨(i - u).toNat, by omega⟩
    have e : ((i : Int) - u).toNat = i' := by omega
    have e2 : ρ.s - u' * (n.p : Int) + u' * n.p = ρ.s := by omega
    show m.back i * S.ev (ρ.U ((i : Int) - u).toNat) = _
    rw [e, h.back hi', mul_assoc, ρ.src i' (by omega), h'.vtx, e2]
  · intro i q P T hi hq hw hs
    obtain ⟨i', hi'⟩ : ∃ i' : Nat, (i' : Int) = i - u := ⟨(i - u).toNat, by omega⟩
    have e : ((i : Int) - u).toNat = i' := by omega
    rw [h'.V] at hw
    obtain ⟨a, b⟩ := ρ.mark i' (q + u' * n.p) P T (by omega) (h'.phase hq) hw (by
      apply mul_left_cancel (a := t)
      rw [← mul_assoc, ← h'.vtx, hs, h.back hi'])
    refine ⟨by omega, ?_⟩
    show P = ρ.U ((i : Int) - u).toNat ++ _
    have e3 : q = q + u' * n.p - u' * n.p := by omega
    rw [e, b]
    congr 1
    conv => rhs; rw [e3]
    rw [hsg]

end Trans

/-- The run is determined by the two lines. -/
theorem Run.unique (ρ τ : Run ℓ n) : ρ.s = τ.s ∧ ρ.σ = τ.σ := by
  have key : ∀ ρ τ : Run ℓ n, ρ.σ - ρ.s = τ.σ - τ.s ∧ ¬ ρ.s < τ.s := by
    intro ρ τ
    let i := ρ.i₁ + τ.i₁
    let j := ρ.j₁ + τ.j₁
    obtain ⟨l1, w1⟩ := ρ.word i j (by omega) (by omega)
    obtain ⟨l2, w2⟩ := τ.word i j (by omega) (by omega)
    have n1 := ρ.len i (by omega)
    have n2 := τ.len i (by omega)
    have w := List.append_cancel_right (w1.symm.trans w2)
    have hl := congrArg List.length w
    rw [List.length_append, List.length_append] at hl
    have m1 := length_sg n.lab l1
    have m2 := length_sg n.lab l2
    refine ⟨by omega, fun hlt => ?_⟩
    rw [sg_split n.lab (Int.le_of_lt hlt) l2, ← List.append_assoc] at w
    have h1 := List.append_cancel_right w
    obtain ⟨L, x, hL, hne⟩ := τ.last i (by omega)
    rw [hL, sg_snoc n.lab hlt, ← List.append_assoc] at h1
    have h2 := (List.append_inj' h1 rfl).2
    injection h2 with h2
    exact hne h2.symm
  have a := key ρ τ
  have b := key τ ρ
  omega

theorem Run.at_q (h : Trans t ℓ m u) (h' : Trans t n n' u') (ρ : Run ℓ n) (τ : Run m n') :
    τ.at τ.q = ρ.at ρ.q - u * ℓ.p := by
  obtain ⟨ρ', e1, e2⟩ := h.run h' ρ
  obtain ⟨f1, f2⟩ := τ.unique ρ'
  have hq : τ.q = ρ.q - u' * n.p := by
    have a1 := n.up_spec ρ.s
    have a2 := n'.up_spec τ.s
    have b1 := n'.up_le (i := τ.s) (u := n.up ρ.s - u') (by rw [h'.p, Int.sub_mul]; omega)
    have b2 := n.up_le (i := ρ.s) (u := n'.up τ.s + u') (by
      rw [h'.p] at a2
      rw [Int.add_mul]
      omega)
    rw [h'.p] at b1
    rw [Int.sub_mul] at b1
    rw [Int.add_mul] at b2
    unfold Run.q
    rw [h'.p]
    omega
  unfold Run.at
  omega

/-- The far points of a translate and the translated far points are read alike. -/
theorem Run.stable (τ : Run m n') (h' : Trans t n n' u') (c : Int) :
    Agree m n'.rev.back (fun j => t * n.rev.back j) c := by
  refine ⟨τ.j₁ + u'.toNat + (-u').toNat + (τ.s + (c - τ.σ)).toNat + τ.s.toNat, fun j hj => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Nat, (j : Int) = k + u' := ⟨(j - u').toNat, by omega⟩
  refine ⟨τ.i₁, fun i hi => ?_⟩
  obtain ⟨l1, w1⟩ := τ.word i j hi (by omega)
  obtain ⟨l2, w2⟩ := τ.word i k hi (by omega)
  show (m.far i (n'.rev.back j)).take _ = (m.far i (t * n.rev.back j)).take _
  rw [← h'.rev_back hk, w1, w2]
  have p1 := n'.pos_le j
  have p2 := n'.pos_le k
  -- both words read the run up to a place beyond the cut
  let x := min (-(n'.pos j)) (-(n'.pos k))
  rw [sg_split n'.lab (by omega : τ.s ≤ x) (by omega : x ≤ -(n'.pos j)),
    sg_split n'.lab (by omega : τ.s ≤ x) (by omega : x ≤ -(n'.pos k))]
  have g : ∀ X Y : List A, τ.U i ++ (sg n'.lab τ.s x ++ X) ++ Y =
      (τ.U i ++ sg n'.lab τ.s x) ++ (X ++ Y) := by
    intro X Y
    simp only [List.append_assoc]
  rw [g, g]
  apply take_same
  have := τ.len_to hi (by omega : τ.s ≤ x)
  unfold Run.at at this
  unfold idx
  omega

theorem kap_move (ℓ : Line O) (d : Nat) (x u : Int) :
    ℓ.kap d (x + u * ℓ.p) = ℓ.kap d x + u * (d * ℓ.p) := by
  have h1 := ℓ.up_spec x
  have h2 := ℓ.up_spec (x + u * ℓ.p)
  have b1 := ℓ.up_le (i := x + u * ℓ.p) (u := ℓ.up x + u) (by rw [Int.add_mul]; omega)
  have b2 := ℓ.up_le (i := x) (u := ℓ.up (x + u * ℓ.p) - u) (by rw [Int.sub_mul]; omega)
  rw [Int.add_mul] at b1
  rw [Int.sub_mul] at b2
  have e : ℓ.up (x + u * ℓ.p) * ℓ.p = ℓ.up x * ℓ.p + u * ℓ.p := by omega
  unfold kap
  rw [e, Int.mul_add, Int.sub_mul (d : Int) 1 (u * ℓ.p), Int.one_mul,
    Int.mul_left_comm (d : Int) u (ℓ.p : Int)]
  omega

theorem Trans.kap (h : Trans t ℓ m u) (d : Nat) (x : Int) : m.kap d x = ℓ.kap d x := by
  unfold Line.kap Line.up
  rw [h.p]

end Line

namespace Scene

variable {R : Ranks O} {α : Type} {C : Scene R α}

/-- `f` is the action of `t` on the objects. -/
structure Moves (C : Scene R α) (t : G) (f : α → α) : Prop where
  line_iff : ∀ z, C.line (f z) ↔ C.line z
  inj : ∀ z w, f z = f w → z = w
  surj : ∀ w, ∃ z, f z = w
  pt : ∀ z, ¬ C.line z → C.pt (f z) = t * C.pt z
  ln : ∀ z, C.line z → ∃ u, Line.Trans t (C.ln z) (C.ln (f z)) u

variable {t : G} {f : α → α} {X : α}

/-- The trees at `X` and at `f X` match. -/
noncomputable def Moves.match (F : Moves C t f) (hX : C.line X) (hX' : C.line (f X)) {u : Int}
    (h : Line.Trans t (C.ln X) (C.ln (f X)) u) :
    Clock.Match (tree hX) (tree hX') (u * (C.ln X).p) where
  rel := fun n n' => ∃ u', Line.Trans t n.1 n'.1 u'
  relZ := fun s s' => ∀ c, Line.Agree (C.ln (f X)) s'.1 (fun j => t * s.1 j) c
  d := rfl
  agree := by
    intro z z' w w' hz hw c
    exact ⟨fun ha => h.agree.mp (((hz c).symm.trans ha).trans (hw c)),
      fun ha => ((hz c).trans (h.agree.mpr ha)).trans (hw c).symm⟩
  e := by
    rintro n n' ⟨u', h'⟩ c
    exact (n'.run hX').stable h' c
  rev := by
    rintro n n' ⟨u', h'⟩
    exact ⟨-u', h'.rev⟩
  p := by
    rintro n n' ⟨u', h'⟩
    show (n'.1.p : Int) = n.1.p
    rw [h'.p]
  a := by
    rintro n n' ⟨u', h'⟩
    exact Line.Run.at_q h h' (n.run hX) (n'.run hX')
  D := by
    intro z z' hz
    have h1 := h.dep (z.dep hX).choose_spec
    exact (hz _).symm.dep h1 (z'.dep hX').choose_spec (Int.lt_succ _)
  left := by
    rintro ⟨n, Y, lY, hY, hw⟩
    obtain ⟨u', h'⟩ := F.ln Y lY
    have hne : f Y ≠ f X := fun e => hY (F.inj _ _ e)
    rcases hw with rfl | rfl
    · exact ⟨⟨C.ln (f Y), f Y, (F.line_iff Y).mpr lY, hne, Or.inl rfl⟩, u', h'⟩
    · exact ⟨⟨(C.ln (f Y)).rev, f Y, (F.line_iff Y).mpr lY, hne, Or.inr rfl⟩, -u', h'.rev⟩
  right := by
    rintro ⟨n', Y', lY', hY', hw⟩
    obtain ⟨Y, rfl⟩ := F.surj Y'
    have lY := (F.line_iff Y).mp lY'
    obtain ⟨u', h'⟩ := F.ln Y lY
    have hne : Y ≠ X := fun e => hY' (by rw [e])
    rcases hw with rfl | rfl
    · exact ⟨⟨C.ln Y, Y, lY, hne, Or.inl rfl⟩, u', h'⟩
    · exact ⟨⟨(C.ln Y).rev, Y, lY, hne, Or.inr rfl⟩, -u', h'.rev⟩

end Scene

end Paths
