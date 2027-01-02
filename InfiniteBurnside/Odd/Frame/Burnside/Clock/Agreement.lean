import InfiniteBurnside.Odd.Frame.Burnside.Clock.Departure

set_option autoImplicit false

/-!
# Agreement of two paths up to a cut, and the facts of the tree

`Agree ℓ s t c`: the paths from far back on `ℓ` to the destinations read by `s` and `t` agree
up to the cut with coordinate `c`. The lemmas are the conditions in `Clock.Tree`.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

theorem take_prefix {u v P Y : List A} {k : Nat} (h : u.take k = v.take k) (hv : v = P ++ Y)
    (hk : P.length ≤ k) : ∃ T, u = P ++ T := by
  have h1 : u.take P.length = P := by
    have h2 := congrArg (List.take P.length) h
    rw [List.take_take, List.take_take, Nat.min_eq_left hk, hv, List.take_left'] at h2
    · exact h2
    · rfl
  exact ⟨u.drop P.length, by
    have h3 := (List.take_append_drop P.length u).symm
    rw [h1] at h3
    exact h3⟩

theorem take_same {P T T' : List A} {k : Nat} (h : k ≤ P.length) :
    (P ++ T).take k = (P ++ T').take k := by
  rw [List.take_append_of_le_length h, List.take_append_of_le_length h]

/-- Integers up to a largest one. -/
theorem exists_last {P : Int → Prop} (mono : ∀ c c', P c → c' ≤ c → P c') {lo hi : Int}
    (h0 : P lo) (h1 : ¬ P hi) : ∃ b, ∀ c, P c ↔ c ≤ b := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, k = (hi - lo).toNat := ⟨_, rfl⟩
  induction k using Nat.strongRecOn generalizing lo with
  | ind k ih =>
    have hlt : lo < hi := by
      apply Int.not_le.mp
      intro hle
      exact h1 (mono _ _ h0 hle)
    by_cases h : P (lo + 1)
    · exact ih _ (by omega) h rfl
    · refine ⟨lo, fun c => ⟨fun hc => ?_, fun hc => mono _ _ h0 hc⟩⟩
      apply Int.not_lt.mp
      intro hl
      exact h (mono _ _ hc (by omega))

namespace Line

variable {O : Old S}

/-- The number of letters before the cut `c` on a path from the far point `i`. -/
def idx (ℓ : Line O) (i : Nat) (c : Int) : Nat := (ℓ.W.length + (c - ℓ.pos i)).toNat

def Agree (ℓ : Line O) (s t : Nat → G) (c : Int) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i →
    (ℓ.far i (s j)).take (ℓ.idx i c) = (ℓ.far i (t j)).take (ℓ.idx i c)

variable {ℓ m n : Line O} {s t u : Nat → G} {c c' : Int}

theorem Agree.refl (ℓ : Line O) (s : Nat → G) (c : Int) : Agree ℓ s s c :=
  ⟨0, fun _ _ => ⟨0, fun _ _ => rfl⟩⟩

theorem Agree.symm (h : Agree ℓ s t c) : Agree ℓ t s c := by
  obtain ⟨j₀, h⟩ := h
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨i₀, h⟩ := h j hj
  exact ⟨i₀, fun i hi => (h i hi).symm⟩

theorem Agree.trans (h : Agree ℓ s t c) (h' : Agree ℓ t u c) : Agree ℓ s u c := by
  obtain ⟨j₀, h⟩ := h
  obtain ⟨j₁, h'⟩ := h'
  refine ⟨j₀ + j₁, fun j hj => ?_⟩
  obtain ⟨i₀, h⟩ := h j (by omega)
  obtain ⟨i₁, h'⟩ := h' j (by omega)
  exact ⟨i₀ + i₁, fun i hi => (h i (by omega)).trans (h' i (by omega))⟩

theorem Agree.mono (h : Agree ℓ s t c) (hc : c' ≤ c) : Agree ℓ s t c' := by
  obtain ⟨j₀, h⟩ := h
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨i₀, h⟩ := h j hj
  refine ⟨i₀, fun i hi => ?_⟩
  have h1 := congrArg (List.take (ℓ.idx i c')) (h i hi)
  have h2 : ℓ.idx i c' ≤ ℓ.idx i c := by
    unfold idx
    omega
  rw [List.take_take, List.take_take, Nat.min_eq_left h2] at h1
  exact h1

/-- The coordinate along the path of the position `x` of the run. -/
def Run.at (ρ : Run ℓ n) (x : Int) : Int := ρ.σ + (x - ρ.s)

/-- The first phase position of the run. -/
def Run.q (ρ : Run ℓ n) : Int := n.up ρ.s * n.p

theorem Run.q_phase (ρ : Run ℓ n) : n.Phase ρ.q := n.phase_up _

theorem Run.q_ge (ρ : Run ℓ n) : ρ.s ≤ ρ.q := (n.up_spec ρ.s).1

theorem Run.len_to (ρ : Run ℓ n) {i : Nat} (hi : ρ.i₁ ≤ i) {x : Int} (hx : ρ.s ≤ x) :
    ((ρ.U i ++ sg n.lab ρ.s x).length : Int) = ℓ.W.length + (ρ.at x - ℓ.pos i) := by
  rw [List.length_append]
  have h1 := ρ.len i hi
  have h2 := length_sg n.lab hx
  unfold Run.at
  omega

/-- A path that agrees with the path to the forward end of `n` up to a place on
the run reads the run up to there. -/
theorem Run.read (ρ : Run ℓ n) {x : Int} (hx : ρ.s ≤ x)
    (h : Agree ℓ s n.rev.back c) (hc : ρ.at x ≤ c) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ T,
      ℓ.far i (s j) = ρ.U i ++ sg n.lab ρ.s x ++ T := by
  obtain ⟨j₀, h⟩ := h
  refine ⟨j₀ + ρ.j₁ + x.toNat, fun j hj => ?_⟩
  obtain ⟨i₀, h⟩ := h j (by omega)
  refine ⟨i₀ + ρ.i₁, fun i hi => ?_⟩
  obtain ⟨_, w⟩ := ρ.word i j (by omega) (by omega)
  have hxj : x ≤ -(n.pos j) := by
    have := n.pos_le j
    omega
  have w' : ℓ.far i (n.rev.back j) =
      (ρ.U i ++ sg n.lab ρ.s x) ++ (sg n.lab x (-(n.pos j)) ++ n.Z) := by
    rw [w, sg_split n.lab hx hxj]
    simp only [List.append_assoc]
  apply take_prefix (h i (by omega)) w'
  have := ρ.len_to (i := i) (by omega) hx
  unfold idx
  omega

/-- The place `x` of the run, reached from far back on `ℓ`. -/
theorem Run.src_at (ρ : Run ℓ n) {i : Nat} (hi : ρ.i₁ ≤ i) {x : Int} (hx : ρ.s ≤ x) :
    ℓ.back i * S.ev (ρ.U i ++ sg n.lab ρ.s x) = n.vtx x := by
  rw [S.ev_append, ← mul_assoc, ρ.src i hi, ← n.vtx_sg hx]

/-- The run read through a mark. -/
theorem Run.split_mark (ρ : Run ℓ n) {q : Int} (hq : n.Phase q) (hs : ρ.s ≤ q) (i : Nat) :
    ρ.U i ++ sg n.lab ρ.s (q + O.d * n.p) = (ρ.U i ++ sg n.lab ρ.s q) ++ wpow n.V O.d := by
  rw [sg_split n.lab hs (by lomega : q ≤ q + O.d * n.p), n.sg_mark hq, List.append_assoc]

/-- Two different lines share no mark (`only`). -/
theorem Run.only (ρ : Run ℓ m) (τ : Run ℓ n) (h : Agree ℓ m.rev.back n.rev.back c)
    {q : Int} (hq : m.Phase q) (hs : ρ.s ≤ q)
    (hno : ∀ c', ¬ Runs m n q c' (O.d * m.p)) (h1 : τ.σ ≤ ρ.at q)
    (h2 : ρ.at (q + O.d * m.p) ≤ c) : False := by
  have hs2 : ρ.s ≤ q + O.d * m.p := by lomega
  obtain ⟨j₀, hr⟩ := ρ.read hs2 h.symm h2
  let j := j₀ + τ.j₁ + (τ.s + (ρ.at (q + O.d * m.p) - τ.σ)).toNat
  obtain ⟨i₀, hr⟩ := hr j (by omega)
  let i := i₀ + ρ.i₁ + τ.i₁
  obtain ⟨T, f⟩ := hr i (by omega)
  obtain ⟨hle, w⟩ := τ.word i j (by omega) (by omega)
  rw [ρ.split_mark hq hs, w] at f
  have l1 := ρ.len_to (i := i) (by omega) hs
  have l2 := τ.len i (by omega)
  have hpj := n.pos_le j
  have room : τ.s + (ρ.at (q + O.d * m.p) - τ.σ) ≤ j := by omega
  have f1 : τ.U i ++ (sg n.lab τ.s (-(n.pos j)) ++ n.Z) =
      (ρ.U i ++ sg m.lab ρ.s q) ++ (wpow m.V O.d ++ T) := by
    simpa only [List.append_assoc] using f
  obtain ⟨M, hM, hM2⟩ := prefix_cut f1 (by omega)
  have l3 := congrArg List.length hM
  rw [List.length_append (as := τ.U i)] at l3
  have l4 := length_sg n.lab hle
  have l5 : (wpow m.V O.d).length = O.d * m.p := by rw [length_wpow, m.length_V]
  have l6 : ((O.d * m.p : Nat) : Int) = O.d * m.p := Int.natCast_mul _ _
  have hM3 : (M ++ wpow m.V O.d) ++ T = sg n.lab τ.s (-(n.pos j)) ++ n.Z := by
    rw [hM2, List.append_assoc]
  obtain ⟨M', hM', _⟩ := prefix_cut hM3 (by
    rw [List.length_append]
    unfold Run.at at *
    omega)
  -- the mark as a stretch of `n`
  have e1 : -(n.pos j) = τ.s + ((M.length + (O.d * m.p + M'.length) : Nat) : Int) := by
    have := congrArg List.length hM'
    rw [List.length_append, List.length_append] at this
    omega
  rw [e1, sg_eq_seg, seg_add, seg_add, List.append_assoc] at hM'
  obtain ⟨a1, a2⟩ := List.append_inj hM' (length_seg _ _ _)
  obtain ⟨a3, _⟩ := List.append_inj a2 (by rw [length_seg, l5])
  refine hno (τ.s + M.length) ⟨?_, ?_⟩
  · rw [← ρ.src_at (i := i) (by omega) hs, hM, S.ev_append, ← mul_assoc, τ.src i (by omega),
      n.vtx_seg, a1]
  · rw [a3, m.seg_mark hq]

/-- The mark of a run is not all on `ℓ` (`off`). -/
theorem Run.off (ρ : Run ℓ n) {e : Int} (hD : Dep ℓ n.rev.back e)
    (hno : ∀ c' q, n.Phase q → ¬ Runs ℓ n c' q (O.d * n.p)) :
    e < ρ.at (ρ.q + O.d * n.p) := by
  apply Int.not_le.mp
  intro hle
  obtain ⟨j₀, hD⟩ := hD
  let j := j₀ + ρ.j₁ + (ρ.q + O.d * n.p).toNat
  obtain ⟨R, hR⟩ := hD j (by omega)
  obtain ⟨i₀, hr⟩ := hR.reads
  let i := i₀ + ρ.i₁ + (-(ρ.at ρ.q)).toNat
  obtain ⟨l1, f⟩ := hr i (by omega)
  obtain ⟨_, w⟩ := ρ.word i j (by omega) (by omega)
  have hpj := n.pos_le j
  have hpi := ℓ.pos_le i
  have hq := ρ.q_phase
  have hs := ρ.q_ge
  have hs2 : ρ.s ≤ ρ.q + O.d * n.p := by lomega
  have w' : ℓ.far i (n.rev.back j) = (ρ.U i ++ sg n.lab ρ.s ρ.q) ++ wpow n.V O.d ++
      (sg n.lab (ρ.q + O.d * n.p) (-(n.pos j)) ++ n.Z) := by
    rw [w, sg_split n.lab hs2 (by omega : ρ.q + O.d * n.p ≤ -(n.pos j)), ← ρ.split_mark hq hs]
    simp only [List.append_assoc]
  have l2 := ρ.len_to (i := i) (by omega) hs
  have l3 := ρ.len_to (i := i) (by omega) hs2
  rw [ρ.split_mark hq hs] at l3
  have l4 := length_sg ℓ.lab l1
  obtain ⟨c', hr'⟩ := mark_on hq (ρ.src_at (i := i) (by omega) hs) (by omega) l1
    (f.symm.trans w') (by rw [List.length_append (as := ℓ.W)]; omega)
  exact hno c' _ hq hr'

/-- The first mark of the run comes after the birth (`early`). -/
theorem Run.early (ρ : Run ℓ n) : ¬ Agree ℓ n.rev.back n.back (ρ.at (ρ.q + O.d * n.p)) := by
  intro h
  have hq := ρ.q_phase
  have hs := ρ.q_ge
  have hs2 : ρ.s ≤ ρ.q + O.d * n.p := by lomega
  obtain ⟨j₀, hr⟩ := ρ.read hs2 h.symm (Int.le_refl _)
  obtain ⟨x, hx⟩ := id hq
  let j := j₀ + (-x).toNat
  obtain ⟨i₀, hr⟩ := hr j (by omega)
  obtain ⟨T, f⟩ := hr (i₀ + ρ.i₁) (by omega)
  rw [ρ.split_mark hq hs] at f
  have hp := ℓ.far_pref (i₀ + ρ.i₁) (n.back j)
  rw [f] at hp
  have hsrc := ρ.src_at (i := i₀ + ρ.i₁) (by omega) hs
  have hend : n.vtx (ρ.q + O.d * n.p) * S.ev T = n.back j := by
    have h1 := O.ev_pref ((ℓ.back (i₀ + ρ.i₁))⁻¹ * n.back j)
    have h2 : O.pref ((ℓ.back (i₀ + ρ.i₁))⁻¹ * n.back j) = _ := f
    rw [h2, S.ev_append, S.ev_append] at h1
    have h3 := n.vtx_sg (by lomega : ρ.q ≤ ρ.q + O.d * n.p)
    rw [n.sg_mark hq] at h3
    rw [h3, ← hsrc, mul_assoc, mul_assoc, ← mul_assoc (S.ev (ρ.U _ ++ _)), h1, mul_inv_left]
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = j + x + O.d := ⟨(j + x + O.d).toNat, by omega⟩
  have p3 := Old.Pref.splice n.lapV n.crossV hp (k := k) (by omega)
  have hkp : ρ.q + O.d * n.p = n.pos j + (k : Int) * n.p := by
    rw [hk, hx, Int.add_mul, Int.add_mul]
    unfold pos
    omega
  have hnn : (0 : Int) ≤ (k : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have h4 := n.vtx_sg (by omega : n.pos j ≤ ρ.q + O.d * n.p)
  rw [n.sg_phase (n.phase_pos j) k hkp] at h4
  have h5 : S.ev (n.W ++ wpow n.V k ++ T) = 1 := by
    rw [S.ev_append, S.ev_append]
    rw [h4] at hend
    unfold back at hend
    have h6 : S.ev (wpow n.V k) * S.ev T = (S.ev n.W)⁻¹ := by
      apply mul_left_cancel (a := n.vtx (n.pos j))
      rw [← mul_assoc]
      exact hend
    rw [mul_assoc, h6, mul_inv]
  have h7 := List.append_eq_nil_iff.mp (p3.eq_nil h5)
  have h8 := List.append_eq_nil_iff.mp h7.1
  have := O.d_pos
  exact wpow_ne_nil n.V_ne (by omega) h8.2

/-- The common suffix with the path from the opposite end cannot
be lengthened by a letter. -/
def LastRest (ℓ : Line O) (z : G) (D K : List A) : Prop :=
  ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∀ B L x, D = B ++ [x] → ℓ.rev.far j z = L ++ x :: K → False

set_option maxHeartbeats 650000 in
theorem Run.gap_width (τ : Run ℓ n) (ρ : Run ℓ m) (h : Agree ℓ m.rev.back n.rev.back c)
    {q : Int} (hq : m.Phase q) (hs : ρ.s ≤ q) (h2 : ρ.at (q + O.d * m.p) ≤ c)
    {k : Nat} (width : k = O.e ∨ (k + 1 = O.e ∧ (ρ.s ≤ q - m.p ∨ Deep O.pref O.d (S.winv m.V))))
    (h3 : ρ.at (q + ((k + 1 : Nat) : Int) * m.p) ≤ τ.σ) :
    Agree ℓ n.rev.back n.back (ρ.at q + 1) := by
  have hs2 : ρ.s ≤ q + O.d * m.p := by lomega
  obtain ⟨j₀, hr⟩ := ρ.read hs2 h.symm h2
  refine ⟨j₀ + τ.j₁ + O.d + (-(τ.s - 1)).toNat, fun j hj => ?_⟩
  obtain ⟨i₀, hr⟩ := hr j (by omega)
  refine ⟨i₀ + ρ.i₁ + τ.i₁, fun i hi => ?_⟩
  obtain ⟨T, f⟩ := hr i (by omega)
  rw [ρ.split_mark hq hs] at f
  obtain ⟨hle, w⟩ := τ.word i j (by omega) (by omega)
  have l1 := ρ.len_to (i := i) (by omega) hs
  have l2 := τ.len i (by omega)
  have hp : (0 : Int) ≤ ((k + 1 : Nat) : Int) * m.p := Int.mul_nonneg (by omega) (by omega)
  have h3' : ρ.s ≤ q + ((k + 1 : Nat) : Int) * m.p := by lomega
  have l3 := ρ.len_to (i := i) (by omega) h3'
  rw [sg_split m.lab hs (by lomega : q ≤ q + ((k + 1 : Nat) : Int) * m.p),
    m.sg_phase hq (k + 1) rfl, ← List.append_assoc] at l3
  have hcross : O.pref ((n.back j)⁻¹ * n.rev.back j) = n.W ++ wpow n.V (j + j) ++ n.Z :=
    n.far_cross (by omega)
  have hval : S.ev (ℓ.far i (n.rev.back j)) = S.ev (ℓ.far i (n.back j)) *
      S.ev (n.far j (n.rev.back j)) := by
    unfold far
    rw [O.ev_pref, O.ev_pref, O.ev_pref]
    group
  obtain ⟨T, f, cov⟩ : ∃ B,
      ℓ.far i (n.rev.back j) = (ρ.U i ++ sg m.lab ρ.s q) ++ wpow m.V (k + 1) ++ B ∧
      ((∃ x U' R₀, m.V = x :: U' ∧ ℓ.far i (n.back j) = (ρ.U i ++ sg m.lab ρ.s q) ++ x :: R₀) ∨
      (∃ U' y L, m.V = U' ++ [y] ∧ n.far j (n.rev.back j) = L ++ y :: B)) := by
    rcases width with rfl | ⟨fit, prev⟩
    · exact ⟨T, f, Old.Pref.cover (ℓ.far_pref i _) (ℓ.far_pref i _) (n.far_pref j _) hval m.lapV f⟩
    · have pre : (∃ B, ρ.U i ++ sg m.lab ρ.s q = B ++ m.V) ∨
          Deep O.pref O.d (S.winv m.V) := by
        rcases prev with prev | back
        · left
          refine ⟨ρ.U i ++ sg m.lab ρ.s (q - m.p), ?_⟩
          have ph : m.Phase (q - m.p) := by
            have e := hq.add (-1)
            rwa [show q + (-1) * m.p = q - m.p by omega] at e
          rw [sg_split _ prev (by lomega : q - m.p ≤ q),
            m.sg_phase ph 1 (by omega), wpow_succ, wpow_zero, List.append_nil, List.append_assoc]
        · exact .inr back
      refine ⟨m.V ++ T, ?_, Old.Pref.eitherDeep (ℓ.far_pref i _) (ℓ.far_pref i _)
        (n.far_pref j _) hval m.lapV f pre⟩
      rw [f, fit, Old.d, wpow_succ']
      simp only [List.append_assoc]
  rcases cov with ⟨x, U', R₀, hx, hR⟩ | ⟨U', y, L, hy, hL⟩
  · -- the first letter of the mark is on the path to the other end
    have hf : ∃ R₁, ℓ.far i (n.rev.back j) = (ρ.U i ++ sg m.lab ρ.s q) ++ x :: R₁ := by
      refine ⟨U' ++ wpow (x :: U') k ++ T, ?_⟩
      have e1 : wpow m.V (k + 1) = m.V ++ wpow m.V k := rfl
      rw [f, e1, hx]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨R₁, hf⟩ := hf
    have g1 : ∀ R₂, (ρ.U i ++ sg m.lab ρ.s q) ++ x :: R₂ =
        ((ρ.U i ++ sg m.lab ρ.s q) ++ [x]) ++ R₂ := by
      intro R₂
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hf, hR, g1 R₁, g1 R₀]
    apply take_same
    rw [List.length_append, List.length_singleton]
    unfold idx
    omega
  · -- the last letter of the mark would be on `n` before the start of the run
    exfalso
    replace f := f.trans (snoc_mark k hy)
    obtain ⟨B, hB⟩ : ∃ B, B = ρ.U i ++ sg m.lab ρ.s q ++ wpow m.V k ++ U' := ⟨_, rfl⟩
    rw [← hB] at f
    have lB : (B.length : Int) + 1 = ((ρ.U i ++ sg m.lab ρ.s q) ++ wpow m.V (k + 1)).length := by
      have e1 := congrArg List.length (snoc_mark (P := ρ.U i ++ sg m.lab ρ.s q) (T := []) k hy)
      rw [← hB, List.append_nil, List.length_append (as := B), List.length_singleton] at e1
      omega
    rw [w] at f
    have f1 : (B ++ [y]) ++ T = τ.U i ++ (sg n.lab τ.s (-(n.pos j)) ++ n.Z) := by
      rw [← List.append_assoc, f]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨M, hM, hM2⟩ := prefix_cut f1 (by
      rw [List.length_append, List.length_singleton]
      omega)
    obtain ⟨L', x', hl, hne⟩ := τ.last i (by omega)
    -- the letters `y M` end with the last letter before the run
    have h5 : ∃ K, y :: M = K ++ [x'] := by
      rcases nil_or_snoc (y :: M) with h0 | ⟨K, z, h0⟩
      · exact nomatch h0
      · refine ⟨K, ?_⟩
        have h6 : (B ++ K) ++ [z] = L' ++ [x'] := by
          rw [← hl, hM, List.append_assoc, ← h0]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have h7 := (List.append_inj' h6 rfl).2
        rw [h0, h7]
    obtain ⟨K, hK⟩ := h5
    have hL' : n.far j (n.rev.back j) = (L ++ K) ++ [x'] ++ (sg n.lab τ.s (-(n.pos j)) ++ n.Z) := by
      have h6 : y :: T = (y :: M) ++ (sg n.lab τ.s (-(n.pos j)) ++ n.Z) := by
        rw [hM2, List.cons_append]
      rw [hL, h6, hK]
      simp only [List.append_assoc]
    have hpj := n.pos_le j
    have e3 : wpow n.V (j + j) = sg n.lab (n.pos j) (τ.s - 1) ++ [n.lab (τ.s - 1)] ++
        sg n.lab τ.s (-(n.pos j)) := by
      rw [← n.sg_phase (n.phase_pos j) (j + j) (n.pos_neg_add j j),
        sg_split n.lab (by omega : n.pos j ≤ τ.s) hle,
        sg_snoc n.lab (by omega : n.pos j < τ.s)]
    have h8 : (n.W ++ sg n.lab (n.pos j) (τ.s - 1)) ++ [n.lab (τ.s - 1)] =
        (L ++ K) ++ [x'] := by
      apply List.append_cancel_right (bs := sg n.lab τ.s (-(n.pos j)) ++ n.Z)
      rw [← hL']
      show _ = O.pref ((n.back j)⁻¹ * n.rev.back j)
      rw [hcross, e3]
      simp only [List.append_assoc]
    have h9 := (List.append_inj' h8 rfl).2
    injection h9 with h9
    exact hne h9.symm

theorem Run.gap (τ : Run ℓ n) (ρ : Run ℓ m) (h : Agree ℓ m.rev.back n.rev.back c)
    {q : Int} (hq : m.Phase q) (hs : ρ.s ≤ q) (h2 : ρ.at (q + O.d * m.p) ≤ c)
    (h3 : ρ.at (q + O.d * m.p) ≤ τ.σ) :
    Agree ℓ n.rev.back n.back (ρ.at q + 1) := by
  exact τ.gap_width ρ h hq hs h2 (.inl rfl) h3

/-- The departure is read off any path that agrees beyond it (`dep`). -/
theorem Agree.dep {e e' : Int} (h : Agree ℓ s t c) (hs : Dep ℓ s e) (ht : Dep ℓ t e')
    (hc : e < c) : e' = e := by
  obtain ⟨j₀, h⟩ := h
  obtain ⟨j₁, hs⟩ := hs
  obtain ⟨j₂, ht⟩ := ht
  obtain ⟨i₀, h⟩ := h (j₀ + j₁ + j₂) (by omega)
  obtain ⟨R, hR⟩ := hs (j₀ + j₁ + j₂) (by omega)
  obtain ⟨R', hR'⟩ := ht (j₀ + j₁ + j₂) (by omega)
  obtain ⟨i₁, r1⟩ := hR.reads
  obtain ⟨i₂, r2⟩ := hR'.reads
  let i := i₀ + i₁ + i₂
  obtain ⟨l1, f1⟩ := r1 i (by omega)
  obtain ⟨l2, f2⟩ := r2 i (by omega)
  have h := h i (by omega)
  have n1 := length_sg ℓ.lab l1
  have n2 := length_sg ℓ.lab l2
  obtain ⟨X, hX⟩ : ∃ X, X = (ℓ.far i (s (j₀ + j₁ + j₂))).take (ℓ.idx i c) := ⟨_, rfl⟩
  have g1 : ℓ.far i (s (j₀ + j₁ + j₂)) = X ++ (ℓ.far i (s (j₀ + j₁ + j₂))).drop (ℓ.idx i c) := by
    rw [hX, List.take_append_drop]
  have g2 : ℓ.far i (t (j₀ + j₁ + j₂)) = X ++ (ℓ.far i (t (j₀ + j₁ + j₂))).drop (ℓ.idx i c) := by
    rw [hX, h, List.take_append_drop]
  have k1 := congrArg List.length hX
  have k2 := congrArg List.length (hX.trans h)
  rw [List.length_take, f1, List.length_append, List.length_append] at k1
  rw [List.length_take, f2, List.length_append, List.length_append] at k2
  have hk : (ℓ.idx i c : Int) = ℓ.W.length + (c - ℓ.pos i) := by
    unfold idx
    omega
  rcases Int.lt_trichotomy e e' with hlt | heq | hgt
  · exfalso
    have k3 := stop_len (f1.symm.trans g1) (f2.symm.trans g2) hR.stop l1 hlt
    rw [List.length_append] at k3
    omega
  · exact heq.symm
  · exfalso
    have k3 := stop_len (f2.symm.trans g2) (f1.symm.trans g1) hR'.stop l2 hgt
    rw [List.length_append] at k3
    omega

/-- Two paths agree as long as both stay on `ℓ`. -/
theorem agree_low {e e' : Int} (hs : Dep ℓ s e) (ht : Dep ℓ t e') :
    ∃ c, Agree ℓ s t c := by
  obtain ⟨j₁, hs⟩ := hs
  obtain ⟨j₂, ht⟩ := ht
  refine ⟨min e e', j₁ + j₂, fun j hj => ?_⟩
  obtain ⟨R, hR⟩ := hs j (by omega)
  obtain ⟨R', hR'⟩ := ht j (by omega)
  obtain ⟨i₁, r1⟩ := hR.reads
  obtain ⟨i₂, r2⟩ := hR'.reads
  refine ⟨i₁ + i₂, fun i hi => ?_⟩
  obtain ⟨l1, f1⟩ := r1 i (by omega)
  obtain ⟨l2, f2⟩ := r2 i (by omega)
  have l3 : ℓ.pos i ≤ min e e' := by omega
  rw [f1, f2, sg_split ℓ.lab l3 (Int.min_le_left _ _), sg_split ℓ.lab l3 (Int.min_le_right _ _)]
  have g : ∀ X Y : List A, ℓ.W ++ (sg ℓ.lab (ℓ.pos i) (min e e') ++ X) ++ Y =
      (ℓ.W ++ sg ℓ.lab (ℓ.pos i) (min e e')) ++ (X ++ Y) := by
    intro X Y
    simp only [List.append_assoc]
  rw [g, g]
  apply take_same
  rw [List.length_append]
  have := length_sg ℓ.lab l3
  unfold idx
  omega

/-- Laps shown on the paths to a destination put it with the end of the line,
up to the end of the laps. -/
theorem Run.of_shows (ρ : Run ℓ n) {q : Int} {k : Nat} (hk : O.d ≤ k)
    (h : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → Shows ℓ.back n q k (s j)) :
    ρ.s ≤ q ∧ Agree ℓ s n.rev.back (ρ.at (q + k * n.p)) := by
  obtain ⟨j₀, h⟩ := h
  have hkp : (0 : Int) ≤ (k : Int) * n.p := Int.mul_nonneg (by omega) (by omega)
  have key : ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ρ.s ≤ q ∧ ∃ T,
      ℓ.far i (s j) = ρ.U i ++ sg n.lab ρ.s (q + k * n.p) ++ T := by
    intro j hj
    obtain ⟨hq, i₀, hsh⟩ := h j hj
    refine ⟨i₀ + ρ.i₁, fun i hi => ?_⟩
    obtain ⟨P, T, f, v⟩ := hsh i (by omega)
    obtain ⟨r, hr⟩ : ∃ r, k = O.d + r := ⟨k - O.d, by omega⟩
    have hp := ℓ.far_pref i (s j)
    have f' : ℓ.far i (s j) = P ++ wpow n.V k ++ T := f
    have f'' : ℓ.far i (s j) = P ++ wpow n.V O.d ++ (wpow n.V r ++ T) := by
      rw [f', hr, wpow_add]
      simp only [List.append_assoc]
    rw [f''] at hp
    have hsrc : n.vtx q * (S.ev P)⁻¹ = ℓ.back i := by
      have h1 := O.ev_pref ((ℓ.back i)⁻¹ * s j)
      have h3 := n.vtx_sg (by omega : q ≤ q + (k : Int) * n.p)
      rw [n.sg_phase hq k rfl] at h3
      rw [f, S.ev_append, S.ev_append, ← v, h3] at h1
      have h4 : S.ev P = (ℓ.back i)⁻¹ * n.vtx q := by
        apply mul_right_cancel (b := S.ev (wpow n.V k) * S.ev T)
        rw [← mul_assoc, h1]
        simp only [mul_assoc]
      rw [h4]
      group
    obtain ⟨l1, hP⟩ := ρ.mark i q P _ (by omega) hq hp hsrc
    refine ⟨l1, T, ?_⟩
    rw [f', hP, sg_split n.lab l1 (by omega : q ≤ q + (k : Int) * n.p), n.sg_phase hq k rfl]
    simp only [List.append_assoc]
  have hs : ρ.s ≤ q := by
    obtain ⟨i₀, hi⟩ := key j₀ (Nat.le_refl _)
    exact (hi i₀ (Nat.le_refl _)).1
  refine ⟨hs, j₀ + ρ.j₁ + (q + k * n.p).toNat, fun j hj => ?_⟩
  obtain ⟨i₀, hi⟩ := key j (by omega)
  refine ⟨i₀ + ρ.i₁, fun i hi' => ?_⟩
  obtain ⟨_, T, f⟩ := hi i (by omega)
  obtain ⟨_, w⟩ := ρ.word i j (by omega) (by omega)
  have hpj := n.pos_le j
  have w' : ℓ.far i (n.rev.back j) = (ρ.U i ++ sg n.lab ρ.s (q + k * n.p)) ++
      (sg n.lab (q + k * n.p) (-(n.pos j)) ++ n.Z) := by
    rw [w, sg_split n.lab (by omega : ρ.s ≤ q + k * n.p) (by omega : q + k * n.p ≤ -(n.pos j))]
    simp only [List.append_assoc]
  rw [f, w']
  apply take_same
  have := ρ.len_to (i := i) (by omega) (by omega : ρ.s ≤ q + k * n.p)
  unfold idx
  omega

end Line

end Paths
