import InfiniteBurnside.Odd.Frame.Burnside.Paths.Ends

set_option autoImplicit false

/-!
# Lines that run together

* `period_bound`: two periodic sequences that agree on as many letters
  as the sum of their periods agree everywhere.
* `Runs ℓ m c c' L`: the line `ℓ` from the position `c` and the line `m` from
  the position `c'` are the same path for `L` letters.
* `Runs.shift`: two lines that run together for
  the sum of their periods are the same path, with positions moved.
* `Differ ℓ m`: `m` is not `ℓ` with moved positions, in either direction.
  Then no stretch as long as the sum of the periods is common to the two
  lines (`Differ.sep`, `Differ.sep_rev`).
* `Sep.apart`: lines without a long common stretch have different backward
  ends, in the sense used for the stabilization between two ends.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

/-- Every position is a whole number of periods from a position in a given
window. -/
theorem window {n : Int} (hn : 0 < n) (a x : Int) :
    ∃ y k : Int, a ≤ y ∧ y < a + n ∧ x = y + k * n := by
  have hr0 : 0 ≤ (x - a) % n := Int.emod_nonneg _ (by lomega)
  have hr1 : (x - a) % n < n := Int.emod_lt_of_pos _ hn
  refine ⟨a + (x - a) % n, (x - a) / n, by lomega, by lomega, ?_⟩
  have h1 := Int.emod_add_mul_ediv (x - a) n
  have h2 : n * ((x - a) / n) = (x - a) / n * n := Int.mul_comm _ _
  lomega

/-- The period bound.  Two periodic sequences that agree on as many
letters as the sum of their periods agree everywhere. -/
theorem period_bound {s t : Int → A} {p q : Nat} (hp : 0 < p) (hq : 0 < q)
    (hs : Per s (p : Int)) (ht : Per t (q : Int)) {a : Int}
    (h : ∀ x, a ≤ x → x < a + p + q → s x = t x) : ∀ x, s x = t x := by
  have hsq : Per s (q : Int) := by
    refine hs.of_perOn (a := a) (b := a + p + q) (by lomega) ?_ (by lomega)
    intro x hx1 hx2
    rw [h x hx1 (by lomega), h (x + q) (by lomega) hx2, ht x]
  intro x
  obtain ⟨y, k, hy1, hy2, rfl⟩ := window (n := (q : Int)) (by lomega) a x
  rw [hsq.add_mul, ht.add_mul]
  exact h y hy1 (by lomega)

theorem seg_ne_nil (s : Int → A) (lo : Int) {n : Nat} (h : 0 < n) : seg s lo n ≠ [] := by
  cases n with
  | zero => lomega
  | succ n =>
    rw [seg_succ]
    exact List.cons_ne_nil _ _

namespace Line

variable {O : Old S} {ℓ m : Line O}

/-- `ℓ` from the position `c` and `m` from the position `c'` are the same path
for `L` letters. -/
def Runs (ℓ m : Line O) (c c' : Int) (L : Nat) : Prop :=
  ℓ.vtx c = m.vtx c' ∧ seg ℓ.lab c L = seg m.lab c' L

theorem Runs.symm {c c' : Int} {L : Nat} (h : Runs ℓ m c c' L) : Runs m ℓ c' c L :=
  ⟨h.1.symm, h.2.symm⟩

theorem Runs.mono {c c' : Int} {L L' : Nat} (h : Runs ℓ m c c' L) (hL : L' ≤ L) :
    Runs ℓ m c c' L' := by
  obtain ⟨d, rfl⟩ : ∃ d, L = L' + d := ⟨L - L', by lomega⟩
  have h2 := h.2
  rw [seg_add, seg_add] at h2
  exact ⟨h.1, (List.append_inj h2 (by rw [length_seg, length_seg])).1⟩

/-- `m` is `ℓ` with its positions moved by `s`. -/
def Shift (ℓ m : Line O) (s : Int) : Prop :=
  (∀ x, m.vtx x = ℓ.vtx (x + s)) ∧ ∀ x, m.lab x = ℓ.lab (x + s)

theorem Shift.symm {s : Int} (h : Shift ℓ m s) : Shift m ℓ (-s) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 := h.1 (x + -s)
    have e : x + -s + s = x := by lomega
    rw [e] at h1
    exact h1.symm
  · have h1 := h.2 (x + -s)
    have e : x + -s + s = x := by lomega
    rw [e] at h1
    exact h1.symm

theorem Shift.rev {s : Int} (h : Shift ℓ m s) : Shift ℓ.rev m.rev (-s) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have e : -(x + -s) = -x + s := by lomega
    rw [m.rev_vtx, ℓ.rev_vtx, e]
    exact h.1 (-x)
  · have e : -(x + -s) - 1 = -x - 1 + s := by lomega
    rw [m.rev_lab, ℓ.rev_lab, e, h.2 (-x - 1)]

/-- Line identification.  Two lines that run together for the sum of
their periods are the same path. -/
theorem Runs.shift {c c' : Int} (h : Runs ℓ m c c' (ℓ.p + m.p)) : Shift ℓ m (c - c') := by
  have hlab : ∀ x : Int, ℓ.lab (c + x) = m.lab (c' + x) := by
    have hs : Per (fun x => ℓ.lab (c + x)) (ℓ.p : Int) := by
      intro i
      show ℓ.lab (c + (i + ℓ.p)) = ℓ.lab (c + i)
      rw [← Int.add_assoc]
      exact ℓ.per (c + i)
    have ht : Per (fun x => m.lab (c' + x)) (m.p : Int) := by
      intro i
      show m.lab (c' + (i + m.p)) = m.lab (c' + i)
      rw [← Int.add_assoc]
      exact m.per (c' + i)
    refine period_bound ℓ.p_pos m.p_pos hs ht (a := 0) ?_
    intro x hx1 hx2
    have h3 := seg_inj h.2 x.toNat (by lomega)
    have e : ((x.toNat : Nat) : Int) = x := by lomega
    rw [e] at h3
    exact h3
  have hv : ∀ x : Int, ℓ.vtx (c + x) = m.vtx (c' + x) := by
    intro x
    by_cases hx : 0 ≤ x
    · have e1 : c + x = c + (x.toNat : Int) := by lomega
      have e2 : c' + x = c' + (x.toNat : Int) := by lomega
      have e3 : seg ℓ.lab c x.toNat = seg m.lab c' x.toNat := seg_congr (fun i _ => hlab i)
      rw [e1, e2, ℓ.vtx_seg, m.vtx_seg, h.1, e3]
    · have h1 := ℓ.vtx_seg (c + x) (-x).toNat
      have h2 := m.vtx_seg (c' + x) (-x).toNat
      have e1 : c + x + ((-x).toNat : Int) = c := by lomega
      have e2 : c' + x + ((-x).toNat : Int) = c' := by lomega
      rw [e1] at h1
      rw [e2] at h2
      have e3 : seg ℓ.lab (c + x) (-x).toNat = seg m.lab (c' + x) (-x).toNat := by
        apply seg_congr
        intro i _
        have h4 := hlab (x + i)
        rw [← Int.add_assoc, ← Int.add_assoc] at h4
        exact h4
      rw [e3, h.1] at h1
      exact mul_right_cancel (h1.symm.trans h2)
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h1 := hv (x - c')
    have e1 : c + (x - c') = x + (c - c') := by lomega
    have e2 : c' + (x - c') = x := by lomega
    rw [e1, e2] at h1
    exact h1.symm
  · have h1 := hlab (x - c')
    have e1 : c + (x - c') = x + (c - c') := by lomega
    have e2 : c' + (x - c') = x := by lomega
    rw [e1, e2] at h1
    exact h1.symm

/-- No stretch of `B` letters is common to the two lines, each read in its
own direction. -/
def Sep (ℓ m : Line O) (B : Nat) : Prop := ∀ c c', ¬ Runs ℓ m c c' B

/-- Different lines: `m` is not `ℓ` with moved positions, in either
direction. -/
def Differ (ℓ m : Line O) : Prop := (∀ s, ¬ Shift ℓ m s) ∧ ∀ s, ¬ Shift ℓ m.rev s

theorem Differ.sep (h : Differ ℓ m) : Sep ℓ m (ℓ.p + m.p) := fun _ _ hr => h.1 _ hr.shift

theorem Differ.sep_rev (h : Differ ℓ m) : Sep ℓ m.rev (ℓ.p + m.p) :=
  fun _ _ hr => h.2 _ (Runs.shift hr)

theorem Differ.rev_right (h : Differ ℓ m) : Differ ℓ m.rev := by
  refine ⟨h.2, fun s hs => ?_⟩
  rw [m.rev_rev] at hs
  exact h.1 s hs

theorem Differ.symm (h : Differ ℓ m) : Differ m ℓ := by
  refine ⟨fun s hs => h.1 _ hs.symm, fun s hs => ?_⟩
  have h1 := hs.symm.rev
  rw [ℓ.rev_rev] at h1
  exact h.2 _ h1

theorem Differ.rev_left (h : Differ ℓ m) : Differ ℓ.rev m := h.symm.rev_right.symm

/-- Lines without a long common stretch have different backward ends: the
paths from far back on the two lines to a point share only a bounded final
part. -/
theorem Sep.apart {B : Nat} (h : Sep ℓ m B) (o : G) : ∃ i₀ j₀ N, Apart ℓ m o i₀ j₀ N := by
  obtain ⟨e, R, hr⟩ := ℓ.exists_ray o
  obtain ⟨e', R', hr'⟩ := m.exists_ray o
  obtain ⟨i₁, hi₁⟩ := hr.reads
  obtain ⟨j₁, hj₁⟩ := hr'.reads
  let d : Nat := R'.length + B
  let d' : Nat := R.length + B
  refine ⟨max i₁ ((d : Int) - e).toNat, max j₁ ((d' : Int) - e').toNat,
    R.length + R'.length + B, ?_⟩
  intro i j hi hj L L' T f f'
  apply Nat.le_of_not_lt
  intro hlt
  have hi1 : i₁ ≤ i := Nat.le_trans (Nat.le_max_left _ _) hi
  have hi2 : ((d : Int) - e).toNat ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
  have hj1 : j₁ ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
  have hj2 : ((d' : Int) - e').toNat ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
  obtain ⟨_, fi⟩ := hi₁ i hi1
  obtain ⟨_, fj⟩ := hj₁ j hj1
  have hpi := ℓ.pos_le i
  have hpj := m.pos_le j
  have hci : ℓ.pos i ≤ e - d := by lomega
  have hcj : m.pos j ≤ e' - d' := by lomega
  have f2 : L ++ T = (ℓ.W ++ sg ℓ.lab (ℓ.pos i) (e - d)) ++ (sg ℓ.lab (e - d) e ++ R) := by
    rw [← f, fi, sg_split ℓ.lab hci (by lomega : e - (d : Int) ≤ e)]
    simp only [List.append_assoc]
  have f2' : L' ++ T =
      (m.W ++ sg m.lab (m.pos j) (e' - d')) ++ (sg m.lab (e' - d') e' ++ R') := by
    rw [← f', fj, sg_split m.lab hcj (by lomega : e' - (d' : Int) ≤ e')]
    simp only [List.append_assoc]
  have hY : ((sg ℓ.lab (e - d) e ++ R).length : Int) = d + R.length := by
    rw [List.length_append]
    have h1 := length_sg ℓ.lab (by lomega : e - (d : Int) ≤ e)
    lomega
  have hY' : ((sg m.lab (e' - d') e' ++ R').length : Int) = d' + R'.length := by
    rw [List.length_append]
    have h1 := length_sg m.lab (by lomega : e' - (d' : Int) ≤ e')
    lomega
  obtain ⟨M, hM, _⟩ := suffix_cut f2 (by lomega)
  obtain ⟨M', hM', _⟩ := suffix_cut f2' (by lomega)
  have hYY : sg ℓ.lab (e - d) e ++ R = sg m.lab (e' - d') e' ++ R' :=
    (List.append_inj' (hM.symm.trans hM') (by lomega)).2
  have hv : ℓ.vtx (e - d) = m.vtx (e' - d') := by
    have h1 := hr.ev
    have h2 := hr'.ev
    rw [ℓ.vtx_sg (by lomega : e - (d : Int) ≤ e), mul_assoc, ← S.ev_append] at h1
    rw [m.vtx_sg (by lomega : e' - (d' : Int) ≤ e'), mul_assoc, ← S.ev_append, ← hYY] at h2
    exact mul_right_cancel (h1.trans h2.symm)
  have hl : seg ℓ.lab (e - d) B = seg m.lab (e' - d') B := by
    have s1 := sg_split ℓ.lab (by lomega : e - (d : Int) ≤ e - d + B)
      (by lomega : e - (d : Int) + B ≤ e)
    have s2 := sg_split m.lab (by lomega : e' - (d' : Int) ≤ e' - d' + B)
      (by lomega : e' - (d' : Int) + B ≤ e')
    rw [s1, s2, sg_eq_seg, sg_eq_seg, List.append_assoc, List.append_assoc] at hYY
    exact (List.append_inj hYY (by rw [length_seg, length_seg])).1
  exact h _ _ ⟨hv, hl⟩

end Line

end Paths

/-!
# Paths toward an end

Approach the target end along its far points. For different lines the
departure stabilizes. If the two ends of the target line were seen
at least `2 d` laps apart, a whole mark would lie on that line.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

namespace Line

variable {O : Old S} {ℓ m : Line O}

/-- From a phase position the laps of the line begin with its reading. -/
theorem pow_seg (ℓ : Line O) {q : Int} (hq : ℓ.Phase q) {k n : Nat} (h : n ≤ k * ℓ.p) :
    ∃ X, wpow ℓ.V k = seg ℓ.lab q n ++ X := by
  have e1 := ℓ.sg_phase hq k rfl
  have e2 : q + (k : Int) * ℓ.p = q + ((k * ℓ.p : Nat) : Int) := by rw [Int.natCast_mul]
  rw [e2, sg_eq_seg] at e1
  obtain ⟨r, hr⟩ : ∃ r, k * ℓ.p = n + r := ⟨k * ℓ.p - n, by lomega⟩
  rw [hr, seg_add] at e1
  exact ⟨_, e1.symm⟩

theorem pos_neg_add (ℓ : Line O) (j k : Nat) :
    -(ℓ.pos k) = ℓ.pos j + ((j + k : Nat) : Int) * ℓ.p := by
  unfold pos
  rw [Int.natCast_add, Int.add_mul]
  lomega

/-- The far point of the forward end. -/
theorem rev_back (m : Line O) (k : Nat) :
    m.rev.back k = m.vtx (-(m.pos k)) * S.ev m.Z := by
  show m.vtx (-(m.pos k)) * (S.ev (S.winv m.Z))⁻¹ = m.vtx (-(m.pos k)) * S.ev m.Z
  rw [S.ev_winv, inv_inv]

/-- Between the far points of the two ends of a line the path is the long
crossing. -/
theorem far_cross (m : Line O) {j k : Nat} (h : O.d ≤ j + k) :
    m.far j (m.rev.back k) = m.W ++ wpow m.V (j + k) ++ m.Z := by
  apply m.far_eq (m.cross_pow h)
  have hpos : m.pos j ≤ -(m.pos k) := by
    have h1 := m.pos_le j
    have h2 := m.pos_le k
    lomega
  have hv := m.vtx_sg hpos
  rw [m.sg_phase (m.phase_pos j) (j + k) (m.pos_neg_add j k)] at hv
  rw [m.rev_back, hv, S.ev_append, S.ev_append]
  group

/-- The departure toward an end of another line.  From some index on,
the path from the backward end of `ℓ` to the far point `j` of `m` leaves `ℓ` at
one position `e`; what follows is a fixed nonempty word, then laps of `m` read
backwards, then its collar. -/
theorem Apart.ray_end {o : G} {i₀ j₀ N B : Nat} (h : Apart ℓ m o i₀ j₀ N)
    (hs : Sep ℓ m.rev B) :
    ∃ (e : Int) (R : List A) (j₁ : Nat), R ≠ [] ∧ ∀ j, j₁ ≤ j →
      ℓ.IsRay (m.back j) e (R ++ wpow (S.winv m.V) (j - j₁) ++ S.winv m.W) := by
  obtain ⟨i₁, j₁, M, hM⟩ := h.two_ended
  -- the middle word ends at a phase vertex of `m`
  have hvM : ℓ.vtx (ℓ.pos i₁) * S.ev M = m.vtx (m.pos j₁) := by
    have f := hM i₁ j₁ (Nat.le_refl _) (Nat.le_refl _)
    rw [Nat.sub_self, Nat.sub_self, wpow_zero, wpow_zero, List.append_nil,
      List.append_nil] at f
    have hv := ℓ.ev_far i₁ (m.back j₁)
    rw [f, S.ev_append, S.ev_append, S.ev_winv, mul_assoc] at hv
    have hv2 := mul_left_cancel hv
    apply mul_right_cancel (b := (S.ev m.W)⁻¹)
    rw [mul_assoc, hv2, mul_inv_left]
    rfl
  obtain ⟨n, R₀, hT, hstop⟩ := exists_dep ℓ.lab (ℓ.pos i₁) (M ++ wpow (S.winv m.V) B)
  have hB : B ≤ B * m.p := Nat.le_mul_of_pos_right B m.p_pos
  -- the reading along `ℓ` stops before `B` letters of the laps of `m`
  have hn : n < M.length + B := by
    apply Nat.lt_of_not_le
    intro hge
    obtain ⟨r, hr⟩ : ∃ r : Nat, n = M.length + (B + r) := ⟨n - M.length - B, by lomega⟩
    have hq : m.rev.Phase (-(m.pos j₁)) := m.rev_phase (m.phase_pos j₁)
    obtain ⟨X, hX⟩ := m.rev.pow_seg hq (k := B) (n := B)
      (Nat.le_mul_of_pos_right B m.rev.p_pos)
    rw [m.rev_V] at hX
    rw [hX, hr, seg_add, seg_add, List.append_assoc, List.append_assoc] at hT
    obtain ⟨hM1, hrest⟩ := List.append_inj hT (length_seg _ _ _).symm
    obtain ⟨hB1, _⟩ := List.append_inj hrest (by rw [length_seg, length_seg])
    have hvtx : ℓ.vtx (ℓ.pos i₁ + M.length) = m.rev.vtx (-(m.pos j₁)) := by
      rw [m.rev_vtx, Int.neg_neg, ℓ.vtx_seg, ← hM1]
      exact hvM
    exact hs _ _ ⟨hvtx, hB1.symm⟩
  have hR₀ : R₀ ≠ [] := by
    intro hnil
    have hl := congrArg List.length hT
    rw [hnil, List.length_append, List.length_append, length_seg, length_wpow,
      S.length_winv, m.length_V, List.length_nil] at hl
    lomega
  obtain ⟨y, R₁, hy⟩ : ∃ y R₁, R₀ = y :: R₁ := by
    cases R₀ with
    | nil => exact absurd rfl hR₀
    | cons y R₁ => exact ⟨y, R₁, rfl⟩
  refine ⟨ℓ.pos i₁ + n, R₀, j₁ + B, hR₀, ?_⟩
  intro j hj
  refine ⟨?_, i₁, ?_⟩
  · intro x R' hx
    rw [hy, List.cons_append, List.cons_append] at hx
    injection hx with h1 _
    rw [← h1]
    exact hstop y R₁ hy
  · intro i hi
    have hm := ℓ.pos_mono hi
    refine ⟨by lomega, ?_⟩
    have hT' : ∀ Y, M ++ (wpow (S.winv m.V) B ++ Y) =
        seg ℓ.lab (ℓ.pos i₁) n ++ (R₀ ++ Y) := by
      intro Y
      rw [← List.append_assoc, hT, List.append_assoc]
    have e : j - j₁ = B + (j - (j₁ + B)) := by lomega
    rw [hM i j hi (by lomega),
      sg_split ℓ.lab hm (by lomega : ℓ.pos i₁ ≤ ℓ.pos i₁ + (n : Int)),
      ℓ.sg_pos hi, sg_eq_seg, e, wpow_add]
    simp only [List.append_assoc]
    rw [hT']

/-- For two different lines the departure of `ℓ` toward the backward end of
`m` exists. -/
theorem Differ.ray_end (h : Differ ℓ m) :
    ∃ (e : Int) (R : List A) (j₁ : Nat), R ≠ [] ∧ ∀ j, j₁ ≤ j →
      ℓ.IsRay (m.back j) e (R ++ wpow (S.winv m.V) (j - j₁) ++ S.winv m.W) := by
  obtain ⟨i₀, j₀, N, hA⟩ := h.sep.apart (ℓ.vtx 0)
  exact hA.ray_end h.sep_rev

/-- Between the two departures, the stretch after the first e laps also
lies on m. Use one lap for the clock estimate and d laps to exclude a mark. -/
theorem run_between {k : Nat} (pos : 0 < k) (deep : Deep O.pref O.d ℓ.V)
    {e₁ e₂ q : Int} {R₁ R₂ : List A} {j₁ j₂ : Nat}
    (ha : ∀ j, j₁ ≤ j →
      ℓ.IsRay (m.back j) e₁ (R₁ ++ wpow (S.winv m.V) (j - j₁) ++ S.winv m.W))
    (hb : ∀ j, j₂ ≤ j →
      ℓ.IsRay (m.rev.back j) e₂
        (R₂ ++ wpow (S.winv m.rev.V) (j - j₂) ++ S.winv m.rev.W))
    (hq : ℓ.Phase q) (h1 : e₁ ≤ q) (h2 : q + O.e * ℓ.p + k * ℓ.p ≤ e₂) :
    ∃ c', Runs ℓ m (q + O.e * ℓ.p) c' (k * ℓ.p) := by
  have room : (ℓ.p : Int) ≤ k * ℓ.p := by
    rw [← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ pos)
  have hb0 := hb j₂ (Nat.le_refl _)
  rw [Nat.sub_self, wpow_zero, List.append_nil, m.rev_W, S.winv_winv] at hb0
  obtain ⟨y, hy⟩ : ∃ y : Nat, (y : Int) = e₂ - (q + O.e * ℓ.p) + R₂.length :=
    ⟨(e₂ - (q + O.e * ℓ.p) + R₂.length).toNat, by lomega⟩
  obtain ⟨j, hj⟩ : ∃ j, j = max j₁ (max O.d y) := ⟨_, rfl⟩
  have hj1 : j₁ ≤ j := by
    rw [hj]
    exact Nat.le_max_left _ _
  have hj6 : O.d ≤ j := by
    rw [hj]
    exact Nat.le_trans (Nat.le_max_left O.d y) (Nat.le_max_right _ _)
  have hjy : y ≤ j := by
    rw [hj]
    exact Nat.le_trans (Nat.le_max_right O.d y) (Nat.le_max_right _ _)
  obtain ⟨L, hL⟩ := (ha j hj1).ahead hb0 deep hq h1 (by lomega)
  have hcross : O.pref ((m.back j)⁻¹ * m.rev.back j₂) = m.W ++ wpow m.V (j + j₂) ++ m.Z :=
    m.far_cross (by lomega)
  rw [hcross] at hL
  obtain ⟨Y, hY⟩ : ∃ Y, Y = sg ℓ.lab (q + O.e * ℓ.p) e₂ ++ R₂ := ⟨_, rfl⟩
  have hL2 : ((L ++ [ℓ.lab (-1)]) ++ Y) ++ m.Z = (m.W ++ wpow m.V (j + j₂)) ++ m.Z := by
    rw [hL, hY]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hL3 := List.append_cancel_right hL2
  have hYlen : ((Y.length : Nat) : Int) = y := by
    rw [hY, List.length_append, hy]
    have h3 := length_sg ℓ.lab (by lomega : q + O.e * (ℓ.p : Int) ≤ e₂)
    lomega
  have hjl : j + j₂ ≤ (j + j₂) * m.p := Nat.le_mul_of_pos_right _ m.p_pos
  obtain ⟨M', hM', _⟩ := suffix_cut hL3.symm (by rw [length_wpow, m.length_V]; lomega)
  -- the place of the stretch on `m`
  let c' : Int := -(m.pos j₂) - y
  have hpj := m.pos_le j
  have hpj2 := m.pos_le j₂
  have hc1 : m.pos j ≤ c' := by lomega
  have hc2 : c' ≤ -(m.pos j₂) := by lomega
  have hsg := m.sg_phase (m.phase_pos j) (j + j₂) (m.pos_neg_add j j₂)
  rw [sg_split m.lab hc1 hc2, hM'] at hsg
  have hlen2 : (sg m.lab c' (-(m.pos j₂))).length = Y.length := by
    have h3 := length_sg m.lab hc2
    lomega
  have hYm : sg m.lab c' (-(m.pos j₂)) = Y := (List.append_inj' hsg hlen2).2
  -- the same vertex
  have g1 : ℓ.vtx (q + O.e * ℓ.p) * S.ev Y * S.ev m.Z = m.rev.back j₂ := by
    rw [← hb0.ev, ℓ.vtx_sg (by lomega : q + O.e * (ℓ.p : Int) ≤ e₂), hY, S.ev_append,
      S.ev_append]
    group
  have g2 : m.vtx c' * S.ev Y * S.ev m.Z = m.rev.back j₂ := by
    rw [m.rev_back, m.vtx_sg hc2, hYm]
  have hv : ℓ.vtx (q + O.e * ℓ.p) = m.vtx c' :=
    mul_right_cancel (mul_right_cancel (g1.trans g2.symm))
  -- the same letters
  have hl : seg ℓ.lab (q + O.e * ℓ.p) (k * ℓ.p) = seg m.lab c' (k * ℓ.p) := by
    have s1 := sg_split ℓ.lab
      (by lomega : q + O.e * (ℓ.p : Int) ≤ q + O.e * ℓ.p + ((k * ℓ.p : Nat) : Int))
      (by lomega : q + O.e * (ℓ.p : Int) + ((k * ℓ.p : Nat) : Int) ≤ e₂)
    have s2 := sg_split m.lab (by lomega : c' ≤ c' + ((k * ℓ.p : Nat) : Int))
      (by lomega : c' + ((k * ℓ.p : Nat) : Int) ≤ -(m.pos j₂))
    rw [hY, s1, s2, sg_eq_seg, sg_eq_seg, List.append_assoc] at hYm
    exact (List.append_inj hYm (by rw [length_seg, length_seg])).1.symm
  exact ⟨c', hv, hl⟩

end Line

end Paths
