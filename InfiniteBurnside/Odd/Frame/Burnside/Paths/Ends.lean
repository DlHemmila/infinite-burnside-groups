import InfiniteBurnside.Odd.Frame.Burnside.Paths.Marks

set_option autoImplicit false

/-!
# Branches and the change of reading

For one line and the paths from its two ends to a point `z`.

* `Line.rev_rev`: reversing a line twice gives the line back, so every
  statement about the backward end has its mirror at the forward end.
* `IsRay.rest_mark`.  A mark on the path from
  one end, after its departure, has its last letter and everything after it on
  the path from the other end.  So the part of each path that is not shared
  with the other has no whole mark.
* `IsRay.before_suffix_free`: the same, for a common suffix that cannot be
  extended.
* `IsRay.branch`, `IsRay.rev_branch`.  The rest of the path
  from one end is a part without a mark followed by the longest suffix that it
  shares with the paths from the other end.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

theorem head_of_append {X A₁ R₀ : List A} {x c : A} (h : X ++ x :: A₁ = c :: R₀)
    (A₂ : List A) : ∃ R₂, X ++ x :: A₂ = c :: R₂ := by
  cases X with
  | nil =>
    rw [List.nil_append] at h
    injection h with h1 _
    exact ⟨A₂, by rw [List.nil_append, h1]⟩
  | cons x₀ X' =>
    rw [List.cons_append] at h
    injection h with h1 _
    exact ⟨X' ++ x :: A₂, by rw [List.cons_append, h1]⟩

theorem nil_or_snoc (l : List A) : l = [] ∨ ∃ L b, l = L ++ [b] := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    right
    rcases ih with rfl | ⟨L, b, rfl⟩
    · exact ⟨[], a, rfl⟩
    · exact ⟨a :: L, b, rfl⟩

theorem nil_ne_snoc (B : List A) (x : A) : ([] : List A) ≠ B ++ [x] := by
  intro h
  have h1 := congrArg List.length h
  rw [List.length_append, List.length_nil, List.length_singleton] at h1
  lomega

/-- Two words have a longest common suffix. -/
theorem common_suffix (R K : List A) :
    ∃ D K₀ T, R = D ++ T ∧ K = K₀ ++ T ∧
      ∀ B B' x x', D = B ++ [x] → K₀ = B' ++ [x'] → x ≠ x' := by
  obtain ⟨n, hn⟩ : ∃ n, n = R.length := ⟨_, rfl⟩
  induction n generalizing R K with
  | zero =>
    have hR : R = [] := List.eq_nil_of_length_eq_zero hn.symm
    refine ⟨[], K, [], by rw [hR, List.nil_append], (List.append_nil K).symm, ?_⟩
    intro B B' x x' hB _
    exact absurd hB (nil_ne_snoc B x)
  | succ n ih =>
    rcases nil_or_snoc R with hR | ⟨R₁, b, hR⟩
    · rw [hR] at hn
      exact absurd hn (Nat.succ_ne_zero n)
    · rcases nil_or_snoc K with hK | ⟨K₁, c, hK⟩
      · refine ⟨R, [], [], (List.append_nil R).symm, by rw [hK, List.nil_append], ?_⟩
        intro B B' x x' _ hB'
        exact absurd hB' (nil_ne_snoc B' x')
      · by_cases hbc : b = c
        · have hlen : n = R₁.length := by
            rw [hR, List.length_append, List.length_singleton] at hn
            lomega
          obtain ⟨D, K₀, T, h1, h2, h3⟩ := ih R₁ K₁ hlen
          refine ⟨D, K₀, T ++ [b], ?_, ?_, h3⟩
          · rw [hR, h1, List.append_assoc]
          · rw [hK, h2, hbc, List.append_assoc]
        · refine ⟨R, K, [], (List.append_nil R).symm, (List.append_nil K).symm, ?_⟩
          intro B B' x x' hB hB'
          rw [hR] at hB
          rw [hK] at hB'
          have e1 := (List.append_inj' hB rfl).2
          have e2 := (List.append_inj' hB' rfl).2
          injection e1 with e1
          injection e2 with e2
          rw [← e1, ← e2]
          exact hbc

namespace Line

variable {O : Old S}

/-- Two lines with the same data are equal. -/
theorem ext {ℓ₁ ℓ₂ : Line O} (h1 : ℓ₁.vtx = ℓ₂.vtx) (h2 : ℓ₁.lab = ℓ₂.lab)
    (h3 : ℓ₁.p = ℓ₂.p) (h4 : ℓ₁.W = ℓ₂.W) (h5 : ℓ₁.Z = ℓ₂.Z) : ℓ₁ = ℓ₂ := by
  cases ℓ₁
  cases ℓ₂
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5
  rfl

variable (ℓ : Line O)

/-- Reversing twice gives the line back. -/
theorem rev_rev : ℓ.rev.rev = ℓ := by
  apply ext
  · funext i
    show ℓ.vtx (-(-i)) = ℓ.vtx i
    rw [Int.neg_neg]
  · funext i
    show S.bar (S.bar (ℓ.lab (-(-i - 1) - 1))) = ℓ.lab i
    rw [S.bar_bar]
    have e : -(-i - 1) - 1 = i := by lomega
    rw [e]
  · rfl
  · exact S.winv_winv ℓ.W
  · exact S.winv_winv ℓ.Z

variable {ℓ}

/--  A mark on the rest of the path from the backward end of a line
has its last letter, and everything after it, on the path from the forward
end to the same point. -/
theorem IsRay.rest_mark {z : G} {e : Int} {R U X Y : List A}
    (h : ℓ.IsRay z e R) (hU : O.Lap U) (d : R = X ++ wpow U O.d ++ Y) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j →
      ∃ U' y L, U = U' ++ [y] ∧ ℓ.rev.far j z = L ++ y :: Y := by
  obtain ⟨i, hi6, li, fi⟩ := h.at O.d
  refine ⟨(e + 1).toNat, ?_⟩
  intro j hj
  have hj2 := ℓ.pos_le j
  have hi2 := ℓ.pos_le i
  have hQ : -ℓ.pos j = ℓ.pos i + ((i + j : Nat) : Int) * ℓ.p := by
    unfold pos
    rw [Int.natCast_add, Int.add_mul]
    lomega
  have hcross := ℓ.cross_pow (k := i + j) (by lomega)
  have hsg : sg ℓ.lab (ℓ.pos i) (-ℓ.pos j) = wpow ℓ.V (i + j) :=
    ℓ.sg_phase (ℓ.phase_pos i) (i + j) hQ
  have hval : S.ev (ℓ.far i z) =
      S.ev (ℓ.W ++ wpow ℓ.V (i + j) ++ ℓ.Z) * S.ev (ℓ.rev.far j z) := by
    have hrp : ℓ.rev.pos j = ℓ.pos j := rfl
    rw [ℓ.ev_far, ℓ.rev.ev_far, ℓ.rev_vtx, ℓ.rev_W, S.ev_winv, S.ev_append, S.ev_append,
      ← hsg, ℓ.ev_sg (by lomega : ℓ.pos i ≤ -ℓ.pos j), hrp]
    group
  have hd : ℓ.far i z = (ℓ.W ++ sg ℓ.lab (ℓ.pos i) e ++ X) ++ wpow U O.d ++ Y := by
    rw [fi, d]
    simp only [List.append_assoc]
  rcases Old.Pref.cover (ℓ.far_pref i z) hcross (ℓ.rev.far_pref j z) hval hU hd with
    ⟨x, U', R₁, hUx, hR⟩ | ⟨U', y, L, hUy, hL⟩
  · exfalso
    subst hUx
    rw [← hsg] at hR
    simp only [List.append_assoc] at hR
    have hR2 := List.append_cancel_left hR
    obtain ⟨R₀, hR₀⟩ := sg_append_eq hR2.symm li (by lomega : e < -ℓ.pos j)
    obtain ⟨R₂, hR₂⟩ := head_of_append hR₀ (U' ++ wpow (x :: U') O.e ++ Y)
    have hRe : R = ℓ.lab e :: R₂ := by
      rw [d, ← hR₂, show wpow (x :: U') O.d = x :: (U' ++ wpow (x :: U') O.e) from rfl]
      simp only [List.append_assoc, List.cons_append]
    exact absurd rfl (h.stop _ _ hRe)
  · exact ⟨U', y, L, hUy, hL⟩

/--  Cut the rest of the path from the backward end before a suffix
that it shares with the path from the forward end, where the letters before
that suffix on the two paths differ.  The part before the cut has no mark. -/
theorem IsRay.before_suffix_free {z : G} {e : Int} {R D T : List A}
    (h : ℓ.IsRay z e R) (d : R = D ++ T)
    (hmax : ∃ j₀ : Nat, ∀ j, j₀ ≤ j →
      ∀ B L x, D = B ++ [x] → ℓ.rev.far j z = L ++ x :: T → False) :
    O.Free D := by
  intro U hU X Y hD
  obtain ⟨j₀, hmax⟩ := hmax
  have d2 : R = X ++ wpow U O.d ++ (Y ++ T) := by
    rw [d, hD]
    simp only [List.append_assoc]
  obtain ⟨j₁, hj₁⟩ := h.rest_mark hU d2
  obtain ⟨U', y, L, hUy, hL⟩ := hj₁ (max j₀ j₁) (Nat.le_max_right _ _)
  rcases nil_or_snoc Y with hY | ⟨Y₀, x, hY⟩
  · subst hY
    refine hmax (max j₀ j₁) (Nat.le_max_left _ _) (X ++ wpow U O.e ++ U') L y ?_ hL
    have eU : ∀ M : List A, M ++ U = M ++ U' ++ [y] := by
      intro M
      rw [hUy, List.append_assoc]
    rw [hD, show wpow U O.d = wpow U O.e ++ U from wpow_succ' U O.e, eU (wpow U O.e)]
    simp only [List.append_assoc, List.append_nil]
  · subst hY
    refine hmax (max j₀ j₁) (Nat.le_max_left _ _) (X ++ wpow U O.d ++ Y₀) (L ++ y :: Y₀) x ?_ ?_
    · rw [hD]
      simp only [List.append_assoc]
    · rw [hL]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Branches.  The rest of the path from the backward end to `z` is a
part without a mark followed by a suffix `T` that the paths from the forward
end to `z` share, and `T` is the longest such suffix. -/
theorem IsRay.branch {z : G} {e : Int} {R : List A} (h : ℓ.IsRay z e R) :
    ∃ D T, R = D ++ T ∧ O.Free D ∧ ∃ j₀ : Nat, ∀ j, j₀ ≤ j →
      (∃ L, ℓ.rev.far j z = L ++ T) ∧
        ∀ B L x, D = B ++ [x] → ℓ.rev.far j z = L ++ x :: T → False := by
  obtain ⟨e', R', h'⟩ := ℓ.rev.exists_ray z
  obtain ⟨i₀, hi₀⟩ := h'.reads
  obtain ⟨j₁, hj₁, hj₂⟩ : ∃ j₁ : Nat, i₀ ≤ j₁ ∧ (R.length : Int) - e' ≤ j₁ :=
    ⟨i₀ + ((R.length : Int) - e').toNat, by lomega, by lomega⟩
  obtain ⟨l₁, _⟩ := hi₀ j₁ hj₁
  obtain ⟨D, K₀, T, hR, hK, hmax⟩ :=
    common_suffix R (sg ℓ.rev.lab (ℓ.rev.pos j₁) e' ++ R')
  have key : ∀ j, j₁ ≤ j → ℓ.rev.far j z =
      (ℓ.rev.W ++ sg ℓ.rev.lab (ℓ.rev.pos j) (ℓ.rev.pos j₁) ++ K₀) ++ T := by
    intro j hj
    obtain ⟨_, fj⟩ := hi₀ j (by lomega)
    rw [fj, sg_split ℓ.rev.lab (ℓ.rev.pos_mono hj) l₁]
    simp only [List.append_assoc]
    rw [hK]
  have hsecond : ∀ j, j₁ ≤ j → ∀ B L x, D = B ++ [x] →
      ℓ.rev.far j z = L ++ x :: T → False := by
    intro j hj B L x hD hf
    rw [key j hj] at hf
    have e1 : ℓ.rev.W ++ sg ℓ.rev.lab (ℓ.rev.pos j) (ℓ.rev.pos j₁) ++ K₀ = L ++ [x] := by
      apply List.append_cancel_right (bs := T)
      rw [hf]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rcases nil_or_snoc K₀ with hK₀ | ⟨B', x', hK₀⟩
    · -- the tail of the forward paths is longer than `R`
      rw [hK₀, List.nil_append] at hK
      have n1 := congrArg List.length hK
      have n2 := congrArg List.length hR
      rw [List.length_append] at n1
      rw [hD, List.length_append, List.length_append, List.length_singleton] at n2
      have n3 := length_sg ℓ.rev.lab l₁
      have n4 := ℓ.rev.pos_le j₁
      lomega
    · rw [hK₀, ← List.append_assoc] at e1
      have e2 := (List.append_inj' e1 rfl).2
      injection e2 with e2
      exact hmax B B' x x' hD hK₀ e2.symm
  refine ⟨D, T, hR, h.before_suffix_free hR ⟨j₁, hsecond⟩, j₁, ?_⟩
  intro j hj
  exact ⟨⟨_, key j hj⟩, hsecond j hj⟩

/-- The same at the forward end. -/
theorem IsRay.rev_branch {z : G} {e' : Int} {R' : List A} (h' : ℓ.rev.IsRay z e' R') :
    ∃ D T, R' = D ++ T ∧ O.Free D ∧ ∃ j₀ : Nat, ∀ j, j₀ ≤ j →
      (∃ L, ℓ.far j z = L ++ T) ∧
        ∀ B L x, D = B ++ [x] → ℓ.far j z = L ++ x :: T → False := by
  have h := h'.branch
  rw [ℓ.rev_rev] at h
  exact h

end Line

end Paths

/-!
# Paths between the ends of two lines

Two lines `ℓ` and `m`, and the paths from far back on `ℓ` to far back on `m`.

* `Apart ℓ m o i₀ j₀ N`: the backward ends of the two lines are different, in
  this form: the paths from far back on `ℓ` and from far back on `m` to the
  point `o` never share more than their last `N` letters.
* `Apart.starts`: then the path from far back on `ℓ` to any far point of `m`
  starts with the collar and a mark of `ℓ`.
* `far_grow`: a path that starts with the collar and a mark only gains laps at
  its start when the far point moves back.
* `Apart.two_ended`: the path from the far point `i` of `ℓ` to the far
  point `j` of `m` is, from some indices on, a fixed middle word between the
  two collars, with `i - i₁` further laps of `ℓ` at its start and `j - j₁`
  further laps of `m` at its end.

The forward end of a line is the backward end of the reversed line, so the
four pairs of ends of two lines are all covered.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

/-- A mark, split before its last letter. -/
theorem snoc_mark (e : Nat) {P U U' T : List A} {y : A} (hU : U = U' ++ [y]) :
    P ++ wpow U (e + 1) ++ T = (P ++ wpow U e ++ U') ++ y :: T := by
  rw [show wpow U (e + 1) = wpow U e ++ U from wpow_succ' U e]
  obtain ⟨M, hM⟩ : ∃ M, M = wpow U e := ⟨_, rfl⟩
  rw [← hM, hU]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

namespace Line

variable {O : Old S} {ℓ m : Line O}

/-- The backward ends of `ℓ` and `m` are apart: from the indices `i₀`, `j₀` on,
the paths from the two far points to `o` share at most their last `N`
letters. -/
def Apart (ℓ m : Line O) (o : G) (i₀ j₀ N : Nat) : Prop :=
  ∀ i j, i₀ ≤ i → j₀ ≤ j → ∀ L L' T, ℓ.far i o = L ++ T → m.far j o = L' ++ T → T.length ≤ N

theorem Apart.symm {o : G} {i₀ j₀ N : Nat} (h : Apart ℓ m o i₀ j₀ N) : Apart m ℓ o j₀ i₀ N :=
  fun j i hj hi L' L T f' f => h i j hi hj L L' T f f'

/-- The path between two far points, read from the other side. -/
theorem far_swap (ℓ m : Line O) (i j : Nat) :
    m.far j (ℓ.back i) = S.winv (ℓ.far i (m.back j)) := by
  unfold far
  rw [← O.pref_inv]
  congr 1
  group

/-- A path from the far point that starts with the collar and a mark only
gains laps at its start when the far point moves back. -/
theorem far_grow {a : G} {i : Nat} {T : List A} (h : ℓ.far i a = ℓ.W ++ wpow ℓ.V O.d ++ T)
    {i' : Nat} (hi : i ≤ i') :
    ℓ.far i' a = ℓ.W ++ wpow ℓ.V (i' - i) ++ (wpow ℓ.V O.d ++ T) := by
  have hP : O.Pref (ℓ.W ++ wpow ℓ.V O.d ++ T) := by
    rw [← h]
    exact ℓ.far_pref i a
  have hsp : O.Pref (ℓ.W ++ wpow ℓ.V (i' - i + O.d) ++ T) :=
    Old.Pref.splice ℓ.lapV hP hP (by lomega)
  have e3 : ℓ.W ++ wpow ℓ.V (i' - i) ++ (wpow ℓ.V O.d ++ T) =
      ℓ.W ++ wpow ℓ.V (i' - i + O.d) ++ T := by
    rw [wpow_add]
    simp only [List.append_assoc]
  rw [e3]
  apply ℓ.far_eq hsp
  have hv := ℓ.ev_far i a
  rw [h] at hv
  have hv2 : S.ev (wpow ℓ.V O.d) * S.ev T = (ℓ.vtx (ℓ.pos i))⁻¹ * a := by
    apply mul_left_cancel (a := S.ev ℓ.W)
    rw [← hv, S.ev_append, S.ev_append, mul_assoc]
  have hpos := ℓ.vtx_sg (ℓ.pos_mono hi)
  rw [ℓ.sg_pos hi] at hpos
  rw [wpow_add, S.ev_append, S.ev_append, S.ev_append]
  simp only [mul_assoc]
  rw [hv2, hpos]
  group

/-- If the ends are apart, the path from far back on `ℓ` to any far point of
`m` starts with the collar and a mark of `ℓ`. -/
theorem Apart.starts {o : G} {i₀ j₀ N : Nat} (h : Apart ℓ m o i₀ j₀ N) :
    ∃ i₁ : Nat, ∀ i j, i₁ ≤ i → j₀ ≤ j →
      ∃ T, ℓ.far i (m.back j) = ℓ.W ++ wpow ℓ.V O.d ++ T := by
  obtain ⟨e, R, hr⟩ := ℓ.exists_ray o
  obtain ⟨i₂, hi₂⟩ := hr.reads
  refine ⟨max (max i₀ i₂) ((N : Int) + 2 * (O.d * ℓ.p) - e).toNat, ?_⟩
  intro i j hi hj
  have hi0 : i₀ ≤ i :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hi)
  have hi2 : i₂ ≤ i :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hi)
  have hi3 : ((N : Int) + 2 * (O.d * ℓ.p) - e).toNat ≤ i := Nat.le_trans (Nat.le_max_right _ _) hi
  obtain ⟨li, fi⟩ := hi₂ i hi2
  have hpl := ℓ.pos_le i
  have hroom : ℓ.pos i + 2 * (O.d * ℓ.p) + N ≤ e := by lomega
  have hph := ℓ.phase_pos i
  have hq : ℓ.Phase (ℓ.pos i + O.d * ℓ.p) := hph.add O.d
  have hd : ℓ.far i o = (ℓ.W ++ wpow ℓ.V O.d) ++ wpow ℓ.V O.d ++
      (sg ℓ.lab (ℓ.pos i + 2 * (O.d * ℓ.p)) e ++ R) := by
    rw [fi, sg_split ℓ.lab (by lomega : ℓ.pos i ≤ ℓ.pos i + O.d * ℓ.p)
        (by lomega : ℓ.pos i + O.d * ℓ.p ≤ e),
      sg_split ℓ.lab (by lomega : ℓ.pos i + O.d * ℓ.p ≤ ℓ.pos i + O.d * ℓ.p + O.d * ℓ.p)
        (by lomega : ℓ.pos i + O.d * ℓ.p + O.d * ℓ.p ≤ e),
      ℓ.sg_mark hph, ℓ.sg_mark hq]
    have e12 : ℓ.pos i + O.d * (ℓ.p : Int) + O.d * ℓ.p = ℓ.pos i + 2 * (O.d * ℓ.p) := by lomega
    rw [e12]
    simp only [List.append_assoc]
  have hval : S.ev (ℓ.far i o) = S.ev (ℓ.far i (m.back j)) * S.ev (m.far j o) := by
    rw [ℓ.ev_far, ℓ.ev_far, m.ev_far]
    unfold back
    group
  rcases Old.Pref.cover (ℓ.far_pref i o) (ℓ.far_pref i (m.back j)) (m.far_pref j o) hval
    ℓ.lapV hd with ⟨x, U', R₁, _, hR⟩ | ⟨U', y, L, hV, hL⟩
  · exact ⟨x :: R₁, hR⟩
  · exfalso
    have hlen := h i j hi0 hj _ _ _ (hd.trans (snoc_mark O.e hV)) hL
    have n1 := length_sg ℓ.lab (by lomega : ℓ.pos i + 2 * (O.d * ℓ.p) ≤ e)
    simp only [List.length_cons, List.length_append] at hlen
    lomega

/-- Stabilization for two ends.  From some indices on, the path from
the far point `i` of `ℓ` to the far point `j` of `m` is a fixed middle word
between the two collars, with further laps of `ℓ` at its start and of `m` at
its end. -/
theorem Apart.two_ended {o : G} {i₀ j₀ N : Nat} (h : Apart ℓ m o i₀ j₀ N) :
    ∃ (i₁ j₁ : Nat) (M : List A), ∀ i j, i₁ ≤ i → j₁ ≤ j →
      ℓ.far i (m.back j) =
        ℓ.W ++ wpow ℓ.V (i - i₁) ++ M ++ wpow (S.winv m.V) (j - j₁) ++ S.winv m.W := by
  obtain ⟨a₁, ha⟩ := h.starts
  obtain ⟨b₁, hb⟩ := h.symm.starts
  obtain ⟨a, haa⟩ : ∃ a, a = max a₁ i₀ := ⟨_, rfl⟩
  let I := a + m.W.length
  obtain ⟨J, hJ⟩ : ∃ J, J = max b₁ j₀ := ⟨_, rfl⟩
  have ha1 : a₁ ≤ a := by
    rw [haa]
    exact Nat.le_max_left _ _
  have ha0 : i₀ ≤ a := by
    rw [haa]
    exact Nat.le_max_right _ _
  have hJb : b₁ ≤ J := by
    rw [hJ]
    exact Nat.le_max_left _ _
  have hJ0 : j₀ ≤ J := by
    rw [hJ]
    exact Nat.le_max_right _ _
  -- the side of `m`, at the index `I` of `ℓ`
  obtain ⟨T', hT'⟩ := hb J I hJb (by lomega)
  obtain ⟨X, hX⟩ : ∃ X, X = wpow m.V O.d ++ T' := ⟨_, rfl⟩
  have hside : ∀ j, J ≤ j →
      ℓ.far I (m.back j) = S.winv X ++ wpow (S.winv m.V) (j - J) ++ S.winv m.W := by
    intro j hj
    have hg := far_grow hT' hj
    rw [← hX] at hg
    have e1 := congrArg S.winv (far_swap ℓ m I j)
    rw [S.winv_winv, hg, S.winv_append, S.winv_append, S.winv_wpow,
      ← List.append_assoc] at e1
    exact e1.symm
  -- the side of `ℓ`
  obtain ⟨Ta, hTa⟩ := ha a J ha1 hJ0
  have hIJ := far_grow hTa (by lomega : a ≤ I)
  have hsJ := hside J (Nat.le_refl J)
  rw [Nat.sub_self, wpow_zero, List.append_nil] at hsJ
  have hlen : ℓ.W.length ≤ (S.winv X).length := by
    have h1 := congrArg List.length (hIJ.symm.trans hsJ)
    simp only [List.length_append, length_wpow, S.length_winv, ℓ.length_V] at h1
    have h2 : I - a ≤ (I - a) * ℓ.p := Nat.le_mul_of_pos_right _ ℓ.p_pos
    rw [S.length_winv]
    lomega
  obtain ⟨M, hM⟩ : ∃ M, S.winv X = ℓ.W ++ M := by
    have h1 := hsJ.symm.trans hIJ
    rw [List.append_assoc] at h1
    rcases List.append_eq_append_iff.mp h1 with ⟨a', h2, _⟩ | ⟨c', h2, _⟩
    · have h3 := congrArg List.length h2
      rw [List.length_append] at h3
      have ha' : a' = [] := List.eq_nil_of_length_eq_zero (by lomega)
      rw [ha', List.append_nil] at h2
      exact ⟨[], by rw [List.append_nil, h2]⟩
    · exact ⟨c', h2⟩
  refine ⟨I, J, M, ?_⟩
  intro i j hi hj
  obtain ⟨Tj, hTj⟩ := ha I j (by lomega) (by lomega)
  have hg := far_grow hTj hi
  have h1 := hTj.symm.trans (hside j hj)
  rw [hM] at h1
  simp only [List.append_assoc] at h1
  have h2 := List.append_cancel_left h1
  rw [hg, h2]
  simp only [List.append_assoc]

end Line

end Paths
