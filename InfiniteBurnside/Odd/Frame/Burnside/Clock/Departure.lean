import InfiniteBurnside.Odd.Frame.Burnside.Clock.Tree
import InfiniteBurnside.Odd.Frame.Burnside.Paths.Coordinates

set_option autoImplicit false

/-!
# The run on a line, along the paths from an end of another

For two different lines `ℓ` and `n` the path from far back on `ℓ` to the
forward end of `n` is: a word `U i` that ends just before the path joins `n`,
then `n` from the position `s` on, then the collar.  `σ` is the coordinate of
that joint along the path, where the coordinate along a path extends the one of
`ℓ`: a cut `c` of the path from the far point `i` has `|W| + (c - pos i)`
letters before it.
-/

namespace Paths

variable {G : Type} [Grp G] {A : Type} {S : Gens G A}

namespace Line

variable {O : Old S}

/-- The run on `n` along the paths from the backward end of `ℓ`. -/
structure Run (ℓ n : Line O) where
  s : Int
  σ : Int
  U : Nat → List A
  i₁ : Nat
  j₁ : Nat
  len : ∀ i, i₁ ≤ i → ((U i).length : Int) = ℓ.W.length + (σ - ℓ.pos i)
  word : ∀ i j, i₁ ≤ i → j₁ ≤ j → s ≤ -(n.pos j) ∧
    ℓ.far i (n.rev.back j) = U i ++ sg n.lab s (-(n.pos j)) ++ n.Z
  last : ∀ i, i₁ ≤ i → ∃ L x, U i = L ++ [x] ∧ x ≠ n.lab (s - 1)
  src : ∀ i, i₁ ≤ i → ℓ.back i * S.ev (U i) = n.vtx s
  /-- a mark of `n` on a path from far back on `ℓ` lies on this run -/
  mark : ∀ i q P T, i₁ ≤ i → n.Phase q → O.Pref (P ++ wpow n.V O.d ++ T) →
    n.vtx q * (S.ev P)⁻¹ = ℓ.back i → s ≤ q ∧ P = U i ++ sg n.lab s q

theorem exists_run {ℓ n : Line O} (h : Differ ℓ n) : Nonempty (Run ℓ n) := by
  obtain ⟨e, R, i₂, hR, hray⟩ := h.symm.rev_left.ray_end
  obtain ⟨a₀, b₀, N, hA⟩ := h.rev_right.sep.apart (ℓ.vtx 0)
  obtain ⟨i₃, j₃, M, hM⟩ := hA.two_ended
  obtain ⟨x, R₁, hx⟩ : ∃ x R₁, R = x :: R₁ := by
    cases R with
    | nil => exact absurd rfl hR
    | cons x R₁ => exact ⟨x, R₁, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Nat → List A, ∀ i, U i =
      S.winv (R ++ wpow (S.winv ℓ.V) (i - i₂) ++ S.winv ℓ.W) := ⟨_, fun _ => rfl⟩
  have hU2 : ∀ i, U i = ℓ.W ++ wpow ℓ.V (i - i₂) ++ S.winv R := by
    intro i
    rw [hU, S.winv_append, S.winv_append, S.winv_winv, S.winv_wpow, S.winv_winv,
      List.append_assoc]
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ = max i₂ i₃ := ⟨_, rfl⟩
  have h2 : i₂ ≤ i₁ := by rw [hi₁]; exact Nat.le_max_left _ _
  have h3 : i₃ ≤ i₁ := by rw [hi₁]; exact Nat.le_max_right _ _
  -- at the index `i₁` the ray of the reversed line gives the form for large `j`
  obtain ⟨j₀, hj₀, lj, fj⟩ := (hray i₁ h2).at j₃
  have swap : ℓ.far i₁ (n.rev.back j₀) = U i₁ ++ sg n.lab (-e) (-(n.pos j₀)) ++ n.Z := by
    have h4 := far_swap ℓ n.rev i₁ j₀
    rw [fj] at h4
    have h5 := congrArg S.winv h4
    rw [S.winv_winv, S.winv_append, ← hU, S.winv_append, n.rev_sg, S.winv_winv, n.rev_W,
      S.winv_winv, ← List.append_assoc] at h5
    exact h5.symm
  have hle : ∀ j, j₀ ≤ j → -e ≤ -(n.pos j) := by
    intro j hj
    have h5 := n.pos_mono hj
    have h6 : n.pos j₀ ≤ e := lj
    omega
  have word : ∀ i j, i₁ ≤ i → j₀ ≤ j →
      ℓ.far i (n.rev.back j) = U i ++ sg n.lab (-e) (-(n.pos j)) ++ n.Z := by
    intro i j hi hj
    have g0 := hM i₁ j₀ h3 hj₀
    have g1 := hM i j (by omega) (by omega)
    rw [n.rev_V, n.rev_W, S.winv_winv, S.winv_winv] at g0 g1
    rw [swap, hU2] at g0
    -- the part between the collars at `(i₁, j₀)`
    have g2 : wpow ℓ.V (i₁ - i₂) ++ S.winv R ++ sg n.lab (-e) (-(n.pos j₀)) =
        wpow ℓ.V (i₁ - i₃) ++ M ++ wpow n.V (j₀ - j₃) := by
      apply List.append_cancel_left (as := ℓ.W)
      apply List.append_cancel_right (bs := n.Z)
      simpa only [List.append_assoc] using g0
    have e1 : i - i₃ = (i - i₁) + (i₁ - i₃) := by omega
    have e2 : j - j₃ = (j₀ - j₃) + (j - j₀) := by omega
    have e3 : i - i₂ = (i - i₁) + (i₁ - i₂) := by omega
    have e4 : -(n.pos j) = -(n.pos j₀) + ((j - j₀ : Nat) : Int) * n.p := by
      unfold pos
      have : ((j - j₀ : Nat) : Int) = (j : Int) - j₀ := by omega
      rw [this, Int.sub_mul]
      omega
    have e5 : sg n.lab (-e) (-(n.pos j)) =
        sg n.lab (-e) (-(n.pos j₀)) ++ wpow n.V (j - j₀) := by
      have hph : n.Phase (-(n.pos j₀)) := by
        refine ⟨j₀, ?_⟩
        unfold pos
        omega
      have h7 := n.pos_mono hj
      rw [sg_split n.lab (hle j₀ (Nat.le_refl _))
        (by omega : -(n.pos j₀) ≤ -(n.pos j)), n.sg_phase hph (j - j₀) e4]
    have g3 : ∀ Y, wpow ℓ.V (i₁ - i₂) ++ (S.winv R ++
        (sg n.lab (-e) (-(n.pos j₀)) ++ Y)) =
        wpow ℓ.V (i₁ - i₃) ++ (M ++ (wpow n.V (j₀ - j₃) ++ Y)) := by
      intro Y
      have := congrArg (· ++ Y) g2
      simpa only [List.append_assoc] using this
    rw [g1, hU2, e5, e1, e2, e3]
    simp only [wpow_add, List.append_assoc]
    rw [g3]
  refine ⟨{
    s := -e
    σ := R.length - i₂ * ℓ.p
    U := U
    i₁ := i₁
    j₁ := j₀
    len := ?_
    word := fun i j hi hj => ⟨hle j hj, word i j hi hj⟩
    last := ?_
    src := ?_
    mark := ?_ }⟩
  · intro i hi
    rw [hU2]
    simp only [List.length_append, length_wpow, S.length_winv, ℓ.length_V]
    have h5 : (((i - i₂) * ℓ.p : Nat) : Int) = (i : Int) * ℓ.p - i₂ * ℓ.p := by
      have : ((i - i₂ : Nat) : Int) = (i : Int) - i₂ := by omega
      rw [Int.natCast_mul, this, Int.sub_mul]
    unfold pos
    omega
  · intro i hi
    refine ⟨S.winv (R₁ ++ wpow (S.winv ℓ.V) (i - i₂) ++ S.winv ℓ.W), S.bar x, ?_, ?_⟩
    · rw [hU, hx, List.cons_append, List.cons_append, S.winv_cons]
    · intro hc
      have h5 := (hray i (by omega)).stop x
        (R₁ ++ wpow (S.winv ℓ.V) (i - i₂) ++ S.winv ℓ.W)
        (by rw [hx, List.cons_append, List.cons_append])
      apply h5
      rw [n.rev_lab, ← hc, S.bar_bar]
  · intro i hi
    have h5 := (hray i (by omega)).ev
    rw [n.rev_vtx] at h5
    rw [hU, S.ev_winv, ← h5]
    group
  · intro i q P T hi hq hw ha
    obtain ⟨l1, f1⟩ := (hray i (by omega)).before_mark hw hq ha
    refine ⟨l1, ?_⟩
    rw [f1, hU]

end Line

end Paths
