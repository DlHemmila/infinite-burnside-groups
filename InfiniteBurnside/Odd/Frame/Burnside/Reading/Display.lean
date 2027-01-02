import InfiniteBurnside.Odd.Frame.Burnside.Clock.LowerArm

set_option autoImplicit false

/-!
# Five laps of a later circle on the paths from `X⁻`

`Vis hX s w v o β`: the paths from far back on `X` to `s` read the `v`-periodic sequence `w`, whose
lap is a lap of a later circle, from the position `β` to `5 v`; position `0` of `w` has the
coordinate `o`. From `X⁻` itself `β = 0` for five laps and `β = v` for four; the other fields are
for the change of end. `Full`: the lines of the scene are all current lines.
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

namespace Line

variable {ℓ m n : Line O} {c : Int}

/-- `gap` for a mark given as a word: a mark on the path to the forward end of `n`
that ends by the start of the run begins before the birth. -/
theorem Run.gap_word (τ : Run ℓ n) {V : List A} (hV : O.Lap V) {c₀ : Int}
    (hr : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P T,
      ℓ.far i (n.rev.back j) = P ++ wpow V O.d ++ T ∧
        (P.length : Int) = ℓ.W.length + (c₀ - ℓ.pos i))
    (h3 : c₀ + ((wpow V O.d).length : Int) ≤ τ.σ) :
    Agree ℓ n.rev.back n.back (c₀ + 1) := by
  obtain ⟨j₀, hr⟩ := hr
  refine ⟨j₀ + τ.j₁ + O.d + (-(τ.s - 1)).toNat, fun j hj => ?_⟩
  obtain ⟨i₀, hr⟩ := hr j (by omega)
  refine ⟨i₀ + τ.i₁, fun i hi => ?_⟩
  obtain ⟨P, T, f, l1⟩ := hr i (by omega)
  obtain ⟨hle, w⟩ := τ.word i j (by omega) (by omega)
  have l2 := τ.len i (by omega)
  have hcross : O.pref ((n.back j)⁻¹ * n.rev.back j) = n.W ++ wpow n.V (j + j) ++ n.Z :=
    n.far_cross (by omega)
  have hval : S.ev (ℓ.far i (n.rev.back j)) = S.ev (ℓ.far i (n.back j)) *
      S.ev (n.far j (n.rev.back j)) := by
    unfold far
    rw [O.ev_pref, O.ev_pref, O.ev_pref]
    group
  rcases Old.Pref.cover (ℓ.far_pref i _) (ℓ.far_pref i _) (n.far_pref j _) hval hV f with
    ⟨x, U', R₀, hx, hR⟩ | ⟨U', y, L, hy, hL⟩
  · have hf : ∃ R₁, ℓ.far i (n.rev.back j) = P ++ x :: R₁ := by
      refine ⟨U' ++ wpow (x :: U') O.e ++ T, ?_⟩
      have e1 : wpow V O.d = V ++ wpow V O.e := rfl
      rw [f, e1, hx]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨R₁, hf⟩ := hf
    have g1 : ∀ R₂, P ++ x :: R₂ = (P ++ [x]) ++ R₂ := by
      intro R₂
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hf, hR, g1 R₁, g1 R₀]
    apply take_same
    rw [List.length_append, List.length_singleton]
    unfold idx
    omega
  · exfalso
    replace f := f.trans (snoc_mark O.e hy)
    obtain ⟨B, hB⟩ : ∃ B, B = P ++ wpow V O.e ++ U' := ⟨_, rfl⟩
    rw [← hB] at f
    have lB : (B.length : Int) + 1 = P.length + (wpow V O.d).length := by
      have e1 := congrArg List.length (snoc_mark (P := P) (T := []) O.e hy)
      have e2 : O.e + 1 = O.d := rfl
      rw [← hB, e2, List.append_nil, List.length_append, List.length_append,
        List.length_singleton] at e1
      omega
    rw [w] at f
    have f1 : (B ++ [y]) ++ T = τ.U i ++ (sg n.lab τ.s (-(n.pos j)) ++ n.Z) := by
      rw [← List.append_assoc, f]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨M, hM, hM2⟩ := prefix_cut f1 (by
      rw [List.length_append, List.length_singleton]
      omega)
    obtain ⟨L', x', hl, hne⟩ := τ.last i (by omega)
    obtain ⟨K, hK⟩ : ∃ K, y :: M = K ++ [x'] := by
      rcases nil_or_snoc (y :: M) with h0 | ⟨K, z, h0⟩
      · exact nomatch h0
      · refine ⟨K, ?_⟩
        have h6 : (B ++ K) ++ [z] = L' ++ [x'] := by
          rw [← hl, hM, List.append_assoc, ← h0]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have h7 := (List.append_inj' h6 rfl).2
        rw [h0, h7]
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

end Line

namespace Scene

variable {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

/-- Every current line whose mark occurs is a line of the scene. -/
def Full (C : Scene R α) : Prop := ∀ U P T, R.Cur U → O.Pref (P ++ wpow U O.d ++ T) → ∀ g : G,
  ∃ (Y : α) (n : Line O) (q : Int), C.line Y ∧ C.Way Y n ∧ n.Phase q ∧ n.V = U ∧ n.vtx q = g

/-- A start in the initial lap is tested against the observer only
when its preceding stretch is inconsistent with that start. -/
def BreakAt (w : Int → A) (v : Nat) (β y : Int) (P : Nat) : Prop :=
  β = v → y < 2 * v → ¬ ∀ i : Int, 0 ≤ i → i < y - v → w i = w (i + P)

/-- A delayed entry is witnessed by the actual branch. -/
def CleanBranch (hX : C.line X) (s : C.Dest X) (v : Nat) (o β : Int) : Prop :=
  β = 0 ∨ ∃ z D K, (C.ln X).IsRay z ((tree hX).D s) (D ++ K) ∧ (O.Free D ∧ (C.ln X).LastRest z D K) ∧
    o + β ≤ (tree hX).D s + D.length ∧ Line.Agree (C.ln X) s.1 (fun _ => z) (o + 5 * v)

/-- Five laps of a later circle on the paths to `s`, visible from `β` on. -/
structure Vis (hX : C.line X) (s : C.Dest X) (w : Int → A) (v : Nat) (o β : Int) : Prop where
  v_pos : 0 < v
  per : Per w v
  lap : O.Lap (seg w 0 v)
  later : ¬ R.Cur (seg w 0 v)
  occurs : ∃ P T, O.Pref (P ++ wpow (seg w 0 v) O.d ++ T)
  β_le : β ≤ 2 * v
  branch : β = 0 ∨ β = v ∨ ∃ z D K, (C.ln X).IsRay z ((tree hX).D s) (D ++ K) ∧
    (O.Free D ∧ (C.ln X).LastRest z D K) ∧
    o + β ≤ (tree hX).D s + D.length ∧ Line.Agree (C.ln X) s.1 (fun _ => z) (o + 5 * v)
  reads : ∃ g : G, ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Q T,
    (C.ln X).far i (s.1 j) = Q ++ sg w β (5 * v) ++ T ∧
      (Q.length : Int) = (C.ln X).W.length + (o + β - (C.ln X).pos i) ∧
      (C.ln X).back i * S.ev Q = g
  /-- the display is visible from the end of any current mark after lap one -/
  seen : ∀ U, R.Cur U → ∀ y, (v : Int) ≤ y → y + ((O.d * U.length : Nat) : Int) ≤ 5 * v →
    seg w y (O.d * U.length) = wpow U O.d → β ≤ y + ((O.d * U.length : Nat) : Int)
  /-- no observer mark at a start whose previous stretch would be inconsistent -/
  off : ∀ q, (C.ln X).Phase q → o + v ≤ q → o + β ≤ q → BreakAt w v β (q - o) (C.ln X).p →
    ¬ q + O.d * (C.ln X).p ≤ (tree hX).D s

namespace Vis

variable {hX : C.line X} {s : C.Dest X} {w : Int → A} {v : Nat} {o β : Int}

/-- A lap of the display is not on a current line. -/
theorem not_on (Q : Vis hX s w v o β) {n : Line O} (hn : R.Cur n.V) (k c : Int) :
    seg n.lab c v ≠ seg w (k * v) v := by
  obtain ⟨P, T, hp⟩ := Q.occurs
  have h1 := R.later_not_on hn Q.lap Q.later hp rfl c
  rw [length_seg] at h1
  have e : (k * (v : Int)) = 0 + k * v := by omega
  rw [e, seg_per Q.per]
  exact h1

/-- A run and the display have the same letters where both are read. -/
theorem letters (Q : Vis hX s w v o β) (n : C.Dir X) {c u : Int} {k : Nat}
    (h : Line.Agree (C.ln X) s.1 n.e.1 c) (h1 : (n.run hX).s ≤ u)
    (h2 : (n.run hX).at (u + k) ≤ c) (h3 : o + β ≤ (n.run hX).at u)
    (h4 : (n.run hX).at (u + k) ≤ o + 5 * v) :
    seg n.1.lab u k = seg w ((n.run hX).at u - o) k := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = n.run hX := ⟨_, rfl⟩
  rw [← hρ] at h1 h2 h3 h4 ⊢
  obtain ⟨j₀, hr⟩ := ρ.read (by omega : ρ.s ≤ u + k) h h2
  obtain ⟨g, j₁, hq⟩ := Q.reads
  obtain ⟨i₀, hr⟩ := hr (j₀ + j₁) (by omega)
  obtain ⟨i₁, hq⟩ := hq (j₀ + j₁) (by omega)
  obtain ⟨T, f⟩ := hr (i₀ + i₁ + ρ.i₁) (by omega)
  obtain ⟨Q', T', f', l', _⟩ := hq (i₀ + i₁ + ρ.i₁) (by omega)
  have l := ρ.len (i₀ + i₁ + ρ.i₁) (by omega)
  unfold Line.Run.at at *
  exact mid (f.symm.trans f') h1 (Int.le_refl _) (by omega) (by omega) (by omega)

theorem noLap (Q : Vis hX s w v o β) (n : C.Dir X) (k : Int) (h2 : 2 ≤ k) (h5 : k ≤ 4)
    (hag : Line.Agree (C.ln X) s.1 n.e.1 (o + (k + 1) * v)) (hσ : (n.run hX).σ ≤ o + k * v) : False := by
    have hσ' : (n.run hX).σ ≤ o + k * v := hσ
    have hβ := Q.β_le
    have hv := Q.v_pos
    have m1 := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ v)
    have m2 := Int.mul_le_mul_of_nonneg_right h5 (by omega : (0 : Int) ≤ v)
    have hag' : Line.Agree (C.ln X) s.1 n.e.1 (o + (k + 1) * v) := hag
    have e1 : (k + 1) * (v : Int) = k * v + v := by rw [Int.add_mul, Int.one_mul]
    rw [e1] at hag'
    have h1 := Q.letters n (u := (n.run hX).s + (o + k * v - (n.run hX).σ)) (k := v) hag'
      (by omega) (by unfold Line.Run.at; omega) (by unfold Line.Run.at; omega)
      (by unfold Line.Run.at; omega)
    have e2 : (n.run hX).at ((n.run hX).s + (o + k * v - (n.run hX).σ)) - o = k * v := by
      unfold Line.Run.at
      omega
    rw [e2] at h1
    exact Q.not_on n.cur k _ h1

end Vis
end Scene
end Paths
