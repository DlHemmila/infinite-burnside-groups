import InfiniteBurnside.Odd.Frame.RayStrip

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
namespace Paths.Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {ℓ n : Line O}

/-- Forward-direction strengthening of Run.gap_word from Reading/Display.
The run cannot begin after the mark if the two ends had separated
by the first lap. The last-letter comparison follows that lemma. -/
theorem Run.deep_gap (τ : Run ℓ n) {V : List A} (hV : Deep O.pref O.d V) {c₀ : Int}
    (hr : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P T,
      ℓ.far i (n.rev.back j) = P ++ wpow V O.d ++ T ∧
        (P.length : Int) = ℓ.W.length + (c₀ - ℓ.pos i))
    (h3 : c₀ + ((wpow V O.d).length : Int) ≤ τ.σ) :
    Agree ℓ n.rev.back n.back (c₀ + V.length + 1) := by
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
  rcases Old.Pref.deep (ℓ.far_pref i _) (ℓ.far_pref i _) (n.far_pref j _) hval hV f with
    ⟨x, U', R₀, hx, hR⟩ | ⟨U', y, L, hy, hL⟩
  · have hf : ℓ.far i (n.rev.back j) = (P ++ V ++ [x]) ++ (U' ++ wpow V (O.e-1) ++ T) := by
      rw [f]
      have he := O.e_pos
      let k := O.e-1
      have h : O.d = (k+1)+1 := by unfold Old.d k;omega
      rw [h,wpow_succ,wpow_succ,hx]
      simp only [k,List.append_assoc,List.cons_append,List.nil_append]
    rw [hf,hR,show P ++ V ++ x :: R₀ = (P ++ V ++ [x]) ++ R₀ by simp]
    apply take_same
    rw [List.length_append,List.length_append,List.length_singleton]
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

end Paths.Line
