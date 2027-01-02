import InfiniteBurnside.Odd.Frame.Burnside.Reading.Display

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paths.Scene.Vis
open Words (Per)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
  {α : Type} {C : Scene R α} {X : α}
  {hX : C.line X} {s : C.Dest X} {w : Int → A} {v : Nat} {o β : Int}

/-- The path leaves `X` before the end of the third lap. -/
theorem leaves (Q : Vis hX s w v o β) : (tree hX).D s < o + 3 * v := by
  apply Int.not_le.mp
  intro hle
  have he := (s.dep hX).choose_spec
  obtain ⟨e, he'⟩ : ∃ e, e = (tree hX).D s := ⟨_, rfl⟩
  rw [← he'] at hle
  have he : Dep (C.ln X) s.1 e := by
    rw [he']
    exact he
  obtain ⟨j₀, hd⟩ := he
  obtain ⟨g, j₁, hr⟩ := Q.reads
  obtain ⟨Re, hRe⟩ := hd (j₀ + j₁) (by omega)
  obtain ⟨i₁, hr⟩ := hr (j₀ + j₁) (by omega)
  obtain ⟨i, hi, li, fi⟩ := hRe.at (i₁ + (-(o + 2 * v)).toNat)
  obtain ⟨Q', T', f', l', _⟩ := hr i (by omega)
  have hβ := Q.β_le
  have hpi := (C.ln X).pos_le i
  have h1 := mid (u₁ := o + 2 * v) (u₂ := 2 * v) (k := v) (fi.symm.trans f')
    (by omega) (by omega) hβ (by omega) (by omega)
  exact Q.not_on (C.cur X hX) 2 _ h1

/-- The fourth lap does not lie between the birth and the start of a run. -/
theorem has_mark (Q : Vis hX s w v o β) : ∀ n, (tree hX).agree s ((tree hX).e n) (o + 5 * v) → (tree hX).b n ≤ o + 3 * v →
    ¬ o + 4 * v ≤ (tree hX).σ n := by
  intro n hag hb hσ
  have hag' : Line.Agree (C.ln X) s.1 n.e.1 (o + 5 * v) := hag
  have hσ' : o + 4 * v ≤ (n.run hX).σ := hσ
  have hb' : n.b hX ≤ o + 3 * v := hb
  have hβ := Q.β_le
  obtain ⟨P, T, hocc⟩ := Q.occurs
  obtain ⟨U, P₀, Q₀, hU, hUV⟩ := R.descend _ Q.lap Q.later _ P T hocc rfl
  have hlen := congrArg List.length hUV
  rw [length_seg, List.length_append, List.length_append] at hlen
  have h1 := (n.run hX).gap_word (R.cur_lap U hU) (c₀ := o + 3 * v + P₀.length) ?_ (by omega)
  · rw [← n.e_rev] at h1
    have := (n.b_spec hX _).mp h1
    omega
  · obtain ⟨g, j₀, hr⟩ := Q.reads
    obtain ⟨j₁, ha⟩ := hag'
    refine ⟨j₀ + j₁, fun j hj => ?_⟩
    obtain ⟨i₀, hr⟩ := hr j (by omega)
    obtain ⟨i₁, ha⟩ := ha j (by omega)
    refine ⟨i₀ + i₁, fun i hi => ?_⟩
    obtain ⟨Q', T', f', l', _⟩ := hr i (by omega)
    have l1 := length_sg w (by omega : β ≤ 5 * (v : Int))
    obtain ⟨T'', f''⟩ := take_prefix (ha i (by omega)).symm f' (by
      rw [List.length_append]
      unfold Line.idx
      omega)
    refine ⟨Q' ++ sg w β (3 * v) ++ P₀, Q₀ ++ sg w (3 * v + v) (5 * v) ++ T'', ?_, ?_⟩
    · have e5 : seg w (3 * (v : Int)) v = seg w 0 v := by
        have e : (3 * (v : Int)) = 0 + 3 * v := by omega
        rw [e, seg_per Q.per]
      have f3 : (C.ln X).far i (n.1.rev.back j) = Q' ++ sg w β (5 * v) ++ T'' := f''
      rw [f3, sg_split w (by omega : β ≤ 3 * (v : Int)) (by omega : 3 * (v : Int) ≤ 5 * v),
        sg_split w (by omega : 3 * (v : Int) ≤ 3 * v + v) (by omega : 3 * (v : Int) + v ≤ 5 * v),
        sg_eq_seg, e5, hUV]
      simp only [List.append_assoc]
    · have l2 := length_sg w (by omega : β ≤ 3 * (v : Int))
      rw [List.length_append, List.length_append]
      omega

end Paths.Scene.Vis
