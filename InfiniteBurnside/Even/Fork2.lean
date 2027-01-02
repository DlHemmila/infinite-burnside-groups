import InfiniteBurnside.Even.Fork1

/-! Keeping the part before a piece: reduction to a tight pair, and comparison of the chains. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem pt_ne {a : G} {X : OO S} (hX : (rot R hn).L X) : (.inl a : OO S) ≠ X := by
  rintro rfl; exact point_L R hn a hX

theorem tie_right {u v X Z : OO S} (hX : (rot R hn).Tie u v X) (hZ : (rot R hn).Tie X v Z) :
    (rot R hn).Tie u v Z ∧ (rot R hn).p Z u = (rot R hn).p Z X ∧ (rot R hn).p X Z = (rot R hn).p X v := by
  have big := tie_big R hn hX
  obtain ⟨a1, a2⟩ := (rot R hn).tie_left hX.1 hX.2.2.1.symm hX.2.1.symm (by rwa [Rot.d_comm]) (hZ.symm)
  have a3 := (rot R hn).ps Z X v hZ.1 hX.1 hZ.2.1 hZ.2.2.1.symm hX.2.2.1.symm (by have := tie_big R hn hZ; unfold Rot.d at this; exact this)
  exact ⟨a1.symm, a2, a3.symm⟩

/-- The first piece of a chain. -/
theorem first_seg {u v : OO S} (ht : (rot R hn).Tight u v) (huv : u ≠ v) : ∃ X, u ≠ X ∧ (X = v ∨ (rot R hn).Tie u v X) ∧
    (∀ Z, ¬ (rot R hn).Tie u X Z) ∧ (∃ C, RR R hn u v = jt (rot R hn) u X ++ C) ∧ (rot R hn).cp u X = (rot R hn).cp u v := by
  have hN := (rot R hn).hN
  induction hm : (rot R hn).tc u v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
  by_cases h : ∃ X, (rot R hn).Tie u v X
  · obtain ⟨X, hX⟩ := h
    have t1 := tie_halves R hn ht hX
    have tl := (rot R hn).tc_lt hX
    obtain ⟨X', h1, h2, h3, ⟨C, h4⟩, h5⟩ := ih _ (by omega) t1.1 hX.2.1.symm rfl
    have e : (rot R hn).cp u X = (rot R hn).cp u v := by
      by_cases hu : (rot R hn).L u
      · rw [(rot R hn).cp_congr (X := u) (v := X) (v' := v) (by
          rw [(rot R hn).glue_end hX.1 hu hX.2.1.symm hX.2.2.1.symm (Ne.symm huv) (tie_big R hn hX), sub_self]; exact dvd_zero _)]
      · unfold Rot.cp; ext z; simp [hu]
    refine ⟨X', h1, Or.inr ?_, h3, ⟨C ++ crO X ((rot R hn).cp X u) ((rot R hn).cp X v) :: RR R hn X v, ?_⟩, h5.trans e⟩
    · rcases h2 with rfl | h2
      · exact hX
      · exact ((rot R hn).tie_left hX.1 hX.2.1.symm hX.2.2.1.symm (tie_big R hn hX) h2).1
    · rw [RR_split R hn ht hX, h4]; simp
  · push_neg at h
    exact ⟨v, huv, Or.inl rfl, h, ⟨[], by rw [RR_none R hn h, List.append_nil]⟩, rfl⟩

/-- An old piece of a joint path, inside the maximal common part. -/
theorem jt_decomp (R : Rules S n) (hn : 239 < n) {u v : OO S} (huv : u ≠ v) {A B : List (NE S)} {W : List S.E} (wne : W ≠ [])
    (h : jt (rot R hn) u v = A ++ W.map NE.old ++ B) :
    ∃ C D, Mx u v (C ++ W ++ D) ∧ A = lft u ((rot R hn).cp u v) (C ++ W ++ D) ++ C.map NE.old := by
  by_cases h2 : ∃ l, Mx u v l
  · obtain ⟨l, h2⟩ := h2
    rw [jt_mx _ R huv h2] at h
    unfold mid at h
    have a1 := (lft_kd u ((rot R hn).cp u v) l).2
    have a3 := (rgt_kd v ((rot R hn).cp v u) l).2
    set L₁ := lft u ((rot R hn).cp u v) l
    set L₃ := rgt v ((rot R hn).cp v u) l
    have hA : ∃ C : List (NE S), A = L₁ ++ C := by
      rw [List.append_assoc, List.append_assoc] at h
      rcases List.append_eq_append_iff.mp h with ⟨k, b1, _⟩ | ⟨k, b1, b2⟩
      · exact ⟨k, b1⟩
      · cases k with
        | nil => exact ⟨[], by rw [List.append_nil] at b1 ⊢; exact b1.symm⟩
        | cons y k =>
          exfalso
          cases hs : W with
          | nil => exact wne hs
          | cons e s =>
            rw [hs] at b2
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at b2
            have := a1 y (by rw [b1]; simp)
            rw [← b2.1] at this; simp [kd] at this
    obtain ⟨C, rfl⟩ := hA
    have h3 : l.map NE.old ++ L₃ = (C ++ W.map NE.old) ++ B := by
      have := h; simp only [List.append_assoc] at this ⊢; exact List.append_cancel_left this
    have hB2 : ∃ D : List (NE S), l.map NE.old = C ++ W.map NE.old ++ D := by
      rcases List.append_eq_append_iff.mp h3 with ⟨k, b1, b2⟩ | ⟨k, b1, b2⟩
      · rcases List.eq_nil_or_concat k with rfl | ⟨k', y, rfl⟩
        · exact ⟨[], by simpa using b1.symm⟩
        · exfalso
          rcases List.eq_nil_or_concat W with h4 | ⟨s, e, h4⟩
          · exact wne h4
          · rw [h4, List.concat_eq_append, List.concat_eq_append, List.map_append, ← List.append_assoc, ← List.append_assoc] at b1
            have := (List.append_inj' b1 rfl).2
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
            have h5 := a3 y (by rw [b2]; simp)
            rw [← this] at h5; simp [kd] at h5
      · exact ⟨k, b1⟩
    obtain ⟨D, h4⟩ := hB2
    obtain ⟨x, D', rfl, h5, _⟩ := List.map_eq_append_iff.mp h4
    obtain ⟨C', s, rfl, rfl, h6⟩ := List.map_eq_append_iff.mp h5
    have inj : Function.Injective (NE.old (S := S)) := fun a b h => NE.old.inj h
    have h7 : s = W := List.map_injective_iff.mpr inj h6
    subst h7
    exact ⟨C', D', h2, rfl⟩
  · exfalso
    rw [jt_cor _ huv h2] at h
    have : NE.old (W.head wne) ∈ ([.cor u v ((rot R hn).cp u v) ((rot R hn).cp v u)] : List (NE S)) := by
      rw [h]; simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨_, List.head_mem wne, rfl⟩)
    simp at this

/-- What follows a block on both paths lies on the maximal common part. -/
theorem Mx.pre (R : Rules S n) {u v : OO S} (huv : u ≠ v) {C₁ B D N : List S.E} (hB : Blk S B)
    (h : Mx u v (C₁ ++ B ++ D)) (h' : Gd u v (B ++ N)) : N <+: D := by
  have h1 := h.rl R huv
  have h2 := h'.rl R huv
  rw [rl_app, rl_app, ← List.append_assoc] at h1
  rw [rl_app] at h2
  obtain ⟨Q, hQ⟩ := h1.suffix R (Ne.symm huv) hB.rl h2
  refine ⟨EB.rl Q, ?_⟩
  have := congrArg EB.rl hQ
  rwa [rl_app, rl_rl, rl_rl] at this

theorem Gd.splice' (R : Rules S n) {u u' v v' : OO S} (huv : u ≠ v) (huv' : u' ≠ v') (h3 : u ≠ v') {B N : List S.E} (hB : Blk S B)
    (h : Gd u v (B ++ N)) (h' : Gd u' v' (B ++ N)) : Gd u v' (B ++ N) := by
  refine ⟨fun ε η => ?_, h.2⟩
  obtain ⟨c, hc⟩ := h.1 ε true
  obtain ⟨c', hc'⟩ := h'.1 true η
  have := (blk_ex R (en_ok u ε) (en_ok v true) (en_ok u' true) (en_ok v' η) (adm_en huv _ _) (adm_en huv' _ _) (adm_en h3 _ _) hB
    (Pl.app.mp hc).1 (Pl.app.mp hc').1).2
  refine ⟨c, ?_⟩
  have h4 := hc'.congr (k := c - c') (t' := TT u v' ε η) (fun q h1 _ => by
    show T (en u ε) (en v' η) _ = _
    rw [this _ (by omega)]; congr 1; ring)
  rwa [show c' + (c - c') = c by ring] at h4

/-- The chain to `y` starts with everything that comes before `W`, and with the part of `W` that is reached. -/
theorem prefixA {b y : G} {W₁ M₀ N M W₂ : List S.E} (hM₀ : Blk S M₀) (eM : M = M₀ ++ N) (hW : Blk S (W₁ ++ M ++ W₂)) : ∀ (k : ℕ) (u : OO S) (A B : List (NE S)),
    (rot R hn).tc u (.inl b) = k → (rot R hn).Tight u (.inl b) → RR R hn u (.inl b) = A ++ (W₁ ++ M ++ W₂).map NE.old ++ B →
    u ≠ .inl y → (rot R hn).Tight u (.inl y) →
    (∀ X, InA R hn u (.inl b) (W₁ ++ M ++ W₂) X → (rot R hn).p X (.inl y) = (rot R hn).p X (.inl b)) →
    (∀ X, (rot R hn).Tie u (.inl y) X → InA R hn u (.inl b) (W₁ ++ M ++ W₂) X ∨ Gd u X M) → Gd u (.inl y) M →
    (rot R hn).cp u (.inl y) = (rot R hn).cp u (.inl b) → A ++ (W₁ ++ M).map NE.old <+: RR R hn u (.inl y) := by
  have hN := (rot R hn).hN
  have wne : W₁ ++ M ++ W₂ ≠ [] := List.length_pos_iff.mp hW.len
  have subM : M <:+: W₁ ++ M ++ W₂ := ⟨W₁, W₂, rfl⟩
  have hbM : HB S M := ⟨M₀, hM₀, ⟨[], N, by rw [eM]; simp⟩⟩
  have spl : ∀ {u u' v v' : OO S}, u ≠ v → u' ≠ v' → u ≠ v' → Gd u v M → Gd u' v' M → Gd u v' M := fun h1 h2 h3 h4 h5 => by
    rw [eM] at h4 h5 ⊢; exact Gd.splice' R h1 h2 h3 hM₀ h4 h5
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u A B hk ht h uy ht' α β γ δ
  have ub := ne_of_RR R hn hW h
  by_cases hI : ∃ X, InA R hn u (.inl b) (W₁ ++ M ++ W₂) X
  · obtain ⟨X, hXI⟩ := hI
    have hT := hXI.1
    obtain ⟨A₁, B₁, hA⟩ := hXI.2
    have t1 := tie_halves R hn ht hT
    have tl := (rot R hn).tc_lt hT
    have ep := α X hXI
    have hXy : X ≠ .inl y := (pt_ne R hn hT.1).symm
    have hT' : (rot R hn).Tie u (.inl y) X := ⟨hT.1, hT.2.1, hXy, by have := hT.2.2.2; unfold Rot.d at *; rw [ep]; exact this⟩
    have t2 := tie_halves R hn ht' hT'
    have gX := gd_of R hn t1.2 hT.2.2.1 hW hA
    have gXM := gX.sub subM hbM
    have h1 := h
    rw [RR_split R hn ht hT] at h1
    rcases split_mid (P := fun y => kd y = 0) h1.symm old_kd (by show kd (crO _ _ _) ≠ 0; rw [crO_kd R hn hT.1]; omega) with ⟨B₂, h2, _⟩ | ⟨A₂, h2, h3⟩
    · exact (gd_noret R hT.2.1.symm hT.2.2.1 hW (gd_of R hn t1.1 hT.2.1.symm hW h2) gX).elim
    have ecp : (rot R hn).cp X (.inl y) = (rot R hn).cp X (.inl b) := (rot R hn).cp_congr (by rw [ep, sub_self]; exact dvd_zero _)
    have := ih _ (by omega) X A₂ B rfl t1.2 h2 hXy t2.2
      (fun Z hZ => α Z ⟨(tie_right R hn hT hZ.1).1, hZ.2⟩)
      (fun Z hZ => by
        obtain ⟨z1, z2, z3⟩ := tie_right R hn hT' hZ
        rcases β Z z1 with h4 | h4
        · left
          have e1 := α Z h4
          refine ⟨⟨hZ.1, hZ.2.1, h4.1.2.2.1, ?_⟩, h4.2⟩
          have := h4.1.2.2.2
          unfold Rot.d at *; rw [← z2]; exact this
        · right
          exact spl hT.2.2.1 z1.2.1.symm hZ.2.1.symm gXM h4)
      (spl hT.2.2.1 uy hXy gXM γ) ecp
    rw [h3, RR_split R hn ht' hT', ecp]
    obtain ⟨C, hC⟩ := this
    exact ⟨C, by rw [← hC]; simp⟩
  · push_neg at hI
    -- the first pieces of both chains
    obtain ⟨X, x1, x2, x3, _, x5⟩ := first_seg R hn ht ub
    obtain ⟨X', y1, y2, _, ⟨C', y4⟩, y5⟩ := first_seg R hn ht' uy
    have hj : ∃ B', jt (rot R hn) u X = A ++ (W₁ ++ M ++ W₂).map NE.old ++ B' := by
      rcases x2 with rfl | x2
      · exact ⟨B, by rw [← RR_none R hn x3]; exact h⟩
      · have h1 := h
        rw [RR_split R hn ht x2] at h1
        rcases split_mid (P := fun y => kd y = 0) h1.symm old_kd (by show kd (crO _ _ _) ≠ 0; rw [crO_kd R hn x2.1]; omega) with ⟨B₂, h2, _⟩ | ⟨A₂, h2, _⟩
        · exact ⟨B₂, by rw [← RR_none R hn x3]; exact h2⟩
        · exact (hI X ⟨x2, _, _, h2⟩).elim
    obtain ⟨B', hj⟩ := hj
    obtain ⟨C, D, m1, m2⟩ := jt_decomp R hn x1 wne hj
    have gM : Gd u X' M := by
      rcases y2 with rfl | y2
      · exact γ
      · rcases β X' y2 with h4 | h4
        · exact (hI _ h4).elim
        · exact h4
    have e0 : C ++ (W₁ ++ M ++ W₂) ++ D = (C ++ W₁) ++ M₀ ++ (N ++ W₂ ++ D) := by rw [eM]; simp
    rw [e0] at m1 m2
    rw [eM] at gM
    obtain ⟨D', m3⟩ := m1.left R x1 y1 hM₀ (gM.sub ⟨[], N, by simp⟩ ⟨M₀, hM₀, List.infix_rfl⟩)
    obtain ⟨D'', rfl⟩ := m3.pre R y1 hM₀ gM
    rw [y4, jt_mx _ R y1 m3]
    have el : lft u ((rot R hn).cp u X') (C ++ W₁ ++ M₀ ++ (N ++ D'')) = lft u ((rot R hn).cp u X) (C ++ W₁ ++ M₀ ++ (N ++ W₂ ++ D)) := by
      cases u with
      | inl a => rfl
      | inr U =>
        rw [y5, x5, δ]
        unfold lft
        have hne : C ++ W₁ ++ M₀ ≠ [] := by
          intro hc; have := congrArg List.length hc; have := hM₀.len; simp only [List.length_append, List.length_nil] at *; omega
        have : ∀ D : List S.E, (C ++ W₁ ++ M₀ ++ D).head? = (C ++ W₁ ++ M₀).head? := fun D => by
          rw [List.head?_append_of_ne_nil _ hne]
        rw [this, this]
    unfold mid
    rw [el, m2, eM]
    refine ⟨D''.map NE.old ++ rgt X' ((rot R hn).cp X' u) (C ++ W₁ ++ M₀ ++ (N ++ D'')) ++ C', ?_⟩
    simp

end EB
