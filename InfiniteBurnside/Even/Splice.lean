import InfiniteBurnside.Even.Reads

/-! Exchange at a piece without ties. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem gd_noret (R : Rules S n) {u X v : OO S} (hu : u ≠ X) (hv : X ≠ v) {B : List S.E} (hB : Blk S B) (h1 : Gd u X B) (h2 : Gd X v B) : False := by
  obtain ⟨c, hc⟩ := h1.1 true true
  obtain ⟨d, hd⟩ := h2.1 true true
  have hl := hB.len
  cases X with
  | inl a =>
    have := (blk_ex R (u := .pt a) (v := en v true) (u' := en u true) (v' := .pt a) trivial (en_ok _ _) (en_ok _ _) trivial (adm_en hv true true)
      (adm_en hu true true) trivial hB hd hc).1 d (by omega)
    rw [T_pt, S.path_self] at this
    obtain ⟨e, he⟩ := hd.val (q := d) le_rfl (by omega)
    have h3 : gz ([] : List S.E) d = some e := this.trans he
    unfold gz at h3; split at h3 <;> simp at h3
  | inr X =>
    have hX := rp_cur X
    obtain ⟨g, c₀, m, hg, rfl, hm⟩ := hB
    have o1 := blk_on hd
    have o2 := blk_on hc
    exact T_noret R (f := rp X) (f' := rp X) (v := en v true) (u' := en u true) hX.1 (en_ok _ _) (en_ok _ _) hX.1 (adm_en hv true true) (adm_en hu true true)
      (fun h => h ⟨0, fun q => by rw [add_zero]⟩) (hg.shf (c₀ - d)) (x := d) (c := c - d) (m := m) (by rw [per_shf]; exact hm) o1 (fun q h3 h4 => by
        have := o2 (q + (c - d)) (by omega) (by omega)
        refine Eq.trans this ?_
        simp only [shf_apply]; congr 2; ring)

theorem Gd.splice (R : Rules S n) {u u' v v' : OO S} (huv : u ≠ v) (huv' : u' ≠ v') (h3 : u ≠ v') {B : List S.E} (hB : Blk S B)
    (h : Gd u v B) (h' : Gd u' v' B) : Gd u v' B := by
  refine ⟨fun ε η => ?_, h.2⟩
  obtain ⟨c, hc⟩ := h.1 ε true
  obtain ⟨c', hc'⟩ := h'.1 true η
  have := (blk_ex R (en_ok u ε) (en_ok v true) (en_ok u' true) (en_ok v' η) (adm_en huv _ _) (adm_en huv' _ _) (adm_en h3 _ _) hB hc hc').1
  refine ⟨c, ?_⟩
  have := hc.congr (k := 0) (t' := TT u v' ε η) (fun q _ h2 => by rw [add_zero]; exact this q h2)
  rwa [add_zero] at this

theorem gd_of {u v : OO S} (ht : (rot R hn).Tight u v) (huv : u ≠ v) {A B : List (NE S)} {W : List S.E} (hW : Blk S W)
    (h : RR R hn u v = A ++ W.map NE.old ++ B) : Gd u v W := by
  obtain ⟨M, m1, m2⟩ := old_part R hn ht huv (by rintro rfl; have := hW.len; simp at this) h
  exact m1.sub m2 ⟨W, hW, List.infix_rfl⟩

theorem ne_of_RR {u v : OO S} {A B : List (NE S)} {W : List S.E} (hW : Blk S W) (h : RR R hn u v = A ++ W.map NE.old ++ B) : u ≠ v := by
  rintro rfl
  rw [RR_self] at h
  have := congrArg List.length h
  have := hW.len
  simp only [List.length_append, List.length_map, List.length_nil] at *; omega

theorem rl_seg (Y : ℤ → S.E) (c : ℤ) (m : ℕ) : rl (seg Y c m) = seg (rvl Y) (-c - m) m := by
  rw [seg_rvl]; unfold rl; congr 3; ring

theorem rev_decomp {A B : List (NE S)} (W : List S.E) : ((A ++ W.map NE.old ++ B).map NE.inv).reverse =
    (B.map NE.inv).reverse ++ (rl W).map NE.old ++ (A.map NE.inv).reverse := by
  simp only [List.map_append, List.reverse_append, List.append_assoc]
  congr 2
  unfold rl; rw [List.map_reverse, List.map_map, List.map_map]; rfl

theorem rev_rev (A : List (NE S)) : (((A.map NE.inv).reverse).map NE.inv).reverse = A := by
  rw [List.map_reverse, List.reverse_reverse, List.map_map, show NE.inv ∘ NE.inv = (id : NE S → NE S) from funext NE.inv_inv, List.map_id]

theorem old_kd {W : List S.E} : ∀ y ∈ W.map NE.old, kd (S := S) y = 0 := by
  intro y hy; simp only [List.mem_map] at hy; obtain ⟨e, _, rfl⟩ := hy; rfl

theorem tie_big {u v X : OO S} (h : (rot R hn).Tie u v X) : 239 < (rot R hn).d X u v := by
  have := (rot R hn).hN; rw [h.2.2.2]; omega

/-- Splicing of two chains at a piece of a later line. -/
theorem splice : ∀ (k : ℕ) (u v u' v' : OO S) (A B A' B' : List (NE S)) (Y : ℤ → S.E) (c : ℤ) (m : ℕ),
    (rot R hn).tc u v + (rot R hn).tc u' v' = k → Ltr Y → 7 * per Y ≤ m → u ≠ v' → (rot R hn).Tight u v → (rot R hn).Tight u' v' →
    RR R hn u v = A ++ (seg Y c m).map NE.old ++ B → RR R hn u' v' = A' ++ (seg Y c m).map NE.old ++ B' →
    (rot R hn).Tight u v' ∧ RR R hn u v' = A ++ (seg Y c m).map NE.old ++ B' := by
  have hN := (rot R hn).hN
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  -- the case of a tie in the first pair
  have core : ∀ (u v u' v' : OO S) (A B A' B' : List (NE S)) (Y : ℤ → S.E) (c : ℤ) (m : ℕ),
      (rot R hn).tc u v + (rot R hn).tc u' v' = k → Ltr Y → 7 * per Y ≤ m → u ≠ v' → (rot R hn).Tight u v → (rot R hn).Tight u' v' →
      RR R hn u v = A ++ (seg Y c m).map NE.old ++ B → RR R hn u' v' = A' ++ (seg Y c m).map NE.old ++ B' →
      (∃ X, (rot R hn).Tie u v X) → (rot R hn).Tight u v' ∧ RR R hn u v' = A ++ (seg Y c m).map NE.old ++ B' := by
    intro u v u' v' A B A' B' Y c m hk hY hm huv' ht ht' h h' ⟨X, hX⟩
    have hB := seg_blk hY.1 c hm
    have t1 := tie_halves R hn ht hX
    have tl := (rot R hn).tc_lt hX
    have h1 := h
    rw [RR_split R hn ht hX] at h1
    rcases split_mid (P := fun y => kd y = 0) h1.symm old_kd (by show kd (crO _ _ _) ≠ 0; rw [crO_kd R hn hX.1]; omega) with ⟨B₁, h2, _⟩ | ⟨A₁, h2, h3⟩
    · exact ih _ (by omega) u X u' v' A B₁ A' B' Y c m rfl hY hm huv' t1.1 ht' h2 h'
    · obtain ⟨X, rfl⟩ := hX.1
      have hne := ne_of_RR R hn hB h
      have hne' := ne_of_RR R hn hB h'
      have g1 := gd_of R hn t1.2 hX.2.2.1 hB h2
      have g2 := gd_of R hn ht' hne' hB h'
      have hXv' : (.inr X : OO S) ≠ v' := by
        rintro rfl; exact gd_noret R hne' hX.2.2.1 hB g2 g1
      obtain ⟨i1, i2⟩ := ih _ (by omega) (.inr X) v u' v' A₁ B A' B' Y c m rfl hY hm hXv' t1.2 ht' h2 h'
      have g3 := g1.splice R hX.2.2.1 hne' hXv' hB g2
      have ep := rs1 R hn hX.2.2.1 hXv' hY hm g1 g3
      have hd : (rot R hn).d (.inr X) u v' = 2 * n := by have := hX.2.2.2; unfold Rot.d at *; rw [ep]; exact this
      have t2 := ((rot R hn).glue_tight hX.1 hX.2.1.symm (Ne.symm hXv') (by rw [hd]; omega) (le_of_eq hd)).mpr ⟨t1.1, i1⟩
      have tX : (rot R hn).Tie u v' (.inr X) := ⟨hX.1, hX.2.1, hXv', hd⟩
      refine ⟨t2, ?_⟩
      rw [RR_split R hn t2 tX, i2, h3, (rot R hn).cp_congr (X := .inr X) (v := v') (v' := v) (by rw [ep, sub_self]; exact dvd_zero _)]
      simp
  intro u v u' v' A B A' B' Y c m hk hY hm huv' ht ht' h h'
  have hB := seg_blk hY.1 c hm
  have hne := ne_of_RR R hn hB h
  have hne' := ne_of_RR R hn hB h'
  by_cases c1 : ∃ X, (rot R hn).Tie u v X
  · exact core u v u' v' A B A' B' Y c m hk hY hm huv' ht ht' h h' c1
  by_cases c2 : ∃ X, (rot R hn).Tie u' v' X
  · -- the mirror image
    have r1 := RR_rev R hn ht
    have r2 := RR_rev R hn ht'
    rw [h, rev_decomp, rl_seg] at r1
    rw [h', rev_decomp, rl_seg] at r2
    obtain ⟨j1, j2⟩ := core v' u' v u _ _ _ _ (rvl Y) (-c - m) m (by rw [(rot R hn).tc_comm v' u', (rot R hn).tc_comm v u]; omega) hY.rvl
      (by rw [per_rvl]; exact hm) (Ne.symm huv') ht'.symm ht.symm r2 r1 (by obtain ⟨X, hX⟩ := c2; exact ⟨X, hX.symm⟩)
    refine ⟨j1.symm, ?_⟩
    rw [RR_rev R hn j1, j2, ← rl_seg, rev_decomp, rl_rl, rev_rev, rev_rev]
  push_neg at c1 c2
  have g1 := gd_of R hn ht hne hB h
  have g2 := gd_of R hn ht' hne' hB h'
  have g3 := g1.splice R hne hne' huv' hB g2
  -- no line has half a turn between u and v'
  have small : ∀ X, (rot R hn).L X → X ≠ u → X ≠ v' → (rot R hn).d X u v' < 2 * n := by
    rintro _ ⟨X, rfl⟩ hu hv'
    by_contra hc
    rcases early_or R hn huv' (Ne.symm hu) (Ne.symm hv') (by omega) hY hm g3 with he | he
    · obtain ⟨e1, e2⟩ := early_same R hn hne huv' (Ne.symm hu) (Ne.symm hv') hY hm g1 he
      have h1 : (rot R hn).d (.inr X) u v = (rot R hn).d (.inr X) u v' := by unfold Rot.d; rw [e2]
      have h2 := ht (.inr X) ⟨X, rfl⟩ hu (Ne.symm e1)
      exact c1 (.inr X) ⟨⟨X, rfl⟩, hu, Ne.symm e1, by omega⟩
    · have g2' := g2.rl R hne'
      rw [rl_seg] at he g2'
      obtain ⟨e1, e2⟩ := early_same R hn (Ne.symm hne') (Ne.symm huv') (Ne.symm hv') (Ne.symm hu) hY.rvl (by rw [per_rvl]; exact hm) g2' (by rw [per_rvl]; exact he)
      have h1 : (rot R hn).d (.inr X) u' v' = (rot R hn).d (.inr X) u v' := by unfold Rot.d; rw [e2]
      have h2 := ht' (.inr X) ⟨X, rfl⟩ (Ne.symm e1) hv'
      exact c2 (.inr X) ⟨⟨X, rfl⟩, Ne.symm e1, hv', by omega⟩
  have t2 : (rot R hn).Tight u v' := fun X a b c => (small X a b c).le
  refine ⟨t2, ?_⟩
  have nt : ∀ X, ¬ (rot R hn).Tie u v' X := fun X hX => by have := small X hX.1 hX.2.1 hX.2.2.1; have := hX.2.2.2; omega
  rw [RR_none R hn c1] at h
  rw [RR_none R hn c2] at h'
  rw [RR_none R hn nt]
  -- both joint paths come from common parts
  have mx : ∀ (u v : OO S) (A B : List (NE S)), u ≠ v → jt (rot R hn) u v = A ++ (seg Y c m).map NE.old ++ B →
      ∃ C D, Mx u v (C ++ seg Y c m ++ D) ∧ A = lft u ((rot R hn).cp u v) (C ++ seg Y c m ++ D) ++ C.map NE.old ∧
        B = D.map NE.old ++ rgt v ((rot R hn).cp v u) (C ++ seg Y c m ++ D) := by
    intro u v A B huv h
    have hl := hB.len
    have wne : seg Y c m ≠ [] := List.length_pos_iff.mp hl
    by_cases h2 : ∃ l, Mx u v l
    · obtain ⟨l, h2⟩ := h2
      rw [jt_mx _ R huv h2] at h
      unfold mid at h
      -- the piece starts and ends inside the old part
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
            cases hs : seg Y c m with
            | nil => exact wne hs
            | cons e s =>
              rw [hs] at b2
              simp only [List.map_cons, List.cons_append, List.cons.injEq] at b2
              have := a1 y (by rw [b1]; simp)
              rw [← b2.1] at this; simp [kd] at this
      obtain ⟨C, rfl⟩ := hA
      have h3 : l.map NE.old ++ L₃ = (C ++ (seg Y c m).map NE.old) ++ B := by
        have := h; simp only [List.append_assoc] at this ⊢; exact List.append_cancel_left this
      have hB2 : ∃ D : List (NE S), B = D ++ L₃ ∧ l.map NE.old = C ++ (seg Y c m).map NE.old ++ D := by
        rcases List.append_eq_append_iff.mp h3 with ⟨k, b1, b2⟩ | ⟨k, b1, b2⟩
        · rcases List.eq_nil_or_concat k with rfl | ⟨k', y, rfl⟩
          · exact ⟨[], by simpa using b2.symm, by simpa using b1.symm⟩
          · exfalso
            rcases List.eq_nil_or_concat (seg Y c m) with h4 | ⟨s, e, h4⟩
            · exact wne h4
            · rw [h4, List.concat_eq_append, List.concat_eq_append, List.map_append, ← List.append_assoc, ← List.append_assoc] at b1
              have := (List.append_inj' b1 rfl).2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
              have h5 := a3 y (by rw [b2]; simp)
              rw [← this] at h5; simp [kd] at h5
        · exact ⟨k, b2, b1⟩
      obtain ⟨D, rfl, h4⟩ := hB2
      obtain ⟨x, D', rfl, h5, rfl⟩ := List.map_eq_append_iff.mp h4
      obtain ⟨C', s, rfl, rfl, h6⟩ := List.map_eq_append_iff.mp h5
      have inj : Function.Injective (NE.old (S := S)) := fun a b h => NE.old.inj h
      have h7 : s = seg Y c m := List.map_injective_iff.mpr inj h6
      subst h7
      exact ⟨C', D', h2, rfl, rfl⟩
    · exfalso
      rw [jt_cor _ huv h2] at h
      have : NE.old ((seg Y c m).head wne) ∈ ([.cor u v ((rot R hn).cp u v) ((rot R hn).cp v u)] : List (NE S)) := by
        rw [h]; simp only [List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨_, List.head_mem wne, rfl⟩)
      simp at this
  obtain ⟨C, D, m1, a1, _⟩ := mx u v A B hne h
  obtain ⟨C', D', m2, _, a2⟩ := mx u' v' A' B' hne' h'
  have m3 := m1.splice R hne hne' huv' hB m2
  rw [jt_mx _ R huv' m3, a1, a2]
  have e1 : lft u ((rot R hn).cp u v') (C ++ seg Y c m ++ D') = lft u ((rot R hn).cp u v) (C ++ seg Y c m ++ D) := by
    cases u with
    | inl a => rfl
    | inr X =>
      have ep := rs1 R hn hne huv' hY hm g1 g3
      rw [(rot R hn).cp_congr (X := .inr X) (v := v') (v' := v) (by rw [ep, sub_self]; exact dvd_zero _)]
      unfold lft
      have : ∀ D : List S.E, (C ++ seg Y c m ++ D).head? = (C ++ seg Y c m).head? := fun D => by
        rw [List.head?_append_of_ne_nil]; simp; intro _; exact List.length_pos_iff.mp hB.len
      rw [this D, this D']
  have e2 : rgt v' ((rot R hn).cp v' u) (C ++ seg Y c m ++ D') = rgt v' ((rot R hn).cp v' u') (C' ++ seg Y c m ++ D') := by
    cases v' with
    | inl a => rfl
    | inr X =>
      have q1 := g2.rl R hne'
      have q2 := g3.rl R huv'
      rw [rl_seg] at q1 q2
      have ep := rs1 R hn (Ne.symm hne') (Ne.symm huv') hY.rvl (by rw [per_rvl]; exact hm) q1 q2
      rw [(rot R hn).cp_congr (X := .inr X) (v := u) (v' := u') (by rw [ep, sub_self]; exact dvd_zero _)]
      unfold rgt
      have : ∀ C : List S.E, (C ++ seg Y c m ++ D').getLast? = (seg Y c m ++ D').getLast? := fun C => by
        rw [List.append_assoc, List.getLast?_append_of_ne_nil]; simp; intro h; exact absurd h (List.length_pos_iff.mp hB.len)
      rw [this C, this C']
  unfold mid
  rw [e1, e2]; simp

end EB
