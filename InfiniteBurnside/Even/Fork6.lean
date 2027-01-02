import InfiniteBurnside.Even.Fork5

/-! The fork rule with a gap, for the new paths. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem seg_cut {E : Type} (F : ℤ → E) (c : ℤ) {k m : ℕ} (h : k < m) :
    seg F c m = seg F c k ++ F (c + k) :: seg F (c + k + 1) (m - k - 1) := by
  apply List.ext_getElem?
  intro i
  by_cases h1 : i < k
  · rw [List.getElem?_append_left (by simpa using h1), seg_get _ _ _ _ (by omega), seg_get _ _ _ _ h1]
  · rw [List.getElem?_append_right (by simpa using h1), length_seg]
    by_cases h2 : i = k
    · subst h2; rw [seg_get _ _ _ _ h, Nat.sub_self, List.getElem?_cons_zero]
    · rw [show i - k = (i - k - 1) + 1 by omega, List.getElem?_cons_succ]
      by_cases h3 : i < m
      · rw [seg_get _ _ _ _ h3, seg_get _ _ _ _ (by omega)]; congr 2; omega
      · rw [seg_get_none _ _ _ _ (by omega), seg_get_none _ _ _ _ (by omega)]

theorem cut_lists {a b z : QQ R hn} {U V : List (newS R hn).E} {F : ℤ → (newS R hn).E} (hF : Lin (newS R hn) F) {c : ℤ} {m j l₀ : ℕ}
    (hm : 15 * per F ≤ m) (hj : j + 4 * per F ≤ l₀ ∧ 8 * per F ≤ l₀ ∧ j + 8 * per F ≤ m ∧ l₀ ≤ m) (h : (newS R hn).path a b = U ++ seg F c m ++ V) :
    U ++ seg F c j <+: (newS R hn).path a z ∨ seg F (c + l₀) (m - l₀) ++ V <:+ (newS R hn).path z b := by
  obtain ⟨a₀, b₀, rfl, rfl, ht⟩ := q_lift R hn a b
  obtain ⟨z₁, rfl⟩ := QuotientGroup.mk_surjective z
  have h : qpath R hn a₀ b₀ = U ++ seg F c m ++ V := h
  show _ <+: qpath R hn a₀ z₁ ∨ _ <:+ qpath R hn z₁ b₀
  rw [qpath_eq R hn ht] at h
  have hp := hF.pos
  by_cases hc : ∃ i : ℤ, c ≤ i ∧ i < c + m ∧ kq R hn (F i) = 4
  · -- three ties in the gap
    obtain ⟨i, i1, i2, i3⟩ := hc
    have e1 := Int.emod_nonneg (i - (c + j)) (show (per F : ℤ) ≠ 0 by omega)
    have e2 := Int.emod_lt_of_pos (i - (c + j)) (show (0 : ℤ) < per F by omega)
    have e3 := Int.emod_add_mul_ediv (i - (c + j)) (per F)
    set l := j + ((i - (c + j)) % (per F : ℤ)).toNat with hl
    have k0 : kq R hn (F (c + l)) = 4 := by
      rw [← i3, ← kq_per R hn hF (c + l) ((i - (c + j)) / per F)]; congr 2; rw [mul_comm]; omega
    have k1 : kq R hn (F (c + (l + per F : ℕ))) = 4 := by
      rw [← k0, ← kq_per R hn hF (c + l) 1]; congr 2; push_cast; ring
    have k2 : kq R hn (F (c + (l + 2 * per F : ℕ))) = 4 := by
      rw [← k0, ← kq_per R hn hF (c + l) 2]; congr 2; push_cast; ring
    have s1 := seg_cut F c (k := l + per F) (m := m) (by omega)
    obtain ⟨X, hX, x1, x2⟩ := q_cut R hn ht (P := U ++ seg F c (l + per F)) (Q := seg F (c + (l + per F : ℕ) + 1) (m - (l + per F) - 1) ++ V) k1 (by
      rw [h, s1]; simp)
    have t1 := tie_halves R hn ht hX
    have s2 := seg_cut F c (k := l) (m := l + per F) (by omega)
    obtain ⟨X₁, hX₁, y1, _⟩ := q_cut R hn t1.1 (P := U ++ seg F c l) (Q := seg F (c + l + 1) (l + per F - l - 1)) k0 (by rw [x1, s2]; simp)
    have s3 := seg_cut F (c + (l + per F : ℕ) + 1) (k := per F - 1) (m := m - (l + per F) - 1) (by omega)
    have e4 : c + ((l + per F : ℕ) : ℤ) + 1 + ((per F - 1 : ℕ) : ℤ) = c + ((l + 2 * per F : ℕ) : ℤ) := by push_cast; omega
    obtain ⟨X₃, hX₃, _, y3⟩ := q_cut R hn t1.2 (P := seg F (c + (l + per F : ℕ) + 1) (per F - 1))
      (Q := seg F (c + (l + per F : ℕ) + 1 + ((per F - 1 : ℕ) : ℤ) + 1) (m - (l + per F) - 1 - (per F - 1) - 1) ++ V) k2 (by
        rw [x2, s3, e4]; simp)
    rcases tie_fork R hn ht hX hX₁ hX₃ z₁ with h1 | h1
    · left; rw [y1] at h1
      refine List.IsPrefix.trans ?_ h1
      rw [show l = j + (l - j) by omega, seg_add, ← List.append_assoc]; exact List.prefix_append _ _
    · right; rw [y3] at h1
      refine List.IsSuffix.trans ?_ h1
      have e5 : m - (l + per F) - 1 - (per F - 1) - 1 = (l₀ - (l + 2 * per F + 1)) + (m - l₀) := by omega
      rw [e5, seg_add, List.append_assoc]
      refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
      refine ⟨[], ?_⟩
      rw [List.nil_append]; congr 2; push_cast; omega
  · push_neg at hc
    have old := all_old R hn hF (c := c) (m := m) (by omega) ht h (fun i h1 h2 => hc i h1 h2)
    -- a piece of 15 laps around the gap
    obtain ⟨s, hs⟩ : ∃ s, s = j - min j (7 * per F) := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = min (l₀ - s) (15 * per F) := ⟨_, rfl⟩
    have h' : (RR R hn (.inl a₀) (.inl b₀)).map (Orb.mk _) = (U ++ seg F c s) ++ seg F (c + s) (15 * per F) ++ (seg F (c + (s + 15 * per F : ℕ)) (m - (s + 15 * per F)) ++ V) := by
      rw [h]
      conv_lhs => rw [show m = s + 15 * per F + (m - (s + 15 * per F)) by omega, seg_add, seg_add]
      simp only [List.append_assoc]
    obtain ⟨A, B, W, e1, e2, e3, e4, e5, hab, M, g1, g2⟩ := piece_lift R hn old (by omega) ht h'
    obtain ⟨Y, hY, pY, hYF, rfl⟩ := newline R hn hF old (by omega) e4 e5
    have hB := seg_blk hY.1 (c + s) (m := 15 * per F) (by rw [pY]; omega)
    have gW := g1.sub g2 ⟨_, hB, List.infix_rfl⟩
    obtain ⟨w, hw⟩ := gW.1 true true
    have hw : Pl (T (S := S) (.pt a₀) (.pt b₀)) (seg Y (c + s) (15 * per F)) w := hw
    have es : ∀ x k, seg (shf Y (c + s - w)) x k = seg Y (x + (c + s - w)) k := fun x k => seg_shf _ _ _ _
    have pY' : per (shf Y (c + s - w)) = per F := by rw [per_shf, pY]
    have C : Cx R hn a₀ b₀ (shf Y (c + s - w)) w ((j - s : ℕ) : ℤ) (p' : ℤ) A B := by
      refine ⟨hY.shf _, ht, hab, ?_, ?_, by omega, by rw [pY']; omega, by rw [pY']; omega, by rw [pY']; omega, by rw [pY']; omega⟩
      · rw [pY', es, show w + (c + s - w) = c + s by ring]; exact e1
      · rw [pY', es, show w + (c + s - w) = c + s by ring]; exact hw
    obtain ⟨δ, d1, H⟩ := C.fork z₁ (j := j - s) (k := 15 * per F - p') rfl (by rw [pY']; omega)
    have ez : ((δ * z₁ : G) : QQ R hn) = z₁ := ((Orb.qeq _).mpr ⟨δ, d1, rfl⟩).symm
    have toF : ∀ x k, ((seg Y x k).map NE.old).map (Orb.mk (KD R hn)) = seg F x k := fun x k => by
      unfold seg; rw [List.map_map, List.map_map]; exact List.map_congr_left (fun i _ => hYF _)
    rcases H with ⟨h2, Q, h3⟩ | ⟨h2, Q, h3⟩
    · left
      rw [← ez, qpath_eq R hn h2, ← h3, List.map_append, List.map_append, e2, es, toF]
      refine ⟨Q.map (Orb.mk _), ?_⟩
      congr 1
      rw [List.append_assoc]
      conv_lhs => rw [show j = s + (j - s) by omega, seg_add]
      congr 3; omega
    · right
      rw [← ez, qpath_eq R hn h2, ← h3, List.map_append, List.map_append, e3, es, toF]
      refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
      have e6 : seg F (w + p' + (c + s - w)) (15 * per F - p') ++ seg F (c + (s + 15 * per F : ℕ)) (m - (s + 15 * per F)) =
          seg F (c + (s + p' : ℕ)) (m - (s + p')) := by
        rw [show m - (s + p') = (15 * per F - p') + (m - (s + 15 * per F)) by omega, seg_add]
        congr 2
        · push_cast; ring
        · push_cast; omega
      rw [← List.append_assoc, e6, show m - (s + p') = (l₀ - (s + p')) + (m - l₀) by omega, seg_add, List.append_assoc]
      refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
      refine ⟨[], ?_⟩
      rw [List.nil_append]; congr 2; push_cast; omega

/-- The fork rule of the new path system. -/
theorem cut_new {a b : QQ R hn} (z : QQ R hn) {F : ℤ → (newS R hn).E} (hF : Lin (newS R hn) F) {c : ℤ} {m i j l : ℕ} (hm : 15 * per F ≤ m)
    (h : At ((newS R hn).path a b) i F c m) (hj : j + 4 * per F ≤ l ∧ 8 * per F ≤ l ∧ j + 8 * per F ≤ m ∧ l ≤ m) :
    ((newS R hn).path a b).take (i + j) <+: (newS R hn).path a z ∨ ((newS R hn).path a b).drop (i + l) <:+ (newS R hn).path z b := by
  have hp := hF.pos
  have hl := h.len (by omega)
  have hs := h.split (by omega)
  have lU : (((newS R hn).path a b).take i).length = i := by rw [List.length_take]; omega
  have e1 : ((newS R hn).path a b).take (i + j) = ((newS R hn).path a b).take i ++ seg F c j := by
    conv_lhs => rw [hs]
    rw [List.append_assoc, List.take_append, lU, List.take_of_length_le (by omega), show i + j - i = j by omega]
    congr 1
    rw [show m = j + (m - j) by omega, seg_add, List.append_assoc, List.take_left' (length_seg _ _ _)]
  have e2 : ((newS R hn).path a b).drop (i + l) = seg F (c + l) (m - l) ++ ((newS R hn).path a b).drop (i + m) := by
    conv_lhs => rw [hs]
    rw [List.append_assoc, List.drop_append, lU, List.drop_of_length_le (by omega), List.nil_append, show i + l - i = l by omega]
    conv_lhs => rw [show m = l + (m - l) by omega, seg_add, List.append_assoc, List.drop_left' (length_seg _ _ _)]
    congr 3; omega
  rw [e1, e2]
  exact cut_lists R hn hF hm hj hs

end EB
