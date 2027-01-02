import InfiniteBurnside.Even.Splice

/-! The exchange rule for the new paths. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

/-- A tie edge on the path of a tight pair cuts the chain. -/
theorem crs_split {u v : OO S} (ht : (rot R hn).Tight u v) {A B : List (NE S)} {x : NE S} (hx : kd x = 4)
    (h : RR R hn u v = A ++ x :: B) : ∃ X, (rot R hn).Tie u v X ∧ x = crO X ((rot R hn).cp X u) ((rot R hn).cp X v) ∧
      A = RR R hn u X ∧ B = RR R hn X v := by
  have hN := (rot R hn).hN
  induction hm : (rot R hn).tc u v using Nat.strong_induction_on generalizing u v A B with
  | _ m ih =>
  by_cases h1 : ∃ X, (rot R hn).Tie u v X
  swap
  · push_neg at h1
    rw [RR_none R hn h1] at h
    exact absurd hx (jt_nocrs _ _ _ x (by rw [h]; simp))
  obtain ⟨Y, hY⟩ := h1
  have t1 := tie_halves R hn ht hY
  have tl := (rot R hn).tc_lt hY
  have big := tie_big R hn hY
  have h0 := h
  rw [RR_split R hn ht hY] at h
  -- the tie `X` of a half is a tie of the whole pair
  have mir : ∀ {u v Y X : OO S}, (rot R hn).Tight u v → (rot R hn).Tie u v Y → (rot R hn).Tie Y v X →
      (rot R hn).Tie u v X ∧ (rot R hn).p X u = (rot R hn).p X Y ∧ (rot R hn).Tie u X Y ∧ (rot R hn).p Y X = (rot R hn).p Y v := by
    intro u v Y X ht hY hX
    have big := tie_big R hn hY
    obtain ⟨a1, a2⟩ := (rot R hn).tie_left hY.1 hY.2.2.1.symm hY.2.1.symm (by rwa [Rot.d_comm]) (hX.symm)
    have a3 := (rot R hn).ps X Y v hX.1 hY.1 hX.2.1 hX.2.2.1.symm hY.2.2.1.symm (by have := tie_big R hn hX; unfold Rot.d at this; exact this)
    refine ⟨a1.symm, a2, ⟨hY.1, hY.2.1, hX.2.1.symm, ?_⟩, a3.symm⟩
    have := hY.2.2.2
    unfold Rot.d at *; rw [← a3]; exact this
  rcases List.append_eq_append_iff.mp h with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      rw [List.append_nil] at h1
      exact ⟨Y, hY, h2.1.symm, h1, h2.2.symm⟩
    | cons y l =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨X, hX, e1, e2, e3⟩ := ih _ (by omega) t1.2 h2 rfl
      obtain ⟨b1, b2, b3, b4⟩ := mir ht hY hX
      refine ⟨X, b1, ?_, ?_, e3⟩
      · rw [e1, (rot R hn).cp_congr (X := X) (v := Y) (v' := u) (by rw [b2, sub_self]; exact dvd_zero _)]
      · have t2 := tie_halves R hn ht b1
        rw [RR_split R hn t2.1 b3, h1, e2, (rot R hn).cp_congr (X := Y) (v := X) (v' := v) (by rw [b4, sub_self]; exact dvd_zero _)]
  · cases l with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      rw [List.append_nil] at h1
      exact ⟨Y, hY, h2.1, h1.symm, h2.2⟩
    | cons y l =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨X, hX, e1, e2, e3⟩ := ih _ (by omega) t1.1 h1 rfl
      obtain ⟨b1, b2, b3, b4⟩ := mir ht.symm hY.symm hX.symm
      refine ⟨X, b1.symm, ?_, e2, ?_⟩
      · rw [e1, (rot R hn).cp_congr (X := X) (v := Y) (v' := v) (by rw [b2, sub_self]; exact dvd_zero _)]
      · have t2 := tie_halves R hn ht b1.symm
        rw [RR_split R hn t2.2 b3.symm, h2, e3, (rot R hn).cp_congr (X := Y) (v := X) (v' := u) (by rw [b4, sub_self]; exact dvd_zero _)]

theorem q_lift (a b : QQ R hn) : ∃ a₀ b₀ : G, (a₀ : QQ R hn) = a ∧ (b₀ : QQ R hn) = b ∧ (rot R hn).Tight (.inl a₀) (.inl b₀) := by
  obtain ⟨a₀, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b₀, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨ε, h1, h2⟩ := tight_lift R hn a₀ b₀
  exact ⟨a₀, ε * b₀, rfl, ((Orb.qeq _).mpr ⟨ε, h1, rfl⟩).symm, h2⟩

/-- Two tight pairs with the same tie, seen in the quotient, can be recombined there. -/
theorem tie_exchange {a b a' b' : G} (ht : (rot R hn).Tight (.inl a) (.inl b)) (ht' : (rot R hn).Tight (.inl a') (.inl b'))
    {X X' : OO S} (hX : (rot R hn).Tie (.inl a) (.inl b) X) (hX' : (rot R hn).Tie (.inl a') (.inl b') X')
    (he : Orb.mk (KD R hn) (crO X ((rot R hn).cp X (.inl a)) ((rot R hn).cp X (.inl b))) =
      Orb.mk (KD R hn) (crO X' ((rot R hn).cp X' (.inl a')) ((rot R hn).cp X' (.inl b')))) :
    qpath R hn a b' = (RR R hn (.inl a) X).map (Orb.mk _) ++
      Orb.mk (KD R hn) (crO X ((rot R hn).cp X (.inl a)) ((rot R hn).cp X (.inl b))) :: (RR R hn X' (.inl b')).map (Orb.mk _) := by
  obtain ⟨Y, rfl⟩ := hX.1
  obtain ⟨Y', rfl⟩ := hX'.1
  obtain ⟨δ, h1, h2⟩ := (Orb.eq _).mp he.symm
  have h2 : NE.crs (δ • Y') (sA δ ((rot R hn).cp (.inr Y') (.inl a'))) (sA δ ((rot R hn).cp (.inr Y') (.inl b'))) =
    NE.crs Y ((rot R hn).cp (.inr Y) (.inl a)) ((rot R hn).cp (.inr Y) (.inl b)) := h2
  obtain ⟨e1, _, e3⟩ := NE.crs.inj h2
  -- the reading of b' agrees with that of b up to full turns
  have e4 : (rot R hn).cp (.inr Y) (.inl (δ * b')) = (rot R hn).cp (.inr Y) (.inl b) := by
    rw [← e3]
    have := (rot R hn).cp_smul δ (X := .inr Y') (v := .inl b') (by simp)
    have e5 : (δ • (Sum.inr Y' : OO S)) = .inr Y := congrArg Sum.inr e1
    rw [e5] at this; exact this.symm
  have hN := (rot R hn).hN
  have hL : (rot R hn).L (.inr Y) := ⟨Y, rfl⟩
  have e6 : (.inl b : OO S) ∈ (rot R hn).cp (.inr Y) (.inl (δ * b')) := by
    rw [e4]; exact ⟨hL, by simp, by rw [sub_self]; exact dvd_zero _⟩
  obtain ⟨k, hk⟩ := e6.2.2
  -- rotate b' about the tie
  set r := (rot R hn).ρ (.inr Y) ^ k with hr
  have hrH : r ∈ (rot R hn).H (.inr Y) := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have hrD : r ∈ KD R hn := (rot R hn).H_le_D hL hrH
  have p1 : (rot R hn).p (.inr Y) (.inl (r * (δ * b'))) = (rot R hn).p (.inr Y) (.inl b) := by
    have := (rot R hn).p_pow hL (z := .inl (δ * b')) (by simp) k
    refine Eq.trans this ?_; linarith
  have t1 := tie_halves R hn ht hX
  have t2 := (tie_halves R hn ht' hX').2.smul (rot R hn) δ
  have e5 : (δ • (Sum.inr Y' : OO S)) = .inr Y := congrArg Sum.inr e1
  rw [e5] at t2
  have t3 := t2.smul (rot R hn) r
  rw [(rot R hn).H_fix hL hrH] at t3
  have hd : (rot R hn).d (.inr Y) (.inl a) (.inl (r * (δ * b'))) = 2 * n := by
    have := hX.2.2.2; unfold Rot.d at *; rw [p1]; exact this
  have tt : (rot R hn).Tight (.inl a) (.inl (r * (δ * b'))) :=
    ((rot R hn).glue_tight hL (by simp) (by simp) (by rw [hd]; omega) (le_of_eq hd)).mpr ⟨t1.1, t3⟩
  have tX : (rot R hn).Tie (.inl a) (.inl (r * (δ * b'))) (.inr Y) := ⟨hL, by simp, by simp, hd⟩
  have eb : ((r * (δ * b') : G) : QQ R hn) = b' := ((Orb.qeq _).mpr ⟨r * δ, Subgroup.mul_mem _ hrD h1, by rw [mul_assoc]⟩).symm
  rw [← eb, qpath_eq R hn tt, RR_split R hn tt tX, List.map_append, List.map_cons,
    (rot R hn).cp_congr (X := .inr Y) (v := .inl (r * (δ * b'))) (v' := .inl b) (by rw [p1, sub_self]; exact dvd_zero _)]
  congr 2
  -- the second half is moved by an element of the kernel
  have s1 := RR_smul R hn (tie_halves R hn ht' hX').2 δ
  rw [e5] at s1
  have s2 := RR_smul R hn t2 r
  rw [(rot R hn).H_fix hL hrH] at s2
  have s2 : RR R hn (.inr Y) (.inl (r * (δ * b'))) = (RR R hn (.inr Y) (δ • .inl b')).map (fun e => r • e) := s2
  rw [s2, Rot.map_mk hrD, s1]; exact Rot.map_mk h1 _

theorem exch_new {a b a' b' : QQ R hn} {U V U' V' B : List (newS R hn).E} (hB : Blk (newS R hn) B)
    (h : (newS R hn).path a b = U ++ B ++ V) (h' : (newS R hn).path a' b' = U' ++ B ++ V') : (newS R hn).path a b' = U ++ B ++ V' := by
  obtain ⟨F, c, m, hF, rfl, hm⟩ := hB
  obtain ⟨a₀, b₀, rfl, rfl, ht⟩ := q_lift R hn a b
  obtain ⟨a₁, b₁, rfl, rfl, ht'⟩ := q_lift R hn a' b'
  have h : qpath R hn a₀ b₀ = U ++ seg F c m ++ V := h
  have h' : qpath R hn a₁ b₁ = U' ++ seg F c m ++ V' := h'
  show qpath R hn a₀ b₁ = U ++ seg F c m ++ V'
  rw [qpath_eq R hn ht] at h
  rw [qpath_eq R hn ht'] at h'
  have hp := hF.pos
  by_cases hc : ∃ i : ℤ, c ≤ i ∧ i < c + m ∧ kq R hn (F i) = 4
  · obtain ⟨i, i1, i2, i3⟩ := hc
    obtain ⟨s, t, hst⟩ : ∃ s t, seg F c m = s ++ F i :: t := by
      have : F i ∈ seg F c m := by
        unfold seg; rw [List.mem_map]
        exact ⟨(i - c).toNat, List.mem_range.mpr (by omega), by congr 1; omega⟩
      obtain ⟨s, t, h⟩ := List.append_of_mem this
      exact ⟨s, t, h⟩
    have cut : ∀ {u v : OO S} {U V : List (newS R hn).E}, (rot R hn).Tight u v → (RR R hn u v).map (Orb.mk _) = U ++ seg F c m ++ V →
        ∃ X, (rot R hn).Tie u v X ∧ Orb.mk (KD R hn) (crO X ((rot R hn).cp X u) ((rot R hn).cp X v)) = F i ∧
          (RR R hn u X).map (Orb.mk _) = U ++ s ∧ (RR R hn X v).map (Orb.mk _) = t ++ V := by
      intro u v U V ht h
      rw [hst] at h
      have h : (RR R hn u v).map (Orb.mk _) = (U ++ s) ++ (F i :: (t ++ V)) := by rw [h]; simp
      obtain ⟨A, L, e1, e2, e3⟩ := List.map_eq_append_iff.mp h
      cases L with
      | nil => simp at e3
      | cons x L =>
        simp only [List.map_cons, List.cons.injEq] at e3
        obtain ⟨X, hX, f1, f2, f3⟩ := crs_split R hn ht (x := x) (by rw [← kq_mk R hn, e3.1]; exact i3) e1
        exact ⟨X, hX, by rw [← f1]; exact e3.1, by rw [← f2]; exact e2, by rw [← f3]; exact e3.2⟩
    obtain ⟨X, hX, x1, x2, _⟩ := cut ht h
    obtain ⟨X', hX', y1, _, y3⟩ := cut ht' h'
    rw [tie_exchange R hn ht ht' hX hX' (x1.trans y1.symm), x1, x2, y3, hst]; simp
  · push_neg at hc
    have old := all_old R hn hF (c := c) (m := m) (by omega) ht h (fun i h1 h2 => hc i h1 h2)
    obtain ⟨A, B, W, e1, e2, e3, e4, e5, _⟩ := piece_lift R hn old (by omega) ht h
    obtain ⟨A', B', W', e1', e2', e3', e4', e5', _⟩ := piece_lift R hn old (by omega) ht' h'
    obtain ⟨Y, hY, pY, _, rfl⟩ := newline R hn hF old (by omega) e4 e5
    have hm' : 7 * per Y ≤ m := by rw [pY]; exact hm
    have hBl := seg_blk hY.1 c hm'
    obtain ⟨δ, d1, d2⟩ := lift_old R hn W' (seg Y c m) (by
      rintro rfl
      have := congrArg List.length e4'
      simp at this; omega) e5' e5 (e4'.trans e4.symm)
    -- move the second pair
    have t2 := ht'.smul (rot R hn) δ
    have s2 := RR_smul R hn ht' δ
    rw [e1', List.map_append, List.map_append] at s2
    have e6 : (W'.map NE.old).map (fun e => δ • e) = (seg Y c m).map NE.old := by
      rw [d2, List.map_map, List.map_map]; rfl
    rw [e6] at s2
    have hne : (.inl a₀ : OO S) ≠ δ • .inl b₁ := by
      intro hc
      rw [← hc] at t2 s2
      exact gd_noret R (ne_of_RR R hn hBl s2) (ne_of_RR R hn hBl e1) hBl (gd_of R hn t2 (ne_of_RR R hn hBl s2) hBl s2)
        (gd_of R hn ht (ne_of_RR R hn hBl e1) hBl e1)
    obtain ⟨j1, j2⟩ := splice R hn _ _ _ _ _ _ _ _ _ Y c m rfl hY hm' hne ht t2 e1 s2
    have eb : ((δ * b₁ : G) : QQ R hn) = b₁ := ((Orb.qeq _).mpr ⟨δ, d1, rfl⟩).symm
    rw [← eb, qpath_eq R hn (a := a₀) (b := δ * b₁) j1]
    have j2 : RR R hn (.inl a₀) (.inl (δ * b₁)) = _ := j2
    rw [j2, List.map_append, List.map_append, e2, e4, Rot.map_mk d1, e3']

end EB
