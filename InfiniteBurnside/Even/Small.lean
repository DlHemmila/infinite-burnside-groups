import InfiniteBurnside.Even.Near

/-! Small orbits of finite groups: a point whose way to all its images contains no block. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- No 15 laps of a line on the path. -/
def NB (S : PathSys G) (a b : G) : Prop := ∀ f c m, Lin S f → 15 * per f ≤ m → ¬ seg f c m <:+: S.path a b

theorem on_infix {a b : G} {g : ℤ → S.E} {x : ℤ} {m : ℕ} (hm : 0 < m) (h : On (T (S := S) (.pt a) (.pt b)) g x (x + m)) :
    seg g x m <:+: S.path a b := by
  refine pl_infix (c := x) (by intro h; have := congrArg List.length h; simp at this; omega) (fun i hi => ?_)
  rw [length_seg] at hi
  rw [seg_get _ _ _ _ hi]; exact h _ (by omega) (by omega)

theorem rl_sg (Y : ℤ → S.E) (c : ℤ) (m : ℕ) : rl (seg Y c m) = seg (rvl Y) (-c - m) m := by
  rw [seg_rvl]; unfold rl; congr 3; ring

theorem NB.symm {a b : G} (h : NB S a b) : NB S b a := by
  intro f c m hf hm ⟨U, V, hi⟩
  refine h (rvl f) (-c - m) m hf.rvl (by rw [per_rvl]; exact hm) ⟨rl V, rl U, ?_⟩
  have e : S.path a b = rl (S.path b a) := S.rev_path b a
  rw [← rl_sg, e, ← hi, rl_app, rl_app, List.append_assoc]

/-- If one of two points that are joined without blocks has a signal, both have the same position. -/
theorem NB.bt (R : Rules S n) {a b : G} (h : NB S a b) {X U : ℤ → S.E} (hX : Cur S X) {x : ℤ} (hs : Sg X (Pi X (.pt a)) U x) :
    EB.bt X (.pt b) = EB.bt X (.pt a) := by
  have p := hs.1.1.pos
  have h0 := hs.nn
  have oa : ∀ {X : ℤ → S.E}, Off X (.pt a) := ⟨trivial, trivial⟩
  have key : ∀ X : ℤ → S.E, Cur S X → On (Pi X (.pt a)) U x (x + 34 * per U) →
      ∀ q < cw X (.pt a) + (x + 15 * per U), pth X (.pt b) q = pth X (.pt a) q := by
    intro X hX on
    have on' := on.pth (by omega)
    rcases T_cut R (u := .nd (rvl X)) (v := .pt a) (w := .pt b) hX.1.rvl trivial trivial trivial trivial trivial (hs.1.1.shf (- cw X (.pt a)))
      (x := cw X (.pt a) + x + 11 * per U) (m := 15 * per U) (by rw [per_shf]) (d := cw X (.pt a) + x + 15 * per U)
      (l := cw X (.pt a) + x + 19 * per U) (by rw [per_shf]; push_cast; omega) (on'.mono (by omega) (by push_cast; omega)) with h1 | ⟨s, h1⟩
    · exact fun q hq => h1 q (by omega)
    · exfalso
      have cF := (hs.1.1.shf (- cw X (.pt a))).shf (-s)
      refine h.symm _ (cw X (.pt a) + x + 19 * per U + s) (15 * per U) cF (by rw [per_shf, per_shf]) (on_infix (by omega) (fun q h2 h3 => ?_))
      push_cast at h3
      have := h1 (q - s) (by omega)
      rw [sub_add_cancel] at this
      rw [this]
      have := on' (q - s) (by omega) (by omega)
      unfold pth at this; rw [this]; simp only [shf_apply, sub_eq_add_neg]
  have hz : (Obj.pt a : Obj S).ok := trivial
  have hz' : (Obj.pt b : Obj S).ok := trivial
  have ob : Off X (.pt b) := ⟨trivial, trivial⟩
  have cl : Cl X (.pt a) (.pt b) (x + 15 * per U) := ⟨key X hX hs.2.2.1, key (rvl X) hX.rvl (by rw [Pi_rvl R hX.1 hz oa]; exact hs.2.2.1)⟩
  have on15 := hs.2.2.1.mono le_rfl (show x + 15 * (per U : ℤ) ≤ x + 34 * per U by omega)
  have cc := cl.cw R hX.1 hz oa hz' ob hs.1.1 (x := x) (by omega) (on15.mono le_rfl (by omega))
  exact cl.bt R hX.1 hz oa hz' ob cc (by omega) (Or.inl (by have := ray R hX hz oa hs.1 hs.2.1 on15; omega))

theorem NB.vv (R : Rules S n) {a b : G} (h : NB S a b) {X : ℤ → S.E} (hX : Cur S X) : EB.vv X (.pt b) - EB.vv X (.pt a) ≤ 76 * per X := by
  have ka : (Obj.pt a : Obj S).ck := trivial
  have kb : (Obj.pt b : Obj S).ck := trivial
  have oa : Off X (.pt a) := ⟨trivial, trivial⟩
  have ob : Off X (.pt b) := ⟨trivial, trivial⟩
  have pX := hX.1.pos
  have ra := vv_rd R hX ka oa
  have rb := vv_rd R hX kb ob
  have na := rd_near R hX ka.ok oa ra
  have nb := rd_near R hX kb.ok ob rb
  by_cases c : ∃ s, Ch X (.pt a) s
  · obtain ⟨s, c⟩ := c
    have := h.bt R hX c.sg; omega
  by_cases c' : ∃ s, Ch X (.pt b) s
  · obtain ⟨s, c'⟩ := c'
    have := h.symm.bt R hX c'.sg; omega
  push_neg at c c'
  have ea : EB.vv X (.pt a) = 2 * EB.bt X (.pt a) := by
    rcases ra with ⟨s, h1, _⟩ | ⟨_, h1⟩; exact (c s h1).elim; exact h1
  have eb : EB.vv X (.pt b) = 2 * EB.bt X (.pt b) := by
    rcases rb with ⟨s, h1, _⟩ | ⟨_, h1⟩; exact (c' s h1).elim; exact h1
  have l1 := bt_bd R hX ka.ok oa
  have l2 := bt_bd R hX kb.ok ob
  have run : Lv X (.pt b) - Rv X (.pt a) < 15 * per X := by
    by_contra hc
    obtain ⟨d, h3, _⟩ := run_of R hX.1 (u := .pt a) (v := .pt b) trivial trivial trivial oa ob (by omega)
    exact h _ (Rv X (.pt a) - d) (15 * per X) (hX.1.shf d) (by rw [per_shf]) (on_infix (by omega) (fun q h4 h5 => by
      push_cast at h5; exact h3 q (by omega) (by omega)))
  rw [ea, eb]; omega

variable (R : Rules S n) (hn : 311 < n)

/-- Without blocks all readings are close. -/
theorem NB.close {a b : G} (h : NB S a b) {X : OO S} (hX : (rot R hn).L X) : (rot R hn).d X (.inl a) (.inl b) ≤ 40 := by
  obtain ⟨U, rfl⟩ := hX
  by_contra hc
  have hc : 40 < (pp (origins S).choose (.inr U) (.inl a) - pp (origins S).choose (.inr U) (.inl b)).natAbs := not_le.mp hc
  have hU := rp_cur U
  have hp := hU.1.pos
  have h3 := h.vv R hU
  have h4 := h.symm.vv R hU
  simp only [pp_inr, toO_inl] at hc
  rcases (by omega : 41 ≤ rd (EB.vv (rp U) (.pt b) - (origins S).choose U) (per (rp U)) - rd (EB.vv (rp U) (.pt a) - (origins S).choose U) (per (rp U)) ∨
      41 ≤ rd (EB.vv (rp U) (.pt a) - (origins S).choose U) (per (rp U)) - rd (EB.vv (rp U) (.pt b) - (origins S).choose U) (per (rp U))) with h1 | h1
  · have h2 := rd_far hp h1; omega
  · have h2 := rd_far hp h1; omega

/-- A way without blocks has none in the quotient. -/
theorem nb_old {a b : G} (h : NB S a b) : NB (newS R hn) (a : QQ R hn) (b : QQ R hn) := by
  intro F c m hF hm hi
  have ht : (rot R hn).Tight (.inl a) (.inl b) := fun X hX _ _ => by have := h.close R hn hX; omega
  have e : (newS R hn).path (a : QQ R hn) (b : QQ R hn) = (RR R hn (.inl a) (.inl b)).map (Orb.mk _) := qpath_eq R hn ht
  rw [e] at hi
  have hp := hF.pos
  obtain ⟨A, C, hAC⟩ := hi
  have hno : ∀ i : ℤ, c ≤ i → i < c + m → kq R hn (F i) ≠ 4 := by
    intro i h1 h2 h3
    have h4 : ((RR R hn (.inl a) (.inl b)).map (Orb.mk (KD R hn)))[A.length + (i - c).toNat]? = some (F i) := by
      rw [← hAC, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_seg]; omega),
        seg_get _ _ _ _ (by omega)]
      congr 2; omega
    rw [List.getElem?_map, Option.map_eq_some_iff, RR_none R hn (fun X hX => by have := h.close R hn hX.1; have := hX.2.2.2; omega)] at h4
    obtain ⟨x, h5, h6⟩ := h4
    exact jt_nocrs _ _ _ x (List.mem_of_getElem? h5) (by rw [← h6] at h3; exact h3)
  have h0 := all_old R hn hF (c := c) (m := m) (by omega) ht hAC.symm hno
  obtain ⟨A', B', W, _, _, _, hW, hC, _, M, hM, hWM⟩ := piece_lift R hn h0 (c := c) (m := m) (by omega) ht hAC.symm
  obtain ⟨Y, hY, pY, _, rfl⟩ := newline R hn hF h0 (c := c) (m := m) (by omega) hW hC
  obtain ⟨c', hc'⟩ := hM.1 true true
  exact h Y c m hY.1 (by rw [pY]; exact hm) (hWM.trans (pl_infix (by
    rintro rfl; have := hWM.length_le; rw [length_seg, List.length_nil] at this; omega) hc'))

/-- From a nearest point there is no long line on the way to `X`. -/
theorem Near.dist {X Z : Ln S} {y : G} (h : Near (rp X) y) (hne : Z ≠ X) : (rot R hn).d (.inr Z) (.inl y) (.inr X) ≤ 154 := by
  by_contra hc
  have hX := rp_cur X
  have hXZ : (.inr X : OO S) ≠ .inr Z := fun h => hne (Sum.inr.inj h).symm
  obtain ⟨f, hf, hfZ, hr⟩ := runs R hn (u := .inl y) (v := .inr X) (X := Z) (by simp) hXZ (by simp) (by omega)
  have hp := hf.1.pos
  obtain ⟨r1, c, r2, _⟩ := hr true true
  set x := Rv f (en (.inl y) true) - c with hx
  have hon : On (T (.pt y) (.nd (rp X))) (shf f c) x (x + 53 * per f) := fun q a b => r2 q (by omega) (by omega)
  have pf : per (shf f c) = per f := per_shf _ _
  have b1 := h.any R hX.1 (hf.1.shf c) (x := x) (by rw [pf]; exact hon.mono le_rfl (by omega))
  rw [pf] at b1
  have ns : ¬ SL (shf f c) (rp X) := fun h1 => by
    have h2 : SL f (rp X) := (SL.shf f c).trans h1
    rcases hfZ with rfl | rfl
    · exact rp_ne hne h2
    · exact rp_ne hne ((SL.rvl _).trans h2)
  have := after_c R (u := .pt y) trivial hX (hf.shf c) ⟨trivial, trivial⟩ ns (bf_dif R y hX.1) (y := x + 8 * per f) (e := x + 53 * per f)
    (by omega) (hon.mono (by omega) le_rfl)
  rw [pf] at this; omega

/-- The way from a nearest point to its image under a symmetry of `X` has no block in the quotient. -/
theorem nb_new {X : Ln S} {y u : G} (h : Near (rp X) y) (hu : u • X = X) (hd : (rot R hn).d (.inr X) (.inl y) (.inl (u * y)) ≤ n) :
    NB (newS R hn) (y : QQ R hn) ((u : QQ R hn) * (y : QQ R hn)) := by
  intro F c m hF hm hi
  have hX := rp_cur X
  have hXL : (rot R hn).L (.inr X) := ⟨X, rfl⟩
  have hu' : u⁻¹ • X = X := inv_smul_eq_iff.mpr hu.symm
  have uX : u • (.inr X : OO S) = .inr X := congrArg Sum.inr hu
  have d1 : ∀ Z, (rot R hn).L Z → Z ≠ .inr X → (rot R hn).d Z (.inl y) (.inr X) ≤ 154 := by
    rintro _ ⟨Z, rfl⟩ hZ; exact h.dist R hn (fun h => hZ (by rw [h]))
  have d2 : ∀ Z, (rot R hn).L Z → Z ≠ .inr X → (rot R hn).d Z (.inr X) (.inl (u * y)) ≤ 154 := by
    intro Z hZ hZX
    have e := (rot R hn).d_inv u (X := Z) (a := .inr X) (b := .inl y) hZ (by rw [uX]; exact Ne.symm hZX) (by rintro h1; exact point_L R hn _ (h1 ▸ hZ))
    rw [uX] at e
    have e' : (rot R hn).d Z (.inr X) (.inl (u * y)) = (rot R hn).d (u⁻¹ • Z) (.inr X) (.inl y) := e
    rw [e', Rot.d_comm]
    exact d1 _ ((rot R hn).L_smul _ _ hZ) (fun h1 => hZX (by rw [← uX, ← h1, smul_inv_smul]))
  have d3 : ∀ Z, (rot R hn).L Z → Z ≠ .inr X → (rot R hn).d Z (.inl y) (.inl (u * y)) ≤ 311 := fun Z hZ hZX => by
    have := (rot R hn).d_tri Z (.inl y) (.inr X) (.inl (u * y)); have := d1 Z hZ hZX; have := d2 Z hZ hZX; omega
  have ht : (rot R hn).Tight (.inl y) (.inl (u * y)) := fun Z hZ _ _ => by
    by_cases hZX : Z = .inr X
    · rw [hZX]; exact hd
    · have := d3 Z hZ hZX; omega
  have e : (newS R hn).path (y : QQ R hn) ((u : QQ R hn) * (y : QQ R hn)) = (RR R hn (.inl y) (.inl (u * y))).map (Orb.mk _) := qpath_eq R hn (b := u * y) ht
  rw [e] at hi
  have hp := hF.pos
  obtain ⟨A, C, hAC⟩ := hi
  -- at most one tie
  have one : ∀ (i j : ℕ) (a b : NE S), (RR R hn (.inl y) (.inl (u * y)))[i]? = some a → (RR R hn (.inl y) (.inl (u * y)))[j]? = some b →
      kd a = 4 → kd b = 4 → i = j := by
    by_cases hT : (rot R hn).Tie (.inl y) (.inl (u * y)) (.inr X)
    · rw [RR_split R hn ht hT, RR_none R hn (fun Z hZ => by have := d1 Z hZ.1 hZ.2.2.1; have := hZ.2.2.2; omega),
        RR_none R hn (fun Z hZ => by have := d2 Z hZ.1 hZ.2.1; have := hZ.2.2.2; omega)]
      have key : ∀ (i : ℕ) (a : NE S), (jt (rot R hn) (.inl y) (.inr X) ++ crO (.inr X) ((rot R hn).cp (.inr X) (.inl y)) ((rot R hn).cp (.inr X) (.inl (u * y))) ::
          jt (rot R hn) (.inr X) (.inl (u * y)))[i]? = some a → kd a = 4 → i = (jt (rot R hn) (.inl y) (.inr X)).length := by
        intro i a h1 h2
        by_contra h3
        rcases Nat.lt_or_ge i (jt (rot R hn) (.inl y) (.inr X)).length with h4 | h4
        · rw [List.getElem?_append_left h4] at h1
          exact jt_nocrs _ _ _ a (List.mem_of_getElem? h1) h2
        · rw [List.getElem?_append_right h4, List.getElem?_cons, if_neg (by omega)] at h1
          exact jt_nocrs _ _ _ a (List.mem_of_getElem? h1) h2
      intro i j a b h1 h2 h3 h4
      rw [key i a h1 h3, key j b h2 h4]
    · rw [RR_none R hn (fun Z hZ => by
        by_cases hZX : Z = .inr X
        · exact hT (hZX ▸ hZ)
        · have := d3 Z hZ.1 hZX; have := hZ.2.2.2; omega)]
      intro i _ a _ h1 _ h2 _
      exact absurd h2 (jt_nocrs _ _ _ a (List.mem_of_getElem? h1))
  have at4 : ∀ i : ℤ, c ≤ i → i < c + m → kq R hn (F i) = 4 → ∃ a, (RR R hn (.inl y) (.inl (u * y)))[A.length + (i - c).toNat]? = some a ∧ kd a = 4 := by
    intro i h1 h2 h3
    have h4 : ((RR R hn (.inl y) (.inl (u * y))).map (Orb.mk (KD R hn)))[A.length + (i - c).toNat]? = some (F i) := by
      rw [← hAC, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_seg]; omega),
        seg_get _ _ _ _ (by omega)]
      congr 2; omega
    rw [List.getElem?_map, Option.map_eq_some_iff] at h4
    obtain ⟨a, h5, h6⟩ := h4
    exact ⟨a, h5, by rw [← h6] at h3; exact h3⟩
  by_cases hno : ∀ i : ℤ, c ≤ i → i < c + m → kq R hn (F i) ≠ 4
  · have h0 := all_old R hn hF (c := c) (m := m) (by omega) ht hAC.symm hno
    obtain ⟨A', B', W, _, _, _, hW, hC, _, M, hM, hWM⟩ := piece_lift R hn h0 (c := c) (m := m) (by omega) ht hAC.symm
    obtain ⟨Y, hY, pY, _, rfl⟩ := newline R hn hF h0 (c := c) (m := m) (by omega) hW hC
    obtain ⟨c', hc'⟩ := hM.1 true true
    obtain ⟨M₁, M₂, hM₂⟩ := hWM
    rw [← hM₂] at hc'
    have h1 := blk_on ((Pl.app.mp (Pl.app.mp hc').1).2)
    refine h.path R (u := u) hX ?_ (hY.shf (c - (c' + M₁.length))) (x := c' + M₁.length) (h1.mono le_rfl ?_)
    · have := rp_smul u⁻¹ X; rwa [hu'] at this
    · rw [per_shf, pY]; omega
  · push_neg at hno
    obtain ⟨i, i1, i2, i3⟩ := hno
    obtain ⟨a, a1, a2⟩ := at4 i i1 i2 i3
    by_cases hi' : i + per F < c + m
    · obtain ⟨b, b1, b2⟩ := at4 (i + per F) (by omega) hi' (by have := kq_per R hn hF i 1; rw [one_mul] at this; rw [this]; exact i3)
      have := one _ _ _ _ a1 b1 a2 b2; omega
    · obtain ⟨b, b1, b2⟩ := at4 (i - per F) (by omega) (by omega) (by have := kq_per R hn hF i (-1); rw [neg_one_mul, ← sub_eq_add_neg] at this; rw [this]; exact i3)
      have := one _ _ _ _ a1 b1 a2 b2; omega

end EB
