import InfiniteBurnside.Even.Lift

/-! Lines of the quotient without ties come from later lines. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem Cn.smul {l : List S.E} (h : Cn l) (g : G) : Cn (l.map (fun e => g • e)) := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    cases l with
    | nil => trivial
    | cons e' l => exact ⟨by rw [S.smul_src, ← S.smul_inv, S.smul_src, h.1], ih h.2⟩

theorem kq_per {F : ℤ → (newS R hn).E} (hF : Lin (newS R hn) F) (i k : ℤ) : kq R hn (F (i + k * per F)) = kq R hn (F i) := by
  rw [← hF.sh_zpow k i]; exact kq_smul R hn _ _

/-- A line that has two laps without ties on a path consists of old edges. -/
theorem all_old {F : ℤ → (newS R hn).E} (hF : Lin (newS R hn) F) {c : ℤ} {m : ℕ} (hm : 2 * per F ≤ m) {u v : OO S}
    (ht : (rot R hn).Tight u v) {A B : List (newS R hn).E} (h : (RR R hn u v).map (Orb.mk _) = A ++ seg F c m ++ B)
    (hno : ∀ i : ℤ, c ≤ i → i < c + m → kq R hn (F i) ≠ 4) : ∀ i, kq R hn (F i) = 0 := by
  intro i
  by_contra h0
  have hp := hF.pos
  have e1 := Int.emod_nonneg (i - c) (show (per F : ℤ) ≠ 0 by omega)
  have e2 := Int.emod_lt_of_pos (i - c) (show (0 : ℤ) < per F by omega)
  have e3 := Int.emod_add_mul_ediv (i - c) (per F)
  set j := (i - c) % (per F : ℤ) with hj
  have k0 : kq R hn (F (c + j)) = kq R hn (F i) := by
    have := kq_per R hn hF (c + j) ((i - c) / per F)
    rw [← this]; congr 2; rw [mul_comm]; omega
  have k1 : kq R hn (F (c + j + per F)) = kq R hn (F i) := by
    have := kq_per R hn hF (c + j) 1
    rw [one_mul] at this; rw [this, k0]
  -- the two places in the path upstairs
  have get : ∀ x : ℕ, x < m → ∃ z, (RR R hn u v)[A.length + x]? = some z ∧ Orb.mk (KD R hn) z = F (c + x) := by
    intro x hx
    have h1 := congrArg (fun l => l[A.length + x]?) h
    simp only at h1
    rw [List.getElem?_map, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [length_seg]; exact hx), seg_get _ _ _ _ hx] at h1
    cases h2 : (RR R hn u v)[A.length + x]? with
    | none => rw [h2] at h1; cases h1
    | some z => rw [h2, Option.map_some] at h1; exact ⟨z, rfl, Option.some.inj h1⟩
  obtain ⟨x, hx, hx'⟩ := get j.toNat (by omega)
  obtain ⟨y, hy, hy'⟩ := get (j.toNat + per F) (by omega)
  rw [show c + (j.toNat : ℤ) = c + j by omega] at hx'
  rw [show c + ((j.toNat + per F : ℕ) : ℤ) = c + j + per F by push_cast; omega] at hy'
  have a1 : kd x = kq R hn (F i) := by rw [← k0, ← hx', kq_mk]
  have a2 : kd y = kq R hn (F i) := by rw [← k1, ← hy', kq_mk]
  obtain ⟨k, z, b1, b2, b3, b4⟩ := RR_sep R hn ht _ _ x y (by omega) hx hy (by rw [a1, a2]) (by rw [a1]; exact h0)
    (by rw [a1, ← k0]; exact hno _ (by omega) (by omega))
  obtain ⟨z', c1, c2⟩ := get (k - A.length) (by omega)
  rw [show A.length + (k - A.length) = k by omega, b3, Option.some.injEq] at c1
  subst c1
  refine hno (c + ((k - A.length : ℕ) : ℤ)) (by omega) (by omega) ?_
  rw [← c2, kq_mk, b4]

/-- The lift of a piece of a line without ties. -/
theorem piece_lift {F : ℤ → (newS R hn).E} (h0 : ∀ i, kq R hn (F i) = 0) {c : ℤ} {m : ℕ} (hm : 0 < m) {u v : OO S}
    (ht : (rot R hn).Tight u v) {A B : List (newS R hn).E} (h : (RR R hn u v).map (Orb.mk _) = A ++ seg F c m ++ B) :
    ∃ (A' B' : List (NE S)) (W : List S.E), RR R hn u v = A' ++ W.map NE.old ++ B' ∧ A'.map (Orb.mk _) = A ∧ B'.map (Orb.mk _) = B ∧
      (W.map NE.old).map (Orb.mk (KD R hn)) = seg F c m ∧ Cn W ∧ u ≠ v ∧ ∃ M, Gd u v M ∧ W <:+: M := by
  rw [List.append_assoc] at h
  obtain ⟨A', L, e1, e2, e3⟩ := List.map_eq_append_iff.mp h
  obtain ⟨W', B', e4, e5, e6⟩ := List.map_eq_append_iff.mp e3
  have hold : ∀ L : List (NE S), (∀ x ∈ L, kd x = 0) → ∃ W : List S.E, L = W.map NE.old := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons x L ih =>
      intro hL
      obtain ⟨W, hW⟩ := ih (fun y hy => hL y (by simp [hy]))
      have hx := hL x (by simp)
      cases x with
      | old e => exact ⟨e :: W, by rw [hW]; rfl⟩
      | _ => simp [kd] at hx
  obtain ⟨W, rfl⟩ := hold W' (fun x hx => by
    have : Orb.mk (KD R hn) x ∈ seg F c m := by rw [← e5]; exact List.mem_map_of_mem hx
    unfold seg at this
    simp only [List.mem_map] at this
    obtain ⟨k, _, hk⟩ := this
    rw [← kq_mk R hn, ← hk]; exact h0 _)
  have hl : W.length = m := by have := congrArg List.length e5; simpa using this
  have hWne : W ≠ [] := by intro h; rw [h] at hl; simp at hl; omega
  have huv : u ≠ v := by
    rintro rfl
    rw [RR_self] at e1
    have := congrArg List.length e1
    rw [e4] at this; simp only [List.length_append, List.length_map, List.length_nil] at this
    exact hWne (List.length_eq_zero_iff.mp (by omega))
  have e7 : RR R hn u v = A' ++ W.map NE.old ++ B' := by rw [e1, e4, List.append_assoc]
  obtain ⟨M, m1, m2⟩ := old_part R hn ht huv hWne e7
  obtain ⟨x, hx⟩ := m1.1 true true
  exact ⟨A', B', W, e7, e2, e6, e5, (Cn.of_pl R (en_ok u true) (en_ok v true) (adm_en huv _ _) M x hx).sub m2, huv, M, m1, m2⟩

/-- A list on a path between points. -/
theorem pl_infix {a b : G} {l : List S.E} (hl : l ≠ []) {c : ℤ} (h : Pl (T (S := S) (.pt a) (.pt b)) l c) : l <:+: S.path a b := by
  have pos : 0 < l.length := List.length_pos_iff.mpr hl
  have h' : ∀ i : ℕ, i < l.length → gz (S.path a b) (c + i) = l[i]? := fun i hi => by rw [← T_pt]; exact h i hi
  have b0 := h' 0 pos
  rw [List.getElem?_eq_getElem pos] at b0
  have b1 := gz_lt _ b0
  have e0 := h' (l.length - 1) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at e0
  have b2 := gz_lt _ e0
  have : l = ((S.path a b).drop c.toNat).take l.length := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < l.length
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop, ← h' i hi, gz_nn _ (by omega)]; congr 1; omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  have e : S.path a b = (S.path a b).take c.toNat ++ ((S.path a b).drop c.toNat).take l.length ++ (S.path a b).drop (c.toNat + l.length) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [← this] at e
  exact ⟨_, _, e.symm⟩

theorem seg_Cn {Y : ℤ → S.E} (h : ∀ i, S.src (Y (i + 1)) = S.src (S.inv (Y i))) (c : ℤ) (m : ℕ) : Cn (seg Y c m) := by
  induction m generalizing c with
  | zero => trivial
  | succ m ih =>
    have e : seg Y c (m + 1) = Y c :: seg Y (c + 1) m := by
      unfold seg; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · congr 1; simp
      · apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; push_cast; ring
    rw [e]
    cases m with
    | zero => trivial
    | succ m =>
      have := ih (c + 1)
      have e' : seg Y (c + 1) (m + 1) = Y (c + 1) :: seg Y (c + 1 + 1) m := by
        unfold seg; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · congr 1; simp
        · apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; push_cast; ring
      rw [e'] at this ⊢
      exact ⟨h c, this⟩

/-- A run of `ℓ` places puts readings far apart. -/
theorem far_of_run (R : Rules S n) (hn : 239 < n) {u v : OO S} {f : ℤ → S.E} (hf : Cur S f) {X : Ln S} (hX : SL (rp X) f)
    (hu : u ≠ .inr X) (hv : v ≠ .inr X) (huv : u ≠ v) {x c K : ℤ} (hK : 7 ≤ K)
    (h : ∀ q, x ≤ q → q < x + K * per f → T (toO u) (toO v) q = some (f (q + c))) :
    4 * K - 136 ≤ (rot R hn).d (.inr X) u v := by
  have hp := hf.1.pos
  have hKr : 7 * (per f : ℤ) ≤ K * per f := mul_le_mul_of_nonneg_right hK (by omega)
  have ho : ∀ w : OO S, w ≠ .inr X → Off f (toO w) := by
    intro w hw
    have h1 := off_ne hw
    obtain ⟨k, rfl | rfl⟩ := hX
    · exact ⟨(adm_shf h1.1.symm k).symm, by rw [rvl_shf]; exact (adm_shf h1.2.symm _).symm⟩
    · have h1 := h1.rvl
      exact ⟨(adm_shf h1.1.symm k).symm, by rw [rvl_shf]; exact (adm_shf h1.2.symm _).symm⟩
  have a := adm_toO huv
  have r := run_sub R hf.1 (toO_ok u) (toO_ok v) a (ho u hu) (ho v hv) (x := x) (y := x + K * per f) (c := c) (by omega) h
  have v1 := vv_near R hf (toO_ck u) (ho u hu)
  have v2 := vv_near R hf (toO_ck v) (ho v hv)
  have hv0 : (4 * K - 132) * per f ≤ vv f (toO v) - vv f (toO u) := by
    have : (4 * K - 132) * (per f : ℤ) = 4 * (K * per f) - 132 * per f := by ring
    rw [this]; omega
  -- the readings are taken on the chosen parametrization
  have hd : (vv (rp X) (toO v) - vv (rp X) (toO u)).natAbs = (vv f (toO v) - vv f (toO u)).natAbs := by
    have key : ∀ (g : ℤ → S.E) (k : ℤ), Cur S g → (∀ w : OO S, w ≠ .inr X → Off g (toO w)) → ∀ w : OO S, w ≠ .inr X →
        vv (shf g k) (toO w) = vv g (toO w) - 4 * k := by
      intro g k hg hog w hw
      have := vv_mv R hg (toO_ck w) (hog w hw) 1 k
      have e1 : mv 1 k g = shf g k := one_smul G _
      have e2 : ∀ z : Obj S, sm 1 z = z := fun z => by
        cases z with
        | pt a => exact congrArg _ (one_mul a)
        | nd f => exact congrArg _ (one_smul G f)
      rw [e1, e2] at this; exact this
    obtain ⟨k, h | h⟩ := hX
    · rw [h, key _ k (rp_cur X) (fun w hw => off_ne hw) u hu, key _ k (rp_cur X) (fun w hw => off_ne hw) v hv]; congr 1; ring
    · rw [h, key _ k (rp_cur X).rvl (fun w hw => (off_ne hw).rvl) u hu, key _ k (rp_cur X).rvl (fun w hw => (off_ne hw).rvl) v hv, vv_rvl R (rp_cur X) (toO_ck u) (off_ne hu), vv_rvl R (rp_cur X) (toO_ck v) (off_ne hv)]; omega
  have hpX : per f = per (rp X) := per_SL hX
  have e : (rot R hn).d (.inr X) u v = (rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X))).natAbs := rfl
  rw [e]
  have n1 := rn_near (2 * (vv (rp X) (toO u) - (origins S).choose X)) (rp_cur X).1.pos
  have n2 := rn_near (2 * (vv (rp X) (toO v) - (origins S).choose X)) (rp_cur X).1.pos
  rw [hpX] at hv0 hp
  change (2 * (_ * rq _ _) - _).natAbs ≤ _ at n1 n2
  set α := rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X))
  set β := rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X))
  set r := per (rp X)
  by_contra hc
  have h1 : (r : ℤ) * (α - β).natAbs ≤ r * (4 * K - 137) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 : (r : ℤ) * (α - β).natAbs = (r * α - r * β).natAbs := by
    rw [← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]; push_cast; rfl
  have h3 : (r : ℤ) * (4 * K - 137) = (4 * K - 132) * r - 5 * r := by ring
  omega

end EB
