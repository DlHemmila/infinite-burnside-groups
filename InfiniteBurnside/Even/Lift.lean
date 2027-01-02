import InfiniteBurnside.Even.NewSys
import InfiniteBurnside.Even.Free

/-! Old pieces of the new paths, and their lifts. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

theorem point_L (a : G) : ¬ (rot R hn).L (.inl a) := by rintro ⟨X, h⟩; cases h

/-- The kernel acts freely on the old vertices. -/
theorem free_V {δ : G} (h : δ ∈ KD R hn) {v : S.V} (hv : δ • v = v) : δ = 1 := by
  have hf : Finite (MulAction.stabilizer G v) := S.stab v
  have h1 : IsOfFinOrder (⟨δ, hv⟩ : MulAction.stabilizer G v) := isOfFinOrder_of_finite _
  obtain ⟨m, hm, h2⟩ := isOfFinOrder_iff_pow_eq_one.mp h1
  refine (rot R hn).D_tf (point_L R hn 1) h hm ?_
  have := congrArg Subtype.val h2; simpa using this

/-- Consecutive edges share a vertex. -/
def Cn : List S.E → Prop
  | [] => True
  | [_] => True
  | e :: e' :: l => S.src e' = S.src (S.inv e) ∧ Cn (e' :: l)

theorem Cn.of_pl (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a : Adm u v) : ∀ (l : List S.E) (c : ℤ), Pl (T u v) l c → Cn l := by
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons e l ih =>
    intro c h
    cases l with
    | nil => trivial
    | cons e' l =>
      obtain ⟨h1, h2⟩ := Pl.cons.mp h
      exact ⟨T_step R hu hv a h1 (Pl.cons.mp h2).1, ih _ h2⟩

theorem Cn.sub {l l' : List S.E} (h : Cn l) (h' : l' <:+: l) : Cn l' := by
  obtain ⟨U, V, rfl⟩ := h'
  have h1 : ∀ U : List S.E, Cn (U ++ (l' ++ V)) → Cn (l' ++ V) := by
    intro U
    induction U with
    | nil => exact id
    | cons e U ih =>
      intro h
      refine ih ?_
      show Cn (U ++ (l' ++ V))
      cases h2 : U ++ (l' ++ V) with
      | nil => trivial
      | cons e' l =>
        have h : Cn (e :: (U ++ (l' ++ V))) := h
        rw [h2] at h; exact h.2
  have h2 : ∀ l' : List S.E, Cn (l' ++ V) → Cn l' := by
    intro l'
    induction l' with
    | nil => intro _; trivial
    | cons e l ih =>
      intro h
      cases l with
      | nil => trivial
      | cons e' l => exact ⟨h.1, ih h.2⟩
  exact h2 _ (h1 U (by rwa [List.append_assoc] at h))

/-- Two lifts of a path without ties differ by an element of the kernel. -/
theorem lift_old : ∀ (l l' : List S.E), l ≠ [] → Cn l → Cn l' →
    (l.map NE.old).map (Orb.mk (KD R hn)) = (l'.map NE.old).map (Orb.mk (KD R hn)) → ∃ δ ∈ KD R hn, l' = l.map (fun e => δ • e) := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons e l ih =>
    intro l' _ c1 c2 h
    cases l' with
    | nil => simp at h
    | cons e' l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨δ, d1, d2⟩ := (Orb.eq _).mp h.1
      have d2 : δ • e = e' := NE.old.inj d2
      cases l with
      | nil =>
        cases l' with
        | nil => exact ⟨δ, d1, by rw [← d2]; rfl⟩
        | cons _ _ => simp at h
      | cons e₁ l =>
        cases l' with
        | nil => simp at h
        | cons e₁' l' =>
          obtain ⟨δ', d1', d2'⟩ := ih (e₁' :: l') (by simp) c1.2 c2.2 h.2
          have d3 : e₁' = δ' • e₁ := by simpa using congrArg List.head? d2'
          have : δ⁻¹ * δ' = 1 := by
            refine free_V R hn (Subgroup.mul_mem _ (Subgroup.inv_mem _ d1) d1') (v := S.src e₁) ?_
            rw [mul_smul, ← S.smul_src, ← d3, c2.1, ← d2, ← S.smul_inv, S.smul_src, inv_smul_smul, ← c1.1]
          have : δ' = δ := by rw [inv_mul_eq_one] at this; exact this.symm
          subst this
          exact ⟨δ', d1, by rw [d2', ← d2]; rfl⟩

/-! Kinds of edges -/
def kd : NE S → ℕ
  | .old _ => 0
  | .ent _ _ _ => 1
  | .lea _ _ _ => 2
  | .cor _ _ _ _ => 3
  | .crs _ _ _ => 4
theorem kd_smul (g : G) (e : NE S) : kd (g • e) = kd e := by cases e <;> rfl
def kq : Orb (KD R hn) (NE S) → ℕ := Quotient.lift kd (by rintro x _ ⟨δ, _, rfl⟩; exact (kd_smul δ x).symm)
theorem kq_mk (e : NE S) : kq R hn (Orb.mk _ e) = kd e := rfl
theorem kq_smul (g : QQ R hn) (e : Orb (KD R hn) (NE S)) : kq R hn (g • e) = kq R hn e := by
  obtain ⟨g⟩ := g
  exact Orb.ind _ (p := fun e => kq R hn ((g : QQ R hn) • e) = kq R hn e) (fun x => kd_smul g x) e

/-- Two special edges of the same kind are separated by a tie. -/
def Sep (l : List (NE S)) : Prop := ∀ (i j : ℕ) (x y : NE S), i < j → l[i]? = some x → l[j]? = some y → kd x = kd y → kd x ≠ 0 → kd x ≠ 4 →
  ∃ k z, i < k ∧ k < j ∧ l[k]? = some z ∧ kd z = 4

theorem Sep.join {l l' : List (NE S)} {x : NE S} (h : Sep l) (h' : Sep l') (hx : kd x = 4) : Sep (l ++ x :: l') := by
  have get : ∀ k, (l ++ x :: l')[k]? = if k < l.length then l[k]? else if k = l.length then some x else l'[k - l.length - 1]? := by
    intro k
    by_cases c1 : k < l.length
    · rw [if_pos c1, List.getElem?_append_left c1]
    · rw [if_neg c1, List.getElem?_append_right (by omega)]
      by_cases c2 : k = l.length
      · rw [if_pos c2, c2, Nat.sub_self]; rfl
      · rw [if_neg c2, show k - l.length = (k - l.length - 1) + 1 by omega, List.getElem?_cons_succ]
        congr 1
  intro i j a b hij hi hj h1 h2 h3
  rw [get] at hi hj
  by_cases c1 : j < l.length
  · rw [if_pos (by omega)] at hi; rw [if_pos c1] at hj
    obtain ⟨k, z, k1, k2, k3, k4⟩ := h i j a b hij hi hj h1 h2 h3
    exact ⟨k, z, k1, k2, by rw [get, if_pos (by omega)]; exact k3, k4⟩
  by_cases c2 : j = l.length
  · rw [if_neg c1, if_pos c2, Option.some.injEq] at hj; subst hj; omega
  rw [if_neg c1, if_neg c2] at hj
  by_cases c3 : i < l.length
  · exact ⟨l.length, x, c3, by omega, by rw [get, if_neg (by omega), if_pos rfl], hx⟩
  by_cases c4 : i = l.length
  · rw [if_neg c3, if_pos c4, Option.some.injEq] at hi; subst hi; omega
  rw [if_neg c3, if_neg c4] at hi
  obtain ⟨k, z, k1, k2, k3, k4⟩ := h' _ _ a b (by omega) hi hj h1 h2 h3
  refine ⟨k + l.length + 1, z, by omega, by omega, ?_, k4⟩
  rw [get, if_neg (by omega), if_neg (by omega), show k + l.length + 1 - l.length - 1 = k by omega]; exact k3

theorem lft_kd (u : OO S) (A : Set (OO S)) (l : List S.E) : (lft u A l).length ≤ 1 ∧ ∀ x ∈ lft u A l, kd x = 2 := by
  cases u with
  | inl a => exact ⟨by simp [lft], by simp [lft]⟩
  | inr X => unfold lft; cases l.head? <;> simp [kd]
theorem rgt_kd (u : OO S) (A : Set (OO S)) (l : List S.E) : (rgt u A l).length ≤ 1 ∧ ∀ x ∈ rgt u A l, kd x = 1 := by
  cases u with
  | inl a => exact ⟨by simp [rgt], by simp [rgt]⟩
  | inr X => unfold rgt; cases l.getLast? <;> simp [kd]

theorem jt_sep (Rt : Rot G (OO S) (2 * n)) (u v : OO S) : Sep (jt Rt u v) := by
  unfold jt
  split
  · intro i j x y _ hi; simp at hi
  split
  · rename_i h
    unfold mid
    set l := h.choose
    obtain ⟨a1, a2⟩ := lft_kd u (Rt.cp u v) l
    obtain ⟨b1, b2⟩ := rgt_kd v (Rt.cp v u) l
    intro i j x y hij hi hj h1 h2 h3
    exfalso
    -- the kind tells the part
    have part : ∀ k z, (lft u (Rt.cp u v) l ++ l.map NE.old ++ rgt v (Rt.cp v u) l)[k]? = some z → kd z ≠ 0 →
        (k = 0 ∧ kd z = 2) ∨ (k = (lft u (Rt.cp u v) l ++ l.map NE.old).length ∧ kd z = 1) := by
      intro k z hz h0
      by_cases c1 : k < (lft u (Rt.cp u v) l ++ l.map NE.old).length
      · rw [List.getElem?_append_left c1] at hz
        by_cases c2 : k < (lft u (Rt.cp u v) l).length
        · rw [List.getElem?_append_left c2] at hz
          exact Or.inl ⟨by omega, a2 z (List.mem_of_getElem? hz)⟩
        · rw [List.getElem?_append_right (by omega)] at hz
          have := List.mem_of_getElem? hz
          simp only [List.mem_map] at this
          obtain ⟨e, _, rfl⟩ := this
          exact absurd rfl h0
      · rw [List.getElem?_append_right (by omega)] at hz
        have h4 : k - (lft u (Rt.cp u v) l ++ l.map NE.old).length < (rgt v (Rt.cp v u) l).length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; cases hz
        exact Or.inr ⟨by omega, b2 z (List.mem_of_getElem? hz)⟩
    rcases part i x hi h2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases part j y hj (by omega) with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega
  · intro i j x y hij hi hj
    have : j < 1 := by
      by_contra hc; rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    omega

theorem jt_nocrs (Rt : Rot G (OO S) (2 * n)) (u v : OO S) : ∀ x ∈ jt Rt u v, kd x ≠ 4 := by
  unfold jt
  split
  · simp
  split
  · rename_i h
    intro x hx
    unfold mid at hx
    rcases List.mem_append.mp hx with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · rw [(lft_kd _ _ _).2 x h2]; omega
      · simp only [List.mem_map] at h2; obtain ⟨e, _, rfl⟩ := h2; simp [kd]
    · rw [(rgt_kd _ _ _).2 x h1]; omega
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp [kd]

theorem tie_halves {u v X : OO S} (ht : (rot R hn).Tight u v) (hX : (rot R hn).Tie u v X) :
    (rot R hn).Tight u X ∧ (rot R hn).Tight X v := by
  have hN := (rot R hn).hN
  exact ((rot R hn).glue_tight hX.1 hX.2.1.symm hX.2.2.1.symm (by rw [hX.2.2.2]; omega) (le_of_eq hX.2.2.2)).mp ht

theorem crO_kd {X : OO S} (hX : (rot R hn).L X) (A B : Set (OO S)) : kd (crO X A B) = 4 := by
  obtain ⟨Y, rfl⟩ := hX; rfl

theorem RR_sep {u v : OO S} (ht : (rot R hn).Tight u v) : Sep (RR R hn u v) := by
  induction hm : (rot R hn).tc u v using Nat.strong_induction_on generalizing u v with
  | _ m ih =>
  by_cases h : ∃ X, (rot R hn).Tie u v X
  · obtain ⟨X, hX⟩ := h
    have t1 := tie_halves R hn ht hX
    have tl := (rot R hn).tc_lt hX
    rw [RR_split R hn ht hX]
    exact (ih _ (by rw [← hm]; exact tl.1) t1.1 rfl).join (ih _ (by rw [← hm]; exact tl.2) t1.2 rfl) (crO_kd R hn hX.1 _ _)
  · push_neg at h
    rw [RR_none R hn h]; exact jt_sep _ _ _

/-- A list without the letter `x` lies on one side of it. -/
theorem split_mid {α : Type} {P : α → Prop} {A W B L₁ L₂ : List α} {x : α} (h : A ++ W ++ B = L₁ ++ x :: L₂)
    (hW : ∀ y ∈ W, P y) (hx : ¬ P x) :
    (∃ B₁, L₁ = A ++ W ++ B₁ ∧ B = B₁ ++ x :: L₂) ∨ (∃ A₁, L₂ = A₁ ++ W ++ B ∧ A = L₁ ++ x :: A₁) := by
  rcases List.append_eq_append_iff.mp h with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
  · exact Or.inl ⟨l, h1, h2⟩
  · cases l with
    | nil => exact Or.inl ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons y l =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h2⟩ := h2
      rcases List.append_eq_append_iff.mp h1 with ⟨l', h3, h4⟩ | ⟨l', h3, h4⟩
      · exfalso
        exact hx (hW x (by rw [h4]; simp))
      · cases l' with
        | nil =>
          exfalso
          exact hx (hW x (by simp only [List.nil_append] at h4; rw [← h4]; simp))
        | cons z l' =>
          simp only [List.cons_append, List.cons.injEq] at h4
          obtain ⟨rfl, h4⟩ := h4
          exact Or.inr ⟨l', by rw [h2, h4], h3⟩

/-- A nonempty piece with letters of one kind lies in the part that has all of them. -/
theorem mid_in {α : Type} {P : α → Prop} {U W V L₁ l L₃ : List α} (h : U ++ W ++ V = L₁ ++ l ++ L₃) (hW : ∀ y ∈ W, P y)
    (h1 : ∀ y ∈ L₁, ¬ P y) (h3 : ∀ y ∈ L₃, ¬ P y) (hne : W ≠ []) : W <:+: l := by
  have s1 : ∃ U', U' ++ W ++ V = l ++ L₃ := by
    rw [List.append_assoc, List.append_assoc] at h
    rcases List.append_eq_append_iff.mp h with ⟨k, a1, a2⟩ | ⟨k, a1, a2⟩
    · cases k with
      | nil => exact ⟨[], by simpa using a2⟩
      | cons y k =>
        cases W with
        | nil => exact absurd rfl hne
        | cons w W =>
          simp only [List.cons_append, List.cons.injEq] at a2
          exact absurd (hW w (by simp)) (h1 w (by rw [a1, a2.1]; simp))
    · exact ⟨k, by rw [List.append_assoc]; exact a2.symm⟩
  obtain ⟨U', s1⟩ := s1
  rcases List.append_eq_append_iff.mp s1 with ⟨k, a1, _⟩ | ⟨k, a1, a2⟩
  · exact ⟨U', k, a1.symm⟩
  · rcases List.eq_nil_or_concat k with rfl | ⟨k', y, rfl⟩
    · exact ⟨U', [], by simpa using a1⟩
    · rcases List.eq_nil_or_concat W with rfl | ⟨W', w, rfl⟩
      · exact absurd rfl hne
      · rw [List.concat_eq_append, List.concat_eq_append, ← List.append_assoc, ← List.append_assoc] at a1
        have := (List.append_inj' a1 rfl).2
        simp only [List.cons.injEq, and_true] at this
        subst this
        exact absurd (hW w (by simp)) (h3 w (by rw [a2]; simp))

theorem en_toO (u : OO S) (ε : Bool) : en u ε = toO u ∨ ∃ X, u = .inr X ∧ en u ε = .nd (rvl (rp X)) := by
  cases u with
  | inl a => exact Or.inl rfl
  | inr X => cases ε; exact Or.inr ⟨X, rfl, rfl⟩; exact Or.inl rfl

theorem off_en {X : Ln S} {u : OO S} (h : u ≠ .inr X) (ε : Bool) : Off (rp X) (en u ε) := by
  rcases en_toO u ε with h1 | ⟨Y, rfl, h1⟩
  · rw [h1]; exact off_ne h
  · rw [h1]; exact off_nd (fun h' => rp_ne (S := S) (X := X) (Y := Y) (fun e => h (by rw [e])) h'.rvl_right)

theorem vv_en (R : Rules S n) {X : Ln S} {u : OO S} (h : u ≠ .inr X) (ε : Bool) : vv (rp X) (en u ε) = vv (rp X) (toO u) := by
  rcases en_toO u ε with h1 | ⟨Y, rfl, h1⟩
  · rw [h1]
  · rw [h1]; exact vv_SL R (rp_cur X) (rp_cur Y) (rp_cur Y).rvl (rp_ne (fun e => h (by rw [e]))) (SL.rvl _)

theorem en_ck (u : OO S) (ε : Bool) : (en u ε).ck := by
  cases u with
  | inl a => trivial
  | inr X => cases ε; exact (rp_cur X).rvl; exact rp_cur X

/-- A line with far readings has a run on all paths between the ends. The direction is the same for all of them. -/
theorem runs (R : Rules S n) (hn : 239 < n) {u v : OO S} {X : Ln S} (hu : u ≠ .inr X) (hv : v ≠ .inr X) (huv : u ≠ v)
    (h : 239 < (rot R hn).d (.inr X) u v) : ∃ f, Cur S f ∧ (f = rp X ∨ f = rvl (rp X)) ∧ ∀ ε η, 36 * (per f : ℤ) ≤ Lv f (en v η) - Rv f (en u ε) ∧
      ∃ c, (∀ q, Rv f (en u ε) ≤ q + c → q + c < Lv f (en v η) → TT u v ε η q = some (f (q + c))) ∧
      (∀ q, q + c < Lv f (en v η) → TT u v ε η q = T (en u ε) (.nd f) q) ∧
      (∀ q, Rv f (en u ε) ≤ q + c → TT u v ε η q = pth f (en v η) (q + c)) := by
  have hX := rp_cur X
  have hp := hX.1.pos
  have main : ∀ f, Cur S f → (∀ w : OO S, w ≠ .inr X → ∀ ε, Off f (en w ε)) →
      (∀ ε η, 238 * (per f : ℤ) < vv f (en v η) - vv f (en u ε)) → ∀ ε η, 36 * (per f : ℤ) ≤ Lv f (en v η) - Rv f (en u ε) ∧
      ∃ c, (∀ q, Rv f (en u ε) ≤ q + c → q + c < Lv f (en v η) → TT u v ε η q = some (f (q + c))) ∧
      (∀ q, q + c < Lv f (en v η) → TT u v ε η q = T (en u ε) (.nd f) q) ∧
      (∀ q, Rv f (en u ε) ≤ q + c → TT u v ε η q = pth f (en v η) (q + c)) := by
    intro f hf ho h1 ε η
    have hp := hf.1.pos
    have h2 := far_run R hf (en_ck u ε) (en_ck v η) (ho u hu ε) (ho v hv η) (h1 ε η)
    exact ⟨by omega, run_of R hf.1 (en_ok u ε) (en_ok v η) (adm_en huv ε η) (ho u hu ε) (ho v hv η) (by omega)⟩
  have e : (rot R hn).d (.inr X) u v = (rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X))).natAbs := rfl
  rw [e] at h
  rcases (by omega : 240 ≤ rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) ∨
    240 ≤ rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X))) with h1 | h1
  · have h2 := rq_far hp h1
    exact ⟨rp X, hX, Or.inl rfl, main _ hX (fun w hw ε => off_en hw ε) (fun ε η => by rw [vv_en R hu, vv_en R hv]; omega)⟩
  · have h2 := rq_far hp h1
    exact ⟨rvl (rp X), hX.rvl, Or.inr rfl, main _ hX.rvl (fun w hw ε => (off_en hw ε).rvl)
      (fun ε η => by rw [vv_rvl R hX (en_ck v η) (off_en hv η), vv_rvl R hX (en_ck u ε) (off_en hu ε), per_rvl, vv_en R hu, vv_en R hv]; omega)⟩

/-- Common parts before a line with far readings are common parts for the whole pair. -/
theorem Gd.ext (R : Rules S n) (hn : 239 < n) {u v : OO S} {X : Ln S} (hu : u ≠ .inr X) (hv : v ≠ .inr X) (huv : u ≠ v)
    (h : 239 < (rot R hn).d (.inr X) u v) {M : List S.E} (hM : Gd u (.inr X) M) : Gd u v M := by
  obtain ⟨f, hf, hfX, hr⟩ := runs R hn hu hv huv h
  refine ⟨fun ε η => ?_, hM.2⟩
  obtain ⟨r1, c, r2, r3, _⟩ := hr ε η
  have hp := hf.1.pos
  -- the ends of X are those of f
  have ends : (∃ c, Pl (T (en u ε) (.nd f)) M c) ∧ ∃ c, Pl (T (en u ε) (.nd (rvl f))) M c := by
    rcases hfX with rfl | rfl
    · exact ⟨hM.1 ε true, hM.1 ε false⟩
    · exact ⟨hM.1 ε false, by rw [rvl_rvl]; exact hM.1 ε true⟩
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := ends
  have of : Off f (en u ε) := by
    rcases hfX with rfl | rfl
    · exact off_en hu ε
    · exact (off_en hu ε).rvl
  obtain ⟨B, hB, U, V, rfl⟩ := hM.2
  have s := blk_start R (en_ok u ε) (v := .nd f) (v' := .nd (rvl f)) hf.1 hf.1.rvl of.1.symm of.2.symm hB
    (Pl.app.mp (Pl.app.mp h1).1).2 (Pl.app.mp (Pl.app.mp h2).1).2
  have e : c₂ = c₁ := by omega
  subst e
  have b := bf_spec R (en_ok u ε) hf.1 of
  have hbl : c₂ + (U ++ B ++ V).length ≤ bf (en u ε) f := by
    by_contra hc
    refine b.2 ?_
    by_cases c1 : bf (en u ε) f < c₂ + U.length + B.length
    · exact (s.2 _ c1).symm
    · rw [← sub_add_cancel (bf (en u ε) f) c₂]
      have i1 := h1 (bf (en u ε) f - c₂).toNat (by omega)
      have i2 := h2 (bf (en u ε) f - c₂).toNat (by omega)
      rw [show c₂ + ((bf (en u ε) f - c₂).toNat : ℤ) = bf (en u ε) f - c₂ + c₂ by omega] at i1 i2
      rw [i1, i2]
  have aa := after_a R (en_ok u ε) hf.1 of (x := Rv f (en u ε) - c) (c := c) b (m := 7 * per f) le_rfl (fun q h3 h4 => by
    push_cast at h4
    rw [← r3 q (by omega)]; exact r2 q (by omega) (by omega))
  push_cast at aa
  refine ⟨c₂, ?_⟩
  have := h1.congr (k := 0) (t' := TT u v ε η) (fun q h3 h4 => by rw [add_zero]; exact r3 q (by omega))
  rwa [add_zero] at this

theorem Gd.ext' (R : Rules S n) (hn : 239 < n) {u v : OO S} {X : Ln S} (hu : u ≠ .inr X) (hv : v ≠ .inr X) (huv : u ≠ v)
    (h : 239 < (rot R hn).d (.inr X) u v) {M : List S.E} (hM : Gd (.inr X) v M) : Gd u v M := by
  have h1 := hM.rl R (Ne.symm hv)
  have h2 := Gd.ext R hn hv hu (Ne.symm huv) (by rwa [Rot.d_comm]) h1
  have h3 := h2.rl R (Ne.symm huv)
  rwa [rl_rl] at h3

/-- Every old piece of the new path lies in a common part of the paths between the ends. -/
theorem old_part {u v : OO S} (ht : (rot R hn).Tight u v) (huv : u ≠ v) {A B : List (NE S)} {W : List S.E} (hW : W ≠ [])
    (h : RR R hn u v = A ++ W.map NE.old ++ B) : ∃ M, Gd u v M ∧ W <:+: M := by
  have hN := (rot R hn).hN
  have ho : ∀ y ∈ W.map NE.old, kd (S := S) y = 0 := by
    intro y hy; simp only [List.mem_map] at hy; obtain ⟨e, _, rfl⟩ := hy; rfl
  induction hm : (rot R hn).tc u v using Nat.strong_induction_on generalizing u v A B with
  | _ m ih =>
  by_cases h1 : ∃ X, (rot R hn).Tie u v X
  · obtain ⟨X, hX⟩ := h1
    have t1 := tie_halves R hn ht hX
    have tl := (rot R hn).tc_lt hX
    have big : 239 < (rot R hn).d X u v := by rw [hX.2.2.2]; omega
    rw [RR_split R hn ht hX] at h
    obtain ⟨Y, rfl⟩ := hX.1
    rcases split_mid (P := fun y => kd y = 0) h.symm ho (by show kd (crO _ _ _) ≠ 0; rw [crO_kd R hn hX.1]; omega) with ⟨B₁, h2, _⟩ | ⟨A₁, h2, _⟩
    · obtain ⟨M, m1, m2⟩ := ih _ (by rw [← hm]; exact tl.1) t1.1 hX.2.1.symm h2 rfl
      exact ⟨M, Gd.ext R hn hX.2.1.symm hX.2.2.1.symm huv big m1, m2⟩
    · obtain ⟨M, m1, m2⟩ := ih _ (by rw [← hm]; exact tl.2) t1.2 hX.2.2.1 h2 rfl
      exact ⟨M, Gd.ext' R hn hX.2.1.symm hX.2.2.1.symm huv big m1, m2⟩
  · push_neg at h1
    rw [RR_none R hn h1] at h
    by_cases h2 : ∃ l, Mx u v l
    · obtain ⟨l, h2⟩ := h2
      refine ⟨l, h2.1, ?_⟩
      rw [jt_mx _ R huv h2] at h
      unfold mid at h
      have h5 : W.map NE.old <:+: l.map NE.old := mid_in (P := fun y => kd y = 0) h.symm ho
        (fun x hx => by show ¬ kd x = 0; rw [(lft_kd _ _ _).2 x hx]; omega) (fun x hx => by show ¬ kd x = 0; rw [(rgt_kd _ _ _).2 x hx]; omega) (by simpa using hW)
      obtain ⟨U', V', h6⟩ := h5
      have inj : Function.Injective (NE.old (S := S)) := fun a b h => NE.old.inj h
      have e : l = l.take U'.length ++ W ++ l.drop (U'.length + W.length) := by
        apply List.map_injective_iff.mpr inj
        rw [List.map_append, List.map_append, List.map_take, List.map_drop, ← h6]
        rw [List.append_assoc U', List.take_left, ← List.append_assoc, show U'.length + W.length = (U' ++ W.map NE.old).length by simp, List.drop_left]
      exact ⟨_, _, e.symm⟩
    · exfalso
      rw [jt_cor _ huv h2] at h
      have hl := congrArg List.length h
      have pos : 0 < W.length := List.length_pos_iff.mpr hW
      simp only [List.length_append, List.length_map, List.length_singleton] at hl
      have hA : A = [] := List.length_eq_zero_iff.mp (by omega)
      have hB : B = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hA, hB, List.nil_append, List.append_nil] at h
      have := ho (.cor u v ((rot R hn).cp u v) ((rot R hn).cp v u)) (by rw [← h]; simp)
      simp [kd] at this

/-- The two ways to leave a tie agree. -/
theorem ends_of {X : Ln S} {f : ℤ → S.E} (h : f = rp X ∨ f = rvl (rp X)) :
    (∃ ε, en (.inr X : OO S) ε = .nd f) ∧ ∃ ε, en (.inr X : OO S) ε = .nd (rvl f) := by
  rcases h with rfl | rfl
  · exact ⟨⟨true, rfl⟩, false, rfl⟩
  · exact ⟨⟨false, rfl⟩, true, by rw [rvl_rvl]; rfl⟩

theorem off_f {X : Ln S} {f : ℤ → S.E} {z : OO S} (h : f = rp X ∨ f = rvl (rp X)) (hz : z ≠ .inr X) (ε : Bool) : Off f (en z ε) := by
  rcases h with rfl | rfl
  · exact off_en hz ε
  · exact (off_en hz ε).rvl

/-- Half a turn gives a run of 96 laps. -/
theorem runs_half (R : Rules S n) (hn : 239 < n) {u v : OO S} {X : Ln S} (hu : u ≠ .inr X) (hv : v ≠ .inr X) (huv : u ≠ v)
    (h : 2 * n ≤ (rot R hn).d (.inr X) u v) (ε η : Bool) : ∃ f, Cur S f ∧ (f = rp X ∨ f = rvl (rp X)) ∧
      96 * (per f : ℤ) ≤ Lv f (en v η) - Rv f (en u ε) ∧
      ∃ c, ∀ q, Rv f (en u ε) ≤ q + c → q + c < Lv f (en v η) → TT u v ε η q = some (f (q + c)) := by
  obtain ⟨f, hf, hfX, hr⟩ := runs R hn hu hv huv (by omega)
  obtain ⟨r1, c, r2, _⟩ := hr ε η
  refine ⟨f, hf, hfX, ?_, c, r2⟩
  have hX := rp_cur X
  have pX := hX.1.pos
  have ou := off_f hfX hu ε
  have ov := off_f hfX hv η
  have v1 := vv_near R hf (en_ck u ε) ou
  have v2 := vv_near R hf (en_ck v η) ov
  have e : (rot R hn).d (.inr X) u v = (rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X))).natAbs := rfl
  rw [e] at h
  have far : 478 * (per f : ℤ) < vv f (en v η) - vv f (en u ε) ∨ 478 * (per f : ℤ) < vv f (en u ε) - vv f (en v η) := by
    have pf : per f = per (rp X) := by rcases hfX with rfl | rfl; rfl; exact per_rvl _
    have key : 478 * (per (rp X) : ℤ) < vv (rp X) (en v η) - vv (rp X) (en u ε) ∨ 478 * (per (rp X) : ℤ) < vv (rp X) (en u ε) - vv (rp X) (en v η) := by
      rw [vv_en R hu, vv_en R hv]
      rcases (by omega : 480 ≤ rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) ∨
        480 ≤ rq (vv (rp X) (toO u) - (origins S).choose X) (per (rp X)) - rq (vv (rp X) (toO v) - (origins S).choose X) (per (rp X))) with h1 | h1
      · have := rq_far pX h1; omega
      · have := rq_far pX h1; omega
    rw [pf]
    rcases hfX with rfl | rfl
    · exact key
    · rw [vv_rvl R hX (en_ck u ε) (off_en hu ε), vv_rvl R hX (en_ck v η) (off_en hv η)]; omega
  have pf := hf.1.pos
  omega

end EB
