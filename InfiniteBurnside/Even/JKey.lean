import InfiniteBurnside.Even.Joint

/-! Common parts: what depends on one side only, reversal, and the action of the group. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

theorem Gd.sub {u v : OO S} {l l' : List S.E} (h : Gd u v l) (hl : l' <:+: l) (hb : HB S l') : Gd u v l' := by
  obtain ⟨U, V, rfl⟩ := hl
  refine ⟨fun ε η => ?_, hb⟩
  obtain ⟨c, hc⟩ := h.1 ε η
  exact ⟨_, (Pl.app.mp (Pl.app.mp hc).1).2⟩

theorem Gd.move_left (R : Rules S n) {u v v' : OO S} (huv : u ≠ v) (huv' : u ≠ v') {C B : List S.E} (hB : Blk S B)
    (h : Gd u v (C ++ B)) (h' : Gd u v' B) : Gd u v' (C ++ B) := by
  refine ⟨fun ε η => ?_, h.2⟩
  obtain ⟨c, hc⟩ := h.1 ε true
  obtain ⟨c', hc'⟩ := h'.1 ε η
  have s := blk_start R (en_ok u ε) (en_ok v true) (en_ok v' η) (adm_en huv _ _) (adm_en huv' _ _) hB (Pl.app.mp hc).2 hc'
  refine ⟨c, ?_⟩
  have := hc.congr (k := 0) (t' := TT u v' ε η) (fun q _ h2 => by
    rw [add_zero]; exact s.2 q (by simp only [List.length_append, Nat.cast_add] at h2; omega))
  rwa [add_zero] at this

/-- The part of a maximal common part before a block contains every other common part before this block. -/
theorem Mx.suffix (R : Rules S n) {u v : OO S} (huv : u ≠ v) {C C₁ B D : List S.E} (hB : Blk S B)
    (h : Mx u v (C₁ ++ B ++ D)) (h' : Gd u v (C ++ B)) : C <:+ C₁ := by
  have place : ∀ ε η c d, Pl (TT u v ε η) (C₁ ++ B ++ D) c → Pl (TT u v ε η) (C ++ B) d → c + C₁.length = d + C.length :=
    fun ε η c d h1 h2 =>
      blk_uniq R (en_ok u ε) (en_ok v η) (adm_en huv _ _) hB (Pl.app.mp h2).2 (Pl.app.mp (Pl.app.mp h1).1).2
  by_cases hl : C.length ≤ C₁.length
  · obtain ⟨c, hc⟩ := h.1.1 true true
    obtain ⟨d, hd⟩ := h'.1 true true
    have e := place _ _ _ _ hc hd
    have e1 : C₁ = C₁.take (C₁.length - C.length) ++ C₁.drop (C₁.length - C.length) := (List.take_append_drop _ _).symm
    have h1 := (Pl.app.mp (Pl.app.mp hc).1).1
    rw [e1] at h1
    have h2 := (Pl.app.mp h1).2
    have : C₁.drop (C₁.length - C.length) = C := by
      refine h2.eq (c := c + (C₁.take (C₁.length - C.length)).length) ?_ (by simp; omega)
      have h3 := (Pl.app.mp hd).1
      rwa [show d = c + ((C₁.take (C₁.length - C.length)).length : ℤ) by simp; omega] at h3
    exact ⟨_, by rw [← this]; exact List.take_append_drop _ _⟩
  · exfalso
    set i := C.length - C₁.length - 1 with hi
    refine h.2.1 (C[i]'(by omega)) ⟨fun ε η => ?_, h.1.2.mono (List.suffix_cons _ _).isInfix⟩
    obtain ⟨c, hc⟩ := h.1.1 ε η
    obtain ⟨d, hd⟩ := h'.1 ε η
    have e := place _ _ _ _ hc hd
    refine ⟨c - 1, Pl.cons.mpr ⟨?_, by rwa [sub_add_cancel]⟩⟩
    have := (Pl.app.mp hd).1 i (by omega)
    rw [show c - 1 = d + (i : ℤ) by omega, this]; exact List.getElem?_eq_getElem _

/-- What lies before a block depends only on the object at the start. -/
theorem Mx.left (R : Rules S n) {u v v' : OO S} (huv : u ≠ v) (huv' : u ≠ v') {C B D : List S.E} (hB : Blk S B)
    (h : Mx u v (C ++ B ++ D)) (h' : Gd u v' B) : ∃ D', Mx u v' (C ++ B ++ D') := by
  have hb : ∀ {C : List S.E}, HB S (C ++ B) := fun {C} => ⟨B, hB, (List.suffix_append C B).isInfix⟩
  obtain ⟨l', h1, C₁, D', rfl⟩ := Mx.exists R huv' h'
  have a1 : Gd u v (C ++ B) := h.1.sub ⟨[], D, by simp⟩ hb
  have a2 : Gd u v' (C₁ ++ B) := h1.1.sub ⟨[], D', by simp⟩ hb
  have b1 := h1.suffix R huv' hB (a1.move_left R huv huv' hB h')
  have b2 := h.suffix R huv hB (a2.move_left R huv' huv hB (h.1.sub ⟨C, D, rfl⟩ ⟨B, hB, List.infix_rfl⟩))
  have : C = C₁ := b1.eq_of_length (Nat.le_antisymm b1.length_le b2.length_le)
  subst this
  exact ⟨D', h1⟩

/-! Reversal -/
def rl (l : List S.E) : List S.E := (l.map S.inv).reverse

theorem rl_rl (l : List S.E) : rl (rl l) = l := by
  unfold rl; rw [List.map_reverse, List.reverse_reverse, List.map_map, show S.inv ∘ S.inv = id from funext S.inv_inv, List.map_id]
theorem rl_app (l l' : List S.E) : rl (l ++ l') = rl l' ++ rl l := by unfold rl; simp
theorem rl_len (l : List S.E) : (rl l).length = l.length := by unfold rl; simp

theorem Blk.rl {B : List S.E} (h : Blk S B) : Blk S (rl B) := by
  obtain ⟨f, c, m, hf, rfl, hm⟩ := h
  refine ⟨rvl f, -c - m, m, hf.rvl, ?_, by rwa [per_rvl]⟩
  rw [seg_rvl]; unfold EB.rl; congr 3; ring

theorem HB.rl {l : List S.E} (h : HB S l) : HB S (rl l) := by
  obtain ⟨B, h1, U, V, rfl⟩ := h
  exact ⟨_, h1.rl, EB.rl V, EB.rl U, by rw [rl_app, rl_app, List.append_assoc]⟩

theorem Pl.rl {t t' : ℤ → Option S.E} {l : List S.E} {c s : ℤ} (h : Pl t l c) (ht : ∀ q, t' q = (t (s - q)).map S.inv) :
    Pl t' (rl l) (s - c - l.length + 1) := by
  intro i hi
  rw [rl_len] at hi
  have := h (l.length - 1 - i) (by omega)
  rw [ht, show s - (s - c - l.length + 1 + (i : ℤ)) = c + ((l.length - 1 - i : ℕ) : ℤ) by omega, this]
  unfold EB.rl
  rw [List.getElem?_reverse (by simpa using hi), List.getElem?_map, List.length_map]

theorem Gd.rl (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l : List S.E} (h : Gd u v l) : Gd v u (rl l) := by
  refine ⟨fun ε η => ?_, h.2.rl⟩
  obtain ⟨c, hc⟩ := h.1 η ε
  obtain ⟨s, hs⟩ := T_rev R (en_ok u η) (en_ok v ε) (adm_en huv _ _)
  exact ⟨_, hc.rl hs⟩

theorem Mx.rl (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l : List S.E} (h : Mx u v l) : Mx v u (rl l) := by
  refine ⟨h.1.rl R huv, fun e he => ?_, fun e he => ?_⟩
  · have := he.rl R huv.symm
    rw [← List.singleton_append, rl_app, rl_rl] at this
    exact h.2.2 _ this
  · have := he.rl R huv.symm
    rw [rl_app, rl_rl] at this
    exact h.2.1 _ this

/-- What lies after a block depends only on the object at the end. -/
theorem Mx.right (R : Rules S n) {u u' v : OO S} (huv : u ≠ v) (huv' : u' ≠ v) {C B D : List S.E} (hB : Blk S B)
    (h : Mx u v (C ++ B ++ D)) (h' : Gd u' v B) : ∃ C', Mx u' v (C' ++ B ++ D) := by
  have h1 := h.rl R huv
  rw [rl_app, rl_app, ← List.append_assoc] at h1
  obtain ⟨D', h2⟩ := h1.left R huv.symm huv'.symm hB.rl (h'.rl R huv')
  have h3 := h2.rl R huv'.symm
  rw [rl_app, rl_app, rl_rl, rl_rl, ← List.append_assoc] at h3
  exact ⟨_, h3⟩

/-- Splicing of common parts. -/
theorem Mx.splice (R : Rules S n) {u u' v v' : OO S} (huv : u ≠ v) (huv' : u' ≠ v') (h3 : u ≠ v') {C C' B D D' : List S.E} (hB : Blk S B)
    (h : Mx u v (C ++ B ++ D)) (h' : Mx u' v' (C' ++ B ++ D')) : Mx u v' (C ++ B ++ D') := by
  have g1 : Gd u v B := h.1.sub ⟨C, D, rfl⟩ ⟨B, hB, List.infix_rfl⟩
  have g2 : Gd u' v' B := h'.1.sub ⟨C', D', rfl⟩ ⟨B, hB, List.infix_rfl⟩
  have g3 : Gd u v' B := by
    refine ⟨fun ε η => ?_, g1.2⟩
    obtain ⟨c, hc⟩ := g1.1 ε true
    obtain ⟨c', hc'⟩ := g2.1 true η
    have := (blk_ex R (en_ok u ε) (en_ok v true) (en_ok u' true) (en_ok v' η) (adm_en huv _ _) (adm_en huv' _ _) (adm_en h3 _ _) hB hc hc').1
    refine ⟨c, ?_⟩
    have := hc.congr (k := 0) (t' := TT u v' ε η) (fun q _ h2 => by rw [add_zero]; exact this q h2)
    rwa [add_zero] at this
  obtain ⟨X, hX⟩ := h.left R huv h3 hB g3
  obtain ⟨Y, hY⟩ := h'.right R huv' h3 hB g3
  have e := hX.uniq R h3 hY
  have a1 := hX.suffix R h3 hB (C := Y) (hY.1.sub ⟨[], D', by simp⟩ ⟨B, hB, (List.suffix_append Y B).isInfix⟩)
  have a2 := hY.suffix R h3 hB (C := C) (hX.1.sub ⟨[], X, by simp⟩ ⟨B, hB, (List.suffix_append C B).isInfix⟩)
  have : C = Y := a2.eq_of_length (Nat.le_antisymm a2.length_le a1.length_le)
  subst this
  exact hY

/-! The group -/
theorem Blk.smul {B : List S.E} (h : Blk S B) (g : G) : Blk S (B.map (fun e => g • e)) := by
  obtain ⟨f, c, m, hf, rfl, hm⟩ := h
  exact ⟨g • f, c, m, hf.smul g, by simp [seg], by rwa [per_smul]⟩

theorem HB.smul {l : List S.E} (h : HB S l) (g : G) : HB S (l.map (fun e => g • e)) := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨_, h1.smul g, h2.map _⟩

/-- Moving the origin of the line of an end. -/
def so (c : ℤ) : Obj S → Obj S
  | .pt a => .pt a
  | .nd f => .nd (shf f c)

theorem en_smul (g : G) (u : OO S) (ε : Bool) : ∃ ε' c, en (g • u) ε = so c (sm g (en u ε')) := by
  cases u with
  | inl a => exact ⟨ε, 0, rfl⟩
  | inr X =>
    obtain ⟨c, h | h⟩ := rp_smul g X
    · cases ε
      · refine ⟨false, -c, ?_⟩
        show Obj.nd (rvl (rp (g • X))) = Obj.nd (shf (g • rvl (rp X)) (-c))
        rw [h, rvl_shf, rvl_smul]
      · refine ⟨true, c, ?_⟩
        show Obj.nd (rp (g • X)) = Obj.nd (shf (g • rp X) c)
        rw [h]
    · cases ε
      · refine ⟨true, -c, ?_⟩
        show Obj.nd (rvl (rp (g • X))) = Obj.nd (shf (g • rp X) (-c))
        rw [h, rvl_shf, rvl_rvl]
      · refine ⟨false, c, ?_⟩
        show Obj.nd (rp (g • X)) = Obj.nd (shf (g • rvl (rp X)) c)
        rw [h, rvl_smul]

theorem so_ok {u : Obj S} (h : u.ok) (c : ℤ) : (so c u).ok := by
  cases u with
  | pt a => trivial
  | nd f => exact Lin.shf h c

theorem T_so (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a : Adm u v) (c d : ℤ) :
    ∃ k, ∀ q, T (so c u) (so d v) (q + k) = T u v q := by
  have h1 : ∀ q, T u (so d v) q = T u v q := by
    intro q
    cases v with
    | pt a => rfl
    | nd f => exact T_shR R hv hu a d q
  have a' : Adm u (so d v) := by
    cases v with
    | pt a => cases u <;> trivial
    | nd f => exact adm_shf a d
  cases u with
  | pt x => exact ⟨0, fun q => by rw [add_zero]; exact h1 q⟩
  | nd f => exact ⟨c, fun q => by
      rw [← h1 q]
      have := T_shL R (f := f) (v := so d v) hu (so_ok hv d) a' c (q + c)
      rw [add_sub_cancel_right] at this; exact this⟩

theorem Gd.smul (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l : List S.E} (h : Gd u v l) (g : G) :
    Gd (g • u) (g • v) (l.map (fun e => g • e)) := by
  refine ⟨fun ε η => ?_, h.2.smul g⟩
  obtain ⟨ε', c, h1⟩ := en_smul g u ε
  obtain ⟨η', d, h2⟩ := en_smul g v η
  obtain ⟨x, hx⟩ := h.1 ε' η'
  have ad := adm_en huv ε' η'
  obtain ⟨k, hk⟩ := T_so R (ok_sm g (en_ok u ε')) (ok_sm g (en_ok v η')) (adm_sm g ad) c d
  refine ⟨x + k, fun i hi => ?_⟩
  rw [List.length_map] at hi
  show T (en (g • u) ε) (en (g • v) η) _ = _
  rw [h1, h2, show x + k + (i : ℤ) = (x + i) + k by ring, hk, T_smul R (en_ok _ _) (en_ok _ _) ad, List.getElem?_map, ← hx i hi]

theorem ne_smul_iff {u v : OO S} (huv : u ≠ v) (g : G) : g • u ≠ g • v := fun h => huv (smul_left_cancel g h)

theorem Mx.smul (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l : List S.E} (h : Mx u v l) (g : G) :
    Mx (g • u) (g • v) (l.map (fun e => g • e)) := by
  have back : ∀ l, Gd (g • u) (g • v) l → Gd u v (l.map (fun e => g⁻¹ • e)) := fun l hl => by
    have := hl.smul R (ne_smul_iff huv g) g⁻¹
    rwa [inv_smul_smul, inv_smul_smul] at this
  have e0 : ∀ l : List S.E, (l.map (fun e => g • e)).map (fun e => g⁻¹ • e) = l := fun l => by
    rw [List.map_map]; convert List.map_id l using 2; funext e; simp
  refine ⟨h.1.smul R huv g, fun e he => ?_, fun e he => ?_⟩
  · have := back _ he
    rw [List.map_cons, e0] at this; exact h.2.1 _ this
  · have := back _ he
    rw [List.map_append, e0] at this; exact h.2.2 _ this

/-- Consecutive edges fit together. -/
theorem T_step (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a : Adm u v) {q : ℤ} {e e' : S.E}
    (h : T u v q = some e) (h' : T u v (q + 1) = some e') : S.src e' = S.src (S.inv e) := by
  obtain ⟨K, hK⟩ := T_apx R hu hv a q (q + 1)
  have hK := hK K le_rfl K le_rfl
  rw [← hK q le_rfl (by omega)] at h
  rw [← hK (q + 1) (by omega) le_rfl] at h'
  have b := (gz_lt _ h).1
  rw [gz_nn _ b] at h
  rw [gz_nn _ (by omega), show (q + 1 + off u K).toNat = (q + off u K).toNat + 1 by omega] at h'
  have key : ∀ (l : List S.E) (x y : S.V) (i : ℕ), Walk S.src S.inv x l y → l[i]? = some e → l[i + 1]? = some e' →
      S.src e' = S.src (S.inv e) := by
    intro l
    induction l with
    | nil => intro x y i _ h; simp at h
    | cons a l ih =>
      intro x y i hw h1 h2
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        cases l with
        | nil => simp at h2
        | cons b l =>
          simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
          subst h2; exact hw.2.1
      | succ i =>
        rw [List.getElem?_cons_succ] at h1 h2
        exact ih _ _ i hw.2 h1 h2
  exact key _ _ _ _ (S.walk _ _) h h'

end EB
