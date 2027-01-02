import InfiniteBurnside.Even.Read

/-! The common middle part of the paths between two objects. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- The two ends of an object. A point counts twice. -/
noncomputable def en : OO S → Bool → Obj S
  | .inl a, _ => .pt a
  | .inr X, true => .nd (rp X)
  | .inr X, false => .nd (rvl (rp X))

theorem en_ok (u : OO S) (ε : Bool) : (en u ε).ok := by
  cases u with
  | inl a => trivial
  | inr X => cases ε; exact (rp_cur X).1.rvl; exact (rp_cur X).1

theorem adm_en {u v : OO S} (h : u ≠ v) (ε η : Bool) : Adm (en u ε) (en v η) := by
  cases u with
  | inl a => trivial
  | inr X =>
    cases v with
    | inl a => cases ε <;> trivial
    | inr Y =>
      have h1 : ¬ SL (rp X) (rp Y) := rp_ne (fun h' => h (by rw [h']))
      have h2 : ¬ SL (rp X) (rvl (rp Y)) := fun h => h1 h.rvl_right
      cases ε <;> cases η
      · exact (off_nd h2).2
      · exact (off_nd h1).2
      · exact (off_nd h2).1
      · exact (off_nd h1).1

noncomputable abbrev TT (u v : OO S) (ε η : Bool) : ℤ → Option S.E := T (en u ε) (en v η)

/-- `t` reads the list `l` from the place `c` on. -/
def Pl {E : Type} (t : ℤ → Option E) (l : List E) (c : ℤ) : Prop := ∀ i : ℕ, i < l.length → t (c + i) = l[i]?

theorem Pl.app {E : Type} {t : ℤ → Option E} {l l' : List E} {c : ℤ} : Pl t (l ++ l') c ↔ Pl t l c ∧ Pl t l' (c + l.length) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [h i (by simp; omega), List.getElem?_append_left hi]
    · have := h (l.length + i) (by simp; omega)
      rw [List.getElem?_append_right (by omega), show l.length + i - l.length = i by omega] at this
      rw [← this]; congr 1; push_cast; ring
  · rintro ⟨h1, h2⟩ i hi
    by_cases c1 : i < l.length
    · rw [List.getElem?_append_left c1]; exact h1 i c1
    · rw [List.getElem?_append_right (by omega), ← h2 (i - l.length) (by simp at hi; omega)]
      congr 1; push_cast [Nat.cast_sub (by omega : l.length ≤ i)]; ring

theorem Pl.cons {E : Type} {t : ℤ → Option E} {e : E} {l : List E} {c : ℤ} : Pl t (e :: l) c ↔ t c = some e ∧ Pl t l (c + 1) := by
  have := Pl.app (t := t) (l := [e]) (l' := l) (c := c)
  rw [List.singleton_append] at this
  rw [this]; refine and_congr ⟨fun h => ?_, fun h i hi => ?_⟩ (by simp)
  · have := h 0 (by simp); simpa using this
  · have : i = 0 := by simpa using hi
    subst this; simpa using h

theorem Pl.snoc {E : Type} {t : ℤ → Option E} {e : E} {l : List E} {c : ℤ} :
    Pl t (l ++ [e]) c ↔ Pl t l c ∧ t (c + l.length) = some e := by
  rw [Pl.app, Pl.cons]; exact and_congr Iff.rfl ⟨fun h => h.1, fun h => ⟨h, fun i hi => by simp at hi⟩⟩

theorem Pl.congr {E : Type} {t t' : ℤ → Option E} {l : List E} {c k : ℤ} (h : Pl t l c)
    (h1 : ∀ q, c ≤ q → q < c + l.length → t' (q + k) = t q) : Pl t' l (c + k) := by
  intro i hi
  rw [← h i hi, ← h1 (c + i) (by omega) (by omega)]; congr 1; ring

theorem Pl.eq {E : Type} {t : ℤ → Option E} {l l' : List E} {c : ℤ} (h : Pl t l c) (h' : Pl t l' c) (hl : l.length = l'.length) : l = l' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · rw [← h i hi, h' i (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem Pl.val {E : Type} {t : ℤ → Option E} {l : List E} {c : ℤ} (h : Pl t l c) {q : ℤ} (h1 : c ≤ q) (h2 : q < c + l.length) :
    ∃ e, t q = some e := by
  have := h (q - c).toNat (by omega)
  rw [show c + ((q - c).toNat : ℤ) = q by omega] at this
  exact ⟨_, this.trans (List.getElem?_eq_getElem (by omega))⟩

/-! Blocks on paths between objects. -/
theorem Blk.len {B : List S.E} (h : Blk S B) : 0 < B.length := by
  obtain ⟨f, c, m, hf, rfl, hm⟩ := h; rw [length_seg]; have := hf.pos; omega

theorem blk_on {t : ℤ → Option S.E} {f : ℤ → S.E} {c₀ c : ℤ} {m : ℕ} (h : Pl t (seg f c₀ m) c) :
    On t (shf f (c₀ - c)) c (c + m) := by
  intro q h1 h2
  have := h (q - c).toNat (by rw [length_seg]; omega)
  rw [show c + ((q - c).toNat : ℤ) = q by omega, seg_get _ _ _ _ (by omega)] at this
  rw [this]; simp only [shf_apply]; congr 2; omega

/-- Exchange at a block, for lists. -/
theorem blk_ex (R : Rules S n) {u v u' v' : Obj S} (hu : u.ok) (hv : v.ok) (hu' : u'.ok) (hv' : v'.ok)
    (a1 : Adm u v) (a2 : Adm u' v') (a3 : Adm u v') {B : List S.E} (hB : Blk S B) {c c' : ℤ}
    (h1 : Pl (T u v) B c) (h2 : Pl (T u' v') B c') :
    (∀ q < c + B.length, T u v' q = T u v q) ∧ (∀ q ≥ c, T u v' q = T u' v' (q + (c' - c))) := by
  obtain ⟨f, c₀, m, hf, rfl, hm⟩ := hB
  rw [length_seg]
  refine T_ex R hu hv hu' hv' a1 a2 a3 (hf.shf (c₀ - c)) (x := c) (c := c' - c) (m := m) (by rw [per_shf]; exact hm) (blk_on h1)
    (fun q h3 h4 => ?_)
  have := blk_on h2 (q + (c' - c)) (by omega) (by omega)
  simp only; rw [this]; simp only [shf_apply]; congr 2; ring

theorem blk_start (R : Rules S n) {u v v' : Obj S} (hu : u.ok) (hv : v.ok) (hv' : v'.ok)
    (a1 : Adm u v) (a2 : Adm u v') {B : List S.E} (hB : Blk S B) {c c' : ℤ}
    (h1 : Pl (T u v) B c) (h2 : Pl (T u v') B c') : c' = c ∧ ∀ q < c + B.length, T u v' q = T u v q := by
  obtain ⟨f, c₀, m, hf, rfl, hm⟩ := hB
  rw [length_seg]
  have := T_same R hu hv hv' a1 a2 (hf.shf (c₀ - c)) (x := c) (c := c' - c) (m := m) (by rw [per_shf]; exact hm) (blk_on h1)
    (fun q h3 h4 => by
      have := blk_on h2 (q + (c' - c)) (by omega) (by omega)
      simp only; rw [this]; simp only [shf_apply]; congr 2; ring)
  exact ⟨by omega, fun q hq => (this.2 q hq).symm⟩

theorem blk_end (R : Rules S n) {u v u' : Obj S} (hu : u.ok) (hv : v.ok) (hu' : u'.ok)
    (a1 : Adm u v) (a2 : Adm u' v) {B : List S.E} (hB : Blk S B) {c c' : ℤ}
    (h1 : Pl (T u v) B c) (h2 : Pl (T u' v) B c') : ∀ q ≥ c, T u' v (q + (c' - c)) = T u v q :=
  fun q hq => ((blk_ex R hu hv hu' hv a1 a2 a1 hB h1 h2).2 q hq).symm

theorem blk_uniq (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a : Adm u v) {B : List S.E} (hB : Blk S B) {c c' : ℤ}
    (h1 : Pl (T u v) B c) (h2 : Pl (T u v) B c') : c' = c := (blk_start R hu hv hv a a hB h1 h2).1

theorem T_convex (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a : Adm u v) {q₁ q q₂ : ℤ} {e₁ e₂ : S.E}
    (h1 : T u v q₁ = some e₁) (h2 : T u v q₂ = some e₂) (l1 : q₁ ≤ q) (l2 : q ≤ q₂) : ∃ e, T u v q = some e := by
  obtain ⟨K, hK⟩ := T_apx R hu hv a q₁ q₂
  have hK := hK K le_rfl K le_rfl
  rw [← hK q₁ le_rfl (by omega)] at h1
  rw [← hK q₂ (by omega) le_rfl] at h2
  have b1 := gz_lt _ h1
  have b2 := gz_lt _ h2
  rw [← hK q l1 l2]; exact gz_isSome _ (by omega) (by omega)

/-- `l` contains a block. -/
def HB (S : PathSys G) (l : List S.E) : Prop := ∃ B, Blk S B ∧ B <:+: l

/-- `l` lies on all paths from the ends of `u` to the ends of `v`, and it contains a block. -/
def Gd (u v : OO S) (l : List S.E) : Prop := (∀ ε η, ∃ c, Pl (TT u v ε η) l c) ∧ HB S l

/-- A maximal common part. -/
def Mx (u v : OO S) (l : List S.E) : Prop := Gd u v l ∧ (∀ e, ¬ Gd u v (e :: l)) ∧ (∀ e, ¬ Gd u v (l ++ [e]))

theorem HB.mono {l l' : List S.E} (h : HB S l) (hl : l <:+: l') : HB S l' := by
  obtain ⟨B, h1, h2⟩ := h; exact ⟨B, h1, h2.trans hl⟩

/-- Two common parts lie in the same way on all four paths. -/
theorem align (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l l' : List S.E} (hl : HB S l) (hl' : HB S l') {ε η ε' η' : Bool} {c c' d d' : ℤ}
    (h1 : Pl (TT u v ε η) l c) (h1' : Pl (TT u v ε η) l' c') (h2 : Pl (TT u v ε' η') l d) (h2' : Pl (TT u v ε' η') l' d')
    (hall : ∀ ε η, ∃ c, Pl (TT u v ε η) l c) (hall' : ∀ ε η, ∃ c, Pl (TT u v ε η) l' c) :
    c' - c = d' - d ∧ ∀ q, min c c' ≤ q → q < max (c + l.length) (c' + l'.length) → TT u v ε' η' (q + (d - c)) = TT u v ε η q := by
  obtain ⟨B, hB, U, V, rfl⟩ := hl
  obtain ⟨B', hB', U', V', rfl⟩ := hl'
  have ok := en_ok u; have ok' := en_ok v
  have ad := fun ε η => adm_en huv ε η
  -- first change the end of v, then the end of u
  obtain ⟨m, hm⟩ := hall ε η'
  obtain ⟨m', hm'⟩ := hall' ε η'
  have pb : ∀ {t : ℤ → Option S.E} {c : ℤ} {U B V : List S.E}, Pl t (U ++ B ++ V) c → Pl t B (c + U.length) := fun h =>
    (Pl.app.mp (Pl.app.mp h).1).2
  -- same start
  have s1 := blk_start R (ok ε) (ok' η) (ok' η') (ad _ _) (ad _ _) hB (pb h1) (pb hm)
  have s2 := blk_start R (ok ε) (ok' η) (ok' η') (ad _ _) (ad _ _) hB' (pb h1') (pb hm')
  have mc : m = c := by omega
  have mc' : m' = c' := by omega
  subst mc mc'
  -- same end
  have t1 := blk_end R (ok ε) (ok' η') (ok ε') (ad _ _) (ad _ _) hB (pb hm) (pb h2)
  have t2 := blk_end R (ok ε) (ok' η') (ok ε') (ad _ _) (ad _ _) hB' (pb hm') (pb h2')
  have dd : m' - m = d' - d := by
    rcases le_total (m + U.length) (m' + U'.length) with h | h
    · have := (pb hm').congr (k := d - m) (t' := TT u v ε' η') (fun q h3 h4 => by
        have := t1 q (by omega)
        rw [show d + (U.length : ℤ) - (m + U.length) = d - m by ring] at this; exact this)
      have := blk_uniq R (ok ε') (ok' η') (ad _ _) hB' (pb h2') this; omega
    · have := (pb hm).congr (k := d' - m') (t' := TT u v ε' η') (fun q h3 h4 => by
        have := t2 q (by omega)
        rw [show d' + (U'.length : ℤ) - (m' + U'.length) = d' - m' by ring] at this; exact this)
      have := blk_uniq R (ok ε') (ok' η') (ad _ _) hB (pb h2) this; omega
  refine ⟨dd, fun q h3 h4 => ?_⟩
  -- inside one of the lists, or between them
  have inl : ∀ {l : List S.E} {c d : ℤ}, Pl (TT u v ε η) l c → Pl (TT u v ε' η') l d → c ≤ q → q < c + l.length →
      TT u v ε' η' (q + (d - c)) = TT u v ε η q := by
    intro l c d p1 p2 h5 h6
    have e1 := p1 (q - c).toNat (by omega)
    have e2 := p2 (q - c).toNat (by omega)
    rw [show c + ((q - c).toNat : ℤ) = q by omega] at e1
    rw [show d + ((q - c).toNat : ℤ) = q + (d - c) by omega] at e2
    rw [e1, e2]
  by_cases c1 : m ≤ q ∧ q < m + (U ++ B ++ V).length
  · exact inl h1 h2 c1.1 c1.2
  by_cases c2 : m' ≤ q ∧ q < m' + (U' ++ B' ++ V').length
  · have := inl h1' h2' c2.1 c2.2
    rw [show d - m = d' - m' by omega]; exact this
  -- q lies after the end of one list and before the start of the other
  simp only [List.length_append, Nat.cast_add] at c1 c2 h4
  rcases le_total m m' with h | h
  · have e1 := t1 q (by omega)
    rw [show d + (U.length : ℤ) - (m + U.length) = d - m by ring] at e1
    exact e1.trans (s2.2 q (by omega))
  · have e1 := t2 q (by omega)
    rw [show d' + (U'.length : ℤ) - (m' + U'.length) = d - m by omega] at e1
    exact e1.trans (s1.2 q (by omega))

theorem Mx.uniq (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l l' : List S.E} (h : Mx u v l) (h' : Mx u v l') : l = l' := by
  obtain ⟨c, hc⟩ := h.1.1 true true
  obtain ⟨c', hc'⟩ := h'.1.1 true true
  have ok := en_ok u true; have ok' := en_ok v true
  have ad := adm_en huv true true
  have pos : ∀ {l : List S.E}, HB S l → 0 < l.length := fun h => by
    obtain ⟨B, h1, h2⟩ := h; have := h1.len; have := h2.length_le; omega
  have left : ∀ {l l' : List S.E} {c c' : ℤ}, Mx u v l → Mx u v l' → Pl (TT u v true true) l c → Pl (TT u v true true) l' c' → c ≤ c' := by
    intro l l' c c' h h' hc hc'
    by_contra hlt
    have p := pos h.1.2; have p' := pos h'.1.2
    obtain ⟨e₁, h1⟩ := hc'.val (q := c') le_rfl (by omega)
    obtain ⟨e₂, h2⟩ := hc.val (q := c) le_rfl (by omega)
    obtain ⟨e, he⟩ := T_convex R ok ok' ad h1 h2 (q := c - 1) (by omega) (by omega)
    refine h.2.1 e ⟨fun ε η => ?_, h.1.2.mono (List.suffix_cons e l).isInfix⟩
    obtain ⟨d, hd⟩ := h.1.1 ε η
    obtain ⟨d', hd'⟩ := h'.1.1 ε η
    have := (align R huv h.1.2 h'.1.2 hc hc' hd hd' h.1.1 h'.1.1).2 (c - 1) (by omega) (by omega)
    refine ⟨d - 1, Pl.cons.mpr ⟨?_, by rw [sub_add_cancel]; exact hd⟩⟩
    rw [show c - 1 + (d - c) = d - 1 by ring] at this; rw [this]; exact he
  have right : ∀ {l l' : List S.E} {c c' : ℤ}, Mx u v l → Mx u v l' → Pl (TT u v true true) l c → Pl (TT u v true true) l' c' →
      c' + l'.length ≤ c + l.length := by
    intro l l' c c' h h' hc hc'
    by_contra hlt
    have p := pos h.1.2; have p' := pos h'.1.2
    obtain ⟨e₁, h1⟩ := hc'.val (q := c' + l'.length - 1) (by omega) (by omega)
    obtain ⟨e₂, h2⟩ := hc.val (q := c) le_rfl (by omega)
    obtain ⟨e, he⟩ := T_convex R ok ok' ad h2 h1 (q := c + l.length) (by omega) (by omega)
    refine h.2.2 e ⟨fun ε η => ?_, h.1.2.mono (List.prefix_append l [e]).isInfix⟩
    obtain ⟨d, hd⟩ := h.1.1 ε η
    obtain ⟨d', hd'⟩ := h'.1.1 ε η
    have := (align R huv h.1.2 h'.1.2 hc hc' hd hd' h.1.1 h'.1.1).2 (c + l.length) (by omega) (by omega)
    refine ⟨d, Pl.snoc.mpr ⟨hd, ?_⟩⟩
    rw [show c + (l.length : ℤ) + (d - c) = d + l.length by ring] at this; rw [this]; exact he
  have e1 := left h h' hc hc'; have e2 := left h' h hc' hc
  have e3 := right h h' hc hc'; have e4 := right h' h hc' hc
  have : c = c' := by omega
  subst this
  exact hc.eq hc' (by omega)

/-- A path that starts with `f` contains no block of `f` in the opposite direction. -/
theorem head_norev (R : Rules S n) {f : ℤ → S.E} {w : Obj S} (hf : Lin S f) (hw : w.ok) (a : Adm (.nd (rvl f)) w)
    {x c : ℤ} (h : ∀ q, x ≤ q → q < x + 7 * per f → T (.nd (rvl f)) w q = some (rvl f (q + c))) : False := by
  obtain ⟨L, hL⟩ := T_head R hf.rvl hw a
  rw [rvl_rvl] at hL
  obtain ⟨b, d, k, hb⟩ := fin_apx R (u := .nd (rvl f)) hf.rvl hw a (min L x - 7 * per f) (x + 7 * per f)
  have hp := hf.pos
  refine no_both R (u := .pt b) (z := .pt d) trivial trivial trivial hf ⟨trivial, trivial⟩ (x := min L x - 7 * per f + k)
    (x' := x + k) (c := -k) (c' := c - k) (fun q hq hq' => ?_) (fun q hq hq' => ?_)
  · have e1 := hb (q - k) (by omega) (by omega)
    rw [show q - k + k = q by ring, hL _ (by omega)] at e1; rw [e1]; congr 1
  · have e1 := hb (q - k) (by omega) (by omega)
    rw [show q - k + k = q by ring, h _ (by omega) (by omega)] at e1; rw [e1]; congr 2; ring

theorem tail_norev (R : Rules S n) {f : ℤ → S.E} {w : Obj S} (hf : Lin S f) (hw : w.ok) (a : Adm w (.nd f))
    {x c : ℤ} (h : ∀ q, x ≤ q → q < x + 7 * per f → T w (.nd f) q = some (rvl f (q + c))) : False := by
  obtain ⟨L, k', hL⟩ := T_tail R hw hf a
  obtain ⟨b, d, k, hb⟩ := fin_apx R (z := .nd f) hw hf a (min L x) (max L x + 7 * per f)
  have hp := hf.pos
  refine no_both R (u := .pt b) (z := .pt d) trivial trivial trivial hf ⟨trivial, trivial⟩ (x := L + k)
    (x' := x + k) (c := k' - k) (c' := c - k) (fun q hq hq' => ?_) (fun q hq hq' => ?_)
  · have e1 := hb (q - k) (by omega) (by omega)
    rw [show q - k + k = q by ring, hL _ (by omega)] at e1; rw [e1]; congr 2; ring
  · have e1 := hb (q - k) (by omega) (by omega)
    rw [show q - k + k = q by ring, h _ (by omega) (by omega)] at e1; rw [e1]; congr 2; ring

/-- An arc on the ray of `X` does not lie on the path from the other end of `X`. -/
theorem arc_low (R : Rules S n) {X : ℤ → S.E} {v : Obj S} (hX : Lin S X) (hv : v.ok) (a : Adm (.nd (rvl X)) v) {B : List S.E} (hB : Blk S B)
    {c d : ℤ} (h1 : Pl (fun q => some (rvl X q)) B c) (h2 : Pl (T (.nd (rvl X)) v) B d) : False := by
  obtain ⟨g, c₀, m, hg, rfl, hm⟩ := hB
  have o1 := blk_on h1
  have o2 := blk_on h2
  have ad : Adm (.nd X) (.nd (rvl X)) := by have := adm_rev R hX.rvl; rwa [rvl_rvl] at this
  refine T_noret R (f := rvl X) (f' := rvl X) (v := v) (u' := .nd X) hX.rvl hv hX hX.rvl a ad
    (fun h => h ⟨0, fun q => by rw [add_zero]⟩) (hg.shf (c₀ - d)) (x := d) (c := c - d) (m := m) (by rw [per_shf]; exact hm) o2 (fun q h3 h4 => ?_)
  have e := T_line R hX.rvl (q + (c - d))
  rw [rvl_rvl] at e
  have e3 := o1 (q + (c - d)) (by omega) (by omega)
  simp only at e3 ⊢; rw [e, e3]; simp only [shf_apply]; congr 2; ring

theorem arc_high (R : Rules S n) {X : ℤ → S.E} {u : Obj S} (hX : Lin S X) (hu : u.ok) (a : Adm u (.nd (rvl X))) {B : List S.E} (hB : Blk S B)
    {c d : ℤ} (h1 : Pl (fun q => some (X q)) B c) (h2 : Pl (T u (.nd (rvl X))) B d) : False := by
  obtain ⟨g, c₀, m, hg, rfl, hm⟩ := hB
  have o1 := blk_on h1
  have o2 := blk_on h2
  refine T_noret R (f := rvl X) (f' := rvl X) (v := .nd X) (u' := u) hX.rvl hX hu hX.rvl (adm_rev R hX) a
    (fun h => h ⟨0, fun q => by rw [add_zero]⟩) (hg.shf (c₀ - c)) (x := c) (c := d - c) (m := m) (by rw [per_shf]; exact hm) (fun q h3 h4 => ?_) (fun q h3 h4 => ?_)
  · rw [T_line R hX]; exact o1 q h3 h4
  · have := o2 (q + (d - c)) (by omega) (by omega)
    simp only; rw [this]; simp only [shf_apply]; congr 2; ring

/-- Common parts stay in a bounded range. -/
theorem Gd.low (R : Rules S n) {u v : OO S} (huv : u ≠ v) : ∃ C : ℤ, ∀ l c, Gd u v l → Pl (TT u v true true) l c → C ≤ c := by
  cases u with
  | inl a =>
    refine ⟨0, fun l c h hc => ?_⟩
    obtain ⟨_, B, h1, h2⟩ := h
    have := h1.len; have := h2.length_le
    obtain ⟨e, he⟩ := hc.val (q := c) le_rfl (by omega)
    by_contra h0
    have h3 := T_pt_neg R a (en_ok v true) (q := c) (by omega)
    have h4 : (none : Option S.E) = some e := h3.symm.trans he
    cases h4
  | inr X =>
    have hX := rp_cur X
    obtain ⟨L, hL⟩ := T_head R (f := rp X) hX.1 (en_ok v true) (adm_en huv true true)
    refine ⟨L - 7 * per (rp X), fun l c h hc => ?_⟩
    by_contra h0
    obtain ⟨h4, B, hB, U, V, rfl⟩ := h
    obtain ⟨d, hd⟩ := h4 false true
    -- a long piece of the reversed line lies on the path from the other end
    have key : ∀ x : ℤ, ∀ m : ℕ, c ≤ x → x + 7 * per (rp X) ≤ L → x + 7 * per (rp X) ≤ c + (U ++ B ++ V).length → False := by
      intro x _ h5 h6 h7
      refine head_norev R hX.1 (en_ok v true) (adm_en huv false true) (x := x + (d - c)) (c := c - d) (fun q h8 h9 => ?_)
      have e1 := hc (q - d).toNat (by omega)
      have e2 := hd (q - d).toNat (by omega)
      rw [show d + ((q - d).toNat : ℤ) = q by omega, ← e1] at e2
      have e3 := hL (c + (q - d).toNat) (by omega)
      refine e2.trans (e3.trans ?_); congr 2; omega
    have hBl := hB.len
    by_cases c1 : c + U.length + B.length ≤ L
    · exact arc_low R hX.1 (en_ok v true) (adm_en huv false true) hB (c := c + U.length) (fun i hi => by
        have := (Pl.app.mp (Pl.app.mp hc).1).2 i hi
        rw [← this]; exact (hL _ (by omega)).symm) (Pl.app.mp (Pl.app.mp hd).1).2
    · exact key c 0 le_rfl (by omega) (by simp only [List.length_append, Nat.cast_add]; omega)

theorem Gd.high (R : Rules S n) {u v : OO S} (huv : u ≠ v) : ∃ C : ℤ, ∀ l c, Gd u v l → Pl (TT u v true true) l c → c + l.length ≤ C := by
  cases v with
  | inl a =>
    obtain ⟨C, hC⟩ := T_none R (en_ok u true) a
    refine ⟨C, fun l c h hc => ?_⟩
    by_contra h0
    obtain ⟨_, B, h1, h2⟩ := h
    have := h1.len; have := h2.length_le
    obtain ⟨e, he⟩ := hc.val (q := c + l.length - 1) (by omega) (by omega)
    have := hC (c + l.length - 1) (by omega)
    have h4 : (none : Option S.E) = some e := this.symm.trans he
    cases h4
  | inr X =>
    have hX := rp_cur X
    obtain ⟨L, k, hL⟩ := T_tail R (en_ok u true) (f := rp X) hX.1 (adm_en huv true true)
    refine ⟨L + 7 * per (rp X), fun l c h hc => ?_⟩
    by_contra h0
    obtain ⟨h4, B, hB, U, V, rfl⟩ := h
    obtain ⟨d, hd⟩ := h4 true false
    have key : ∀ x : ℤ, c ≤ x → L ≤ x → x + 7 * per (rp X) ≤ c + (U ++ B ++ V).length → False := by
      intro x h5 h6 h7
      refine tail_norev R hX.1.rvl (en_ok u true) (adm_en huv true false) (x := x + (d - c)) (c := c - d + k) (fun q h8 h9 => ?_)
      rw [per_rvl] at h9
      have e1 := hc (q - d).toNat (by omega)
      have e2 := hd (q - d).toNat (by omega)
      rw [show d + ((q - d).toNat : ℤ) = q by omega, ← e1] at e2
      have e3 := hL (c + (q - d).toNat) (by omega)
      rw [rvl_rvl]
      refine e2.trans (e3.trans ?_); congr 2; omega
    have hBl := hB.len
    by_cases c1 : L ≤ c + U.length
    · exact arc_high R hX.1 (en_ok u true) (adm_en huv true false) hB (c := c + U.length + k) (fun i hi => by
        have := (Pl.app.mp (Pl.app.mp hc).1).2 i hi
        rw [← this]; refine Eq.trans ?_ (hL _ (by omega)).symm; simp only; congr 2; ring) (Pl.app.mp (Pl.app.mp hd).1).2
    · exact key (c + (U ++ B ++ V).length - 7 * per (rp X)) (by simp only [List.length_append, Nat.cast_add] at *; omega) (by simp only [List.length_append, Nat.cast_add] at *; omega) (by omega)

theorem Mx.exists (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l : List S.E} (h : Gd u v l) : ∃ l', Mx u v l' ∧ l <:+: l' := by
  obtain ⟨C, hC⟩ := Gd.low R huv
  obtain ⟨D, hD⟩ := Gd.high R huv
  have bound : ∀ l, Gd u v l → (l.length : ℤ) ≤ D - C := fun l h => by
    obtain ⟨c, hc⟩ := h.1 true true
    have := hC l c h hc; have := hD l c h hc; omega
  induction hm : (D - C).toNat - l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
  by_cases h1 : ∃ e, Gd u v (e :: l)
  · obtain ⟨e, h1⟩ := h1
    have b := bound _ h1
    simp only [List.length_cons] at b
    obtain ⟨l', h2, h3⟩ := ih _ (by simp only [List.length_cons]; omega) h1 rfl
    exact ⟨l', h2, (List.suffix_cons e l).isInfix.trans h3⟩
  by_cases h1' : ∃ e, Gd u v (l ++ [e])
  · obtain ⟨e, h1⟩ := h1'
    have b := bound _ h1
    simp only [List.length_append, List.length_singleton] at b
    obtain ⟨l', h2, h3⟩ := ih _ (by simp only [List.length_append, List.length_singleton]; omega) h1 rfl
    exact ⟨l', h2, (List.prefix_append l [e]).isInfix.trans h3⟩
  push_neg at h1 h1'
  exact ⟨l, ⟨h, h1, h1'⟩, List.infix_rfl⟩

end EB
