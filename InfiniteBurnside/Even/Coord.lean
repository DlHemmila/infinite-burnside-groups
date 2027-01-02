import InfiniteBurnside.Even.Out

/-! Paths read with integer coordinates. -/
namespace EB

def gz {E : Type} (l : List E) (z : ℤ) : Option E := if 0 ≤ z then l[z.toNat]? else none

theorem gz_nn {E : Type} (l : List E) {z : ℤ} (h : 0 ≤ z) : gz l z = l[z.toNat]? := by unfold gz; rw [if_pos h]
theorem gz_neg {E : Type} (l : List E) {z : ℤ} (h : z < 0) : gz l z = none := by
  unfold gz; rw [if_neg (by omega)]
theorem gz_ge {E : Type} (l : List E) {z : ℤ} (h : l.length ≤ z) : gz l z = none := by
  rw [gz_nn l (by omega)]; exact List.getElem?_eq_none (by omega)
theorem gz_lt {E : Type} (l : List E) {z : ℤ} {e : E} (h : gz l z = some e) : 0 ≤ z ∧ z < l.length := by
  by_contra hc
  by_cases h0 : z < 0
  · rw [gz_neg l h0] at h; cases h
  · rw [gz_ge l (by omega)] at h; cases h
theorem gz_isSome {E : Type} (l : List E) {z : ℤ} (h0 : 0 ≤ z) (h : z < l.length) : ∃ e, gz l z = some e :=
  ⟨_, by rw [gz_nn l h0]; exact List.getElem?_eq_getElem (by omega)⟩

/-- `t` reads `g` on the places `u ≤ q < v`. -/
def On {E : Type} (t : ℤ → Option E) (g : ℤ → E) (u v : ℤ) : Prop := ∀ q, u ≤ q → q < v → t q = some (g q)

theorem On.mono {E : Type} {t : ℤ → Option E} {g : ℤ → E} {u v u' v' : ℤ} (h : On t g u v) (h1 : u ≤ u') (h2 : v' ≤ v) :
    On t g u' v' := fun q a b => h q (by omega) (by omega)

theorem On.at {E : Type} {l : List E} {o : ℤ} {g : ℤ → E} {u : ℤ} {m : ℕ} (hm : 0 < m)
    (h : On (fun q => gz l (q + o)) g u (u + m)) : 0 ≤ u + o ∧ At l (u + o).toNat g u m := by
  have h0 := (gz_lt l (h u le_rfl (by omega))).1
  refine ⟨h0, fun k hk => ?_⟩
  have := h (u + k) (by omega) (by omega)
  simp only at this
  rw [gz_nn l (by omega)] at this
  rw [← this]; congr 1; omega

variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- Exchange. -/
theorem Rules.xz (R : Rules S n) {a b a' b' : G} {g : ℤ → S.E} (hg : Lin S g) {x o o' : ℤ} {m : ℕ}
    (hm : 7 * per g ≤ m) (h1 : On (fun q => gz (S.path a b) (q + o)) g x (x + m))
    (h2 : On (fun q => gz (S.path a' b') (q + o')) g x (x + m)) :
    (∀ q < x + m, gz (S.path a b') (q + o) = gz (S.path a b) (q + o)) ∧
    (∀ q ≥ x, gz (S.path a b') (q + o) = gz (S.path a' b') (q + o')) := by
  have hp := hg.pos
  obtain ⟨p1, a1⟩ := h1.at (by omega)
  obtain ⟨p2, a2⟩ := h2.at (by omega)
  have e := R.ex hg hm a1 a2
  have l1 := a1.len (by omega)
  have l2 := a2.len (by omega)
  have first : ∀ q < x + m, gz (S.path a b') (q + o) = gz (S.path a b) (q + o) := by
    intro q hq
    by_cases h0 : q + o < 0
    · rw [gz_neg _ h0, gz_neg _ h0]
    · rw [gz_nn _ (by omega), gz_nn _ (by omega), e, List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt (by omega)]
  refine ⟨first, fun q hq => ?_⟩
  by_cases h3 : q < x + m
  · rw [first q h3]; exact (h1 q hq h3).trans (h2 q hq h3).symm
  · rw [gz_nn _ (by omega), gz_nn _ (by omega), e, List.getElem?_append_right (by simp; omega),
      List.getElem?_drop]
    congr 1; simp only [List.length_take]; omega

/-- Two paths with the same start that share a block. -/
theorem Rules.sz (R : Rules S n) {a b b' : G} {g : ℤ → S.E} (hg : Lin S g) {x o o' : ℤ} {m : ℕ}
    (hm : 7 * per g ≤ m) (h1 : On (fun q => gz (S.path a b) (q + o)) g x (x + m))
    (h2 : On (fun q => gz (S.path a b') (q + o')) g x (x + m)) :
    o = o' ∧ ∀ q < x + m, gz (S.path a b) (q + o) = gz (S.path a b') (q + o) := by
  have hp := hg.pos
  obtain ⟨p1, a1⟩ := h1.at (by omega)
  obtain ⟨p2, a2⟩ := h2.at (by omega)
  have e := (R.same_start hg hm a1 a2).1
  have e : o = o' := by omega
  subst e
  exact ⟨rfl, fun q hq => ((R.xz hg hm h1 h2).1 q hq).symm⟩

/-- Two paths with the same end that share a block. -/
theorem Rules.ez (R : Rules S n) {a a' b : G} {g : ℤ → S.E} (hg : Lin S g) {x o o' : ℤ} {m : ℕ}
    (hm : 7 * per g ≤ m) (h1 : On (fun q => gz (S.path a b) (q + o)) g x (x + m))
    (h2 : On (fun q => gz (S.path a' b) (q + o')) g x (x + m)) :
    ∀ q ≥ x, gz (S.path a b) (q + o) = gz (S.path a' b) (q + o') := (R.xz hg hm h1 h2).2

/-- Two blocks of one line on a path. -/
theorem Rules.bz (R : Rules S n) {a b : G} {g : ℤ → S.E} (hg : Lin S g) {x x' o o' : ℤ} {m m' : ℕ}
    (hm : 7 * per g ≤ m) (hm' : 7 * per g ≤ m') (h1 : On (fun q => gz (S.path a b) (q + o)) g x (x + m))
    (h2 : On (fun q => gz (S.path a b) (q + o')) g x' (x' + m')) :
    o = o' ∧ On (fun q => gz (S.path a b) (q + o)) g x (x' + m') := by
  have hp := hg.pos
  obtain ⟨p1, a1⟩ := h1.at (by omega)
  obtain ⟨p2, a2⟩ := h2.at (by omega)
  obtain ⟨e1, e2⟩ := R.between hg hm hm' a1 a2
  have e : o = o' := by omega
  subst e
  refine ⟨rfl, fun q hq hq' => ?_⟩
  have := e2 (q + o).toNat (by omega) (by omega)
  simp only; rw [gz_nn _ (by omega), this]; congr 2; omega

theorem gz_rev (a b : G) (q : ℤ) :
    gz (S.path b a) q = (gz (S.path a b) ((S.path a b).length - 1 - q)).map S.inv := by
  by_cases h0 : q < 0
  · rw [gz_neg _ h0, gz_ge _ (by omega)]; rfl
  by_cases h1 : (S.path a b).length ≤ q
  · rw [gz_neg (S.path a b) (by omega), gz_ge]; · rfl
    rw [S.rev_path a b]; simpa using h1
  · rw [gz_nn _ (by omega), gz_nn _ (by omega), S.rev_path a b, List.getElem?_reverse (by simp; omega),
      List.getElem?_map]
    congr 2; simp only [List.length_map]; omega

theorem len_rev (a b : G) : (S.path b a).length = (S.path a b).length := by rw [S.rev_path a b]; simp

theorem On.rv {a b : G} {o : ℤ} {g : ℤ → S.E} {u v : ℤ} (h : On (fun q => gz (S.path a b) (q + o)) g u v) :
    On (fun q => gz (S.path b a) (q + ((S.path a b).length - o))) (rvl g) (-v) (-u) := by
  intro q h1 h2
  simp only
  rw [gz_rev a b, show ((S.path a b).length : ℤ) - 1 - (q + ((S.path a b).length - o)) = (-1 - q) + o by ring]
  have := h (-1 - q) (by omega) (by omega)
  simp only at this; rw [this]; rfl

theorem Rules.fz_cut (R : Rules S n) {a b : G} (z : G) {g : ℤ → S.E} (hg : Lin S g) {x o : ℤ} {m : ℕ}
    (hm : 15 * per g ≤ m) {d l : ℤ} (hc : x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + m ∧ l ≤ x + m)
    (h1 : On (fun q => gz (S.path a b) (q + o)) g x (x + m)) :
    (∀ q < d, gz (S.path a z) (q + o) = gz (S.path a b) (q + o)) ∨
    (∃ o' : ℤ, (S.path z b).length - o' = (S.path a b).length - o ∧
      ∀ q ≥ l, gz (S.path z b) (q + o') = gz (S.path a b) (q + o)) := by
  have hp := hg.pos
  obtain ⟨p1, a1⟩ := h1.at (by omega)
  have l1 := a1.len (by omega)
  rcases R.fk_cut z hg hm a1 (j := (d - x).toNat) (l := (l - x).toNat) (by omega) with h | ⟨d', h2, h3, h4⟩
  · left; intro q hq
    by_cases h0 : q + o < 0
    · rw [gz_neg _ h0, gz_neg _ h0]
    · rw [gz_nn _ (by omega), gz_nn _ (by omega)]; exact h _ (by omega)
  · right
    refine ⟨o + d', by omega, fun q hq => ?_⟩
    have := h4 (q + o).toNat (by omega)
    rw [gz_nn _ (by omega), gz_nn _ (by omega), ← this]; congr 1; omega

/-- The fork rule. -/
theorem Rules.fz (R : Rules S n) {a b : G} (z : G) {g : ℤ → S.E} (hg : Lin S g) {x o : ℤ} {m : ℕ}
    (hm : 15 * per g ≤ m) (h1 : On (fun q => gz (S.path a b) (q + o)) g x (x + m)) :
    (∀ q < x, gz (S.path a z) (q + o) = gz (S.path a b) (q + o)) ∨
    (∃ o' : ℤ, (S.path z b).length - o' = (S.path a b).length - o ∧
      ∀ q ≥ x + m, gz (S.path z b) (q + o') = gz (S.path a b) (q + o)) := by
  have hp := hg.pos
  obtain ⟨p1, a1⟩ := h1.at (by omega)
  have l1 := a1.len (by omega)
  rcases R.fk z hg hm a1 with h | ⟨d, h2, h3, h4⟩
  · left; intro q hq
    by_cases h0 : q + o < 0
    · rw [gz_neg _ h0, gz_neg _ h0]
    · rw [gz_nn _ (by omega), gz_nn _ (by omega)]; exact h _ (by omega)
  · right
    refine ⟨o + d, by omega, fun q hq => ?_⟩
    have := h4 (q + o).toNat (by omega)
    rw [gz_nn _ (by omega), gz_nn _ (by omega), ← this]; congr 1; omega

theorem gz_smul (g a b : G) (q : ℤ) : gz (S.path (g * a) (g * b)) q = (gz (S.path a b) q).map (fun e => g • e) := by
  unfold gz; split
  · exact smul_getElem? g a b _
  · rfl

/-- A line is not a shift of itself, and not a shift of its reverse. -/
theorem Rules.noshift (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) {c x : ℤ}
    (h : ∀ q, x ≤ q → q < x + 7 * per f → f (q + c) = f q) : c = 0 := by
  have hp := hf.pos
  obtain ⟨a, b, hs⟩ := hf.occ (min x (x + c)) (7 * per f + c.natAbs)
  obtain ⟨p, h1⟩ := infix_at hs
  have key : On (fun q => gz (S.path a b) (q + (p - min x (x + c)))) f (min x (x + c)) (min x (x + c) + (7 * per f + c.natAbs : ℕ)) := by
    intro q hq hq'
    have := h1 (q - min x (x + c)).toNat (by omega)
    simp only; rw [gz_nn _ (by omega)]
    rw [show (q + (p - min x (x + c))).toNat = p + (q - min x (x + c)).toNat by omega, this]; congr 2; omega
  have k1 : On (fun q => gz (S.path a b) (q + (p - min x (x + c)))) f x (x + (7 * per f : ℕ)) :=
    key.mono (by omega) (by omega)
  have k2 : On (fun q => gz (S.path a b) (q + (c + (p - min x (x + c))))) f x (x + (7 * per f : ℕ)) := by
    intro q hq hq'
    have := key (q + c) (by omega) (by omega)
    simp only at this ⊢; rw [← h q hq (by push_cast at hq'; exact hq'), ← this]; congr 1; ring
  have := (R.bz hf le_rfl le_rfl k1 k2).1; omega

theorem Rules.noflip (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) (c x : ℤ)
    (h : ∀ q, x ≤ q → q < x + 7 * per f → f (q + c) = rvl f q) : False := by
  have hp := hf.pos
  set y := -1 - (x + 7 * per f - 1) with hy
  -- f on [x+c, x+c+7r) equals the reverse of f on [y, y+7r)
  obtain ⟨a, b, hs⟩ := hf.occ (min y (x + c)) (7 * per f + (y - (x + c)).natAbs)
  obtain ⟨p, h1⟩ := infix_at hs
  have k1 : At (S.path a b) (p + (y - min y (x + c)).toNat) f y (7 * per f) := by
    have := h1.mono (y - min y (x + c)).toNat (7 * per f) (by omega)
    rwa [show min y (x + c) + ((y - min y (x + c)).toNat : ℤ) = y by omega] at this
  have k2 : At (S.path a b) (p + ((x + c) - min y (x + c)).toNat) f (x + c) (7 * per f) := by
    have := h1.mono ((x + c) - min y (x + c)).toNat (7 * per f) (by omega)
    rwa [show min y (x + c) + (((x + c) - min y (x + c)).toNat : ℤ) = x + c by omega] at this
  refine R.norev hf le_rfl k1 (i' := p + ((x + c) - min y (x + c)).toNat) (fun k hk => ?_)
  rw [k2 k hk]; congr 1
  have := h (x + k) (by omega) (by omega)
  rw [show x + c + (k : ℤ) = x + k + c by ring, this]
  simp only [rvl_apply]; congr 2; push_cast; omega

/-- No arc of a line `f` lies on another line in both directions. -/
theorem Rules.norev' (R : Rules S n) {f X : ℤ → S.E} (hf : Lin S f) (hX : Lin S X) {a y c c' : ℤ} (hy : y = a + 7 * per f)
    (h1 : ∀ q, a ≤ q → q < y → f q = X (q + c)) (h2 : ∀ q, a ≤ q → q < y → f q = rvl X (q + c')) : False := by
  have hp := hf.pos
  subst hy
  set x₁ := a + c with e1
  set x₂ := -a - 7 * per f - c' with e2
  obtain ⟨u, v, hs⟩ := hX.occ (min x₁ x₂) (7 * per f + (x₁ - x₂).natAbs)
  obtain ⟨p, h⟩ := infix_at hs
  have k : ∀ q, min x₁ x₂ ≤ q → q < min x₁ x₂ + (7 * per f + (x₁ - x₂).natAbs : ℕ) → (S.path u v)[p + (q - min x₁ x₂).toNat]? = some (X q) := fun q q1 q2 => by
    rw [h (q - min x₁ x₂).toNat (by omega)]; congr 2; omega
  have k1 : At (S.path u v) (p + (x₁ - min x₁ x₂).toNat) f a (7 * per f) := fun i hi => by
    have := k (x₁ + i) (by omega) (by omega)
    rw [show p + (x₁ - min x₁ x₂).toNat + i = p + (x₁ + i - min x₁ x₂).toNat by omega, this, h1 _ (by omega) (by omega)]; congr 2; omega
  refine R.norev hf le_rfl k1 (i' := p + (x₂ - min x₁ x₂).toNat) (fun i hi => ?_)
  have := k (x₂ + i) (by omega) (by omega)
  rw [show p + (x₂ - min x₁ x₂).toNat + i = p + (x₂ + i - min x₁ x₂).toNat by omega, this, rvl_apply, h2 _ (by push_cast; omega) (by push_cast; omega),
    rvl_apply, S.inv_inv]
  congr 2; push_cast; omega

end EB
