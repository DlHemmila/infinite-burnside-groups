import InfiniteBurnside.Even.PathSys

/-! No return, contact, current lines, markers. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

theorem Lin.block {f : ℤ → S.E} (h : Lin S f) (c : ℤ) {m : ℕ} (hm : 7 * per f ≤ m) : Blk S (seg f c m) :=
  ⟨f, c, m, h, rfl, hm⟩

/-- Exchange, in terms of positions. -/
theorem Rules.ex (R : Rules S n) {a b a' b' : G} {f : ℤ → S.E} (hf : Lin S f) {c : ℤ} {m i i' : ℕ}
    (hm : 7 * per f ≤ m) (h1 : At (S.path a b) i f c m) (h2 : At (S.path a' b') i' f c m) :
    S.path a b' = (S.path a b).take (i + m) ++ (S.path a' b').drop (i' + m) := by
  have hp := hf.pos
  have l1 := h1.len (by omega)
  have l2 := h2.len (by omega)
  have e1 := h1.split (by omega)
  have e2 := h2.split (by omega)
  have := R.exch (hf.block c hm) e1 e2
  rw [this]
  congr 1
  have e3 : (S.path a b).take (i + m) = ((S.path a b).take i ++ seg f c m ++ (S.path a b).drop (i + m)).take (i + m) := by
    rw [← e1]
  rw [e3, List.take_left']; simp; omega

theorem At.of_ex {l l' : List S.E} {i m : ℕ} {f : ℤ → S.E} {c : ℤ} {j k : ℕ} (h : At l j f c k) (hj : j + k ≤ i + m)
    (hl : i + m ≤ l.length) (r : List S.E) (e : l' = l.take (i + m) ++ r) : At l' j f c k := by
  intro x hx
  rw [e, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
  exact h x hx

theorem Rules.uniq (R : Rules S n) {a b : G} {f : ℤ → S.E} (hf : Lin S f) {c : ℤ} {m i i' : ℕ}
    (hm : 7 * per f ≤ m) (h1 : At (S.path a b) i f c m) (h2 : At (S.path a b) i' f c m) : i = i' := by
  have hp := hf.pos
  have e := congrArg List.length (R.ex hf hm h1 h2)
  have l1 := h1.len (by omega)
  have l2 := h2.len (by omega)
  simp only [List.length_append, List.length_take, List.length_drop] at e
  omega

theorem At.rev {a b : G} {f : ℤ → S.E} {c : ℤ} {m i : ℕ} (h : At (S.path a b) i f c m)
    (hl : i + m ≤ (S.path a b).length) :
    At (S.path b a) ((S.path a b).length - i - m) (rvl f) (-c - m) m := by
  intro k hk
  rw [S.rev_path a b, List.getElem?_reverse (by simp; omega)]
  simp only [List.length_map, List.getElem?_map]
  have := h (m - 1 - k) (by omega)
  rw [show (S.path a b).length - 1 - ((S.path a b).length - i - m + k) = i + (m - 1 - k) by omega, this]
  simp only [Option.map_some, rvl_apply, Option.some.injEq]; congr 2
  push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + k ≤ m by omega)]; ring

theorem Rules.norev (R : Rules S n) {a b : G} {f : ℤ → S.E} (hf : Lin S f) {c : ℤ} {m i i' : ℕ}
    (hm : 7 * per f ≤ m) (h1 : At (S.path a b) i f c m) (h2 : At (S.path a b) i' (rvl f) (-c - m) m) : False := by
  have hp := hf.pos
  have l1 := h1.len (by omega)
  have l2 := h2.len (by omega)
  have h3 := h2.rev l2
  rw [rvl_rvl, show -(-c - (m : ℤ)) - m = c by ring] at h3
  have e := R.ex hf hm h1 h3
  rw [S.path_self] at e
  have := congrArg List.length e
  simp only [List.length_nil, List.length_append, List.length_take] at this
  omega

/-- Two blocks of one line on a path: the whole piece between them lies on the line. -/
theorem Rules.between (R : Rules S n) {a b : G} {f : ℤ → S.E} (hf : Lin S f) {c c' : ℤ} {m m' i i' : ℕ}
    (hm : 7 * per f ≤ m) (hm' : 7 * per f ≤ m')
    (h1 : At (S.path a b) i f c m) (h2 : At (S.path a b) i' f c' m') :
    c' - c = i' - i ∧ ∀ x : ℕ, i ≤ x → x < i' + m' → (S.path a b)[x]? = some (f (c + (x - i))) := by
  have hp := hf.pos
  obtain ⟨a', b', hs⟩ := hf.occ (min c c') ((max c c' - min c c').toNat + m + m')
  obtain ⟨p, hp'⟩ := infix_at hs
  have hc : At (S.path a' b') (p + (c - min c c').toNat) f c m := by
    have := hp'.mono (c - min c c').toNat m (by omega)
    rwa [show min c c' + ((c - min c c').toNat : ℤ) = c by omega] at this
  have hc' : At (S.path a' b') (p + (c' - min c c').toNat) f c' m' := by
    have := hp'.mono (c' - min c c').toNat m' (by omega)
    rwa [show min c c' + ((c' - min c c').toNat : ℤ) = c' by omega] at this
  have e1 := R.ex hf hm hc h1
  have e2 := R.ex hf hm' hc' h2
  have l1 := h1.len (by omega)
  have l2 := h2.len (by omega)
  have l3 := hc.len (by omega)
  have l4 := hc'.len (by omega)
  have ee := congrArg List.length (e1.symm.trans e2)
  simp only [List.length_append, List.length_take, List.length_drop] at ee
  have hd : c' - c = i' - i := by omega
  refine ⟨hd, fun x hx hx' => ?_⟩
  by_cases hxm : x < i + m
  · have := h1 (x - i) (by omega)
    rw [show i + (x - i) = x by omega] at this; rw [this]; congr 2; omega
  -- read the path a' b at the place that corresponds to x
  have g1 : (S.path a' b)[p + (c - min c c').toNat + (x - i)]? = (S.path a b)[x]? := by
    rw [e1, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 1; simp only [List.length_take]; omega
  have g2 : (S.path a' b)[p + (c - min c c').toNat + (x - i)]? = (S.path a' b')[p + (c - min c c').toNat + (x - i)]? := by
    rw [e2, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]
  rw [← g1, g2]
  have := hp' ((c - min c c').toNat + (x - i)) (by omega)
  rw [show p + ((c - min c c').toNat + (x - i)) = p + (c - min c c').toNat + (x - i) by omega] at this
  rw [this]; congr 2; push_cast [Nat.cast_sub hx]; omega

/-! Contact. -/
def Agree {E : Type} (f g : ℤ → E) (a b : ℤ) : Prop := ∀ i, a ≤ i → i < b → f i = g i

theorem Agree.symm {E : Type} {f g : ℤ → E} {a b : ℤ} (h : Agree f g a b) : Agree g f a b :=
  fun i h1 h2 => (h i h1 h2).symm
theorem Agree.mono {E : Type} {f g : ℤ → E} {a b a' b' : ℤ} (h : Agree f g a b) (ha : a ≤ a') (hb : b' ≤ b) :
    Agree f g a' b' := fun i h1 h2 => h i (by omega) (by omega)

theorem Rules.contact (R : Rules S n) {f g : ℤ → S.E} (hf : Lin S f) (hg : Lin S g) {a b : ℤ}
    (h : Agree f g a b) (hl : a + 7 * per f + per g ≤ b) : f = g := by
  have pf := hf.pos
  have pg := hg.pos
  set u : G := sh f with hu
  set v : G := sh g with hv
  set r : ℤ := ((per f : ℕ) : ℤ) with hr
  set s : ℤ := ((per g : ℕ) : ℤ) with hs
  have uf : ∀ i, u • f i = f (i + r) := hf.sh_spec
  have vg : ∀ i, v • g i = g (i + s) := hg.sh_spec
  have key : ∀ j, a ≤ j → j < b - r - s → (u * v) • f j = f (j + r + s) ∧ (v * u) • f j = f (j + r + s) := by
    intro j h1 h2
    constructor
    · rw [mul_smul, h j h1 (by omega), vg, ← h (j + s) (by omega) (by omega), uf]; congr 1; ring
    · rw [mul_smul, uf, h (j + r) (by omega) (by omega), vg, ← h (j + r + s) (by omega) (by omega)]
  have c1 : ∀ i, ((v * u)⁻¹ * (u * v)) • f i = f i := by
    refine R.six hf _ a (fun i h1 h2 => ?_)
    have := key i h1 (by omega)
    rw [mul_smul, this.1, ← this.2, inv_smul_smul]
  have c2 : ∀ i, ((u * v) * (v * u)⁻¹) • f i = f i := by
    refine R.six hf _ (a + r + s) (fun i h1 h2 => ?_)
    have := key (i - r - s) (by omega) (by omega)
    rw [show i - r - s + r + s = i by ring] at this
    rw [mul_smul]
    have h3 : (v * u)⁻¹ • f i = f (i - r - s) := by rw [inv_smul_eq_iff, this.2]
    rw [h3, this.1]
  have c1' : ∀ i, (u * v) • f i = (v * u) • f i := fun i => by
    have := c1 i; rw [mul_smul, inv_smul_eq_iff] at this; exact this
  have uf' : ∀ i, u⁻¹ • f i = f (i - r) := fun i => by rw [inv_smul_eq_iff, uf]; congr 1; ring
  have vg' : ∀ i, v⁻¹ • g i = g (i - s) := fun i => by rw [inv_smul_eq_iff, vg]; congr 1; ring
  have ext : ∀ k : ℕ, ∀ i, a - k ≤ i → i < b + k → f i = g i := by
    intro k
    induction k with
    | zero => intro i h1 h2; exact h i (by simpa using h1) (by simpa using h2)
    | succ k ih =>
      intro i h1 h2
      push_cast at h1 h2
      by_cases h3 : a - k ≤ i ∧ i < b + k
      · exact ih i h3.1 h3.2
      by_cases h4 : i < a - k
      · have e1 : f i = u⁻¹ • g (i + r) := by
          rw [← ih (i + r) (by omega) (by omega), uf']; congr 1; ring
        have e2 : g (i + r) = v⁻¹ • f (i + r + s) := by
          rw [ih (i + r + s) (by omega) (by omega), vg']; congr 1; ring
        have e3 : g i = v⁻¹ • f (i + s) := by rw [ih (i + s) (by omega) (by omega), vg']; congr 1; ring
        have e4 : f (i + s) = u⁻¹ • f (i + r + s) := by rw [uf']; congr 1; ring
        rw [e1, e2, e3, e4, ← mul_smul, ← mul_smul, ← mul_inv_rev, ← mul_inv_rev]
        have := c2 (i + r + s)
        rw [mul_smul] at this
        symm; rw [inv_smul_eq_iff]; exact this.symm
      · have e1 : f i = u • g (i - r) := by rw [← ih (i - r) (by omega) (by omega), uf]; congr 1; ring
        have e2 : g (i - r) = v • f (i - r - s) := by
          rw [ih (i - r - s) (by omega) (by omega), vg]; congr 1; ring
        have e3 : g i = v • f (i - s) := by rw [ih (i - s) (by omega) (by omega), vg]; congr 1; ring
        have e4 : f (i - s) = u • f (i - r - s) := by rw [uf]; congr 1; ring
        rw [e1, e2, e3, e4, ← mul_smul, ← mul_smul]; exact c1' _
  funext i
  exact ext ((i - a).natAbs + 1) i (by omega) (by omega)

/-- Current lines: no block of a line with a shorter lap. -/
def Cur (S : PathSys G) (f : ℤ → S.E) : Prop :=
  Lin S f ∧ ∀ g, Lin S g → per g < per f → ∀ c, ¬ Agree f g c (c + 15 * per g)

theorem cur_eq (R : Rules S n) {f g : ℤ → S.E} (hf : Cur S f) (hg : Cur S g) {a b : ℤ} (h : Agree f g a b)
    (hl : a + 15 * per f ≤ b ∨ a + 15 * per g ≤ b) : f = g := by
  have pf := hf.1.pos
  have pg := hg.1.pos
  rcases lt_trichotomy (per f) (per g) with h1 | h1 | h1
  · by_cases h2 : a + 15 * per f ≤ b
    · exact absurd (h.symm.mono le_rfl h2) (hg.2 f hf.1 h1 a)
    · omega
  · exact R.contact hf.1 hg.1 h (by omega)
  · by_cases h2 : a + 15 * per g ≤ b
    · exact absurd (h.mono le_rfl h2) (hf.2 g hg.1 h1 a)
    · omega

theorem Cur.shf {f : ℤ → S.E} (h : Cur S f) (c : ℤ) : Cur S (shf f c) := by
  refine ⟨h.1.shf c, fun g hg hp d hd => ?_⟩
  rw [per_shf] at hp
  refine h.2 (EB.shf g (-c)) (hg.shf _) (by rwa [per_shf]) (d + c) (fun i h1 h2 => ?_)
  rw [per_shf] at h2
  have := hd (i - c) (by omega) (by omega)
  simp only [shf_apply] at this ⊢
  rw [show i - c + c = i by ring] at this; rw [this]; congr 1

theorem Cur.rvl {f : ℤ → S.E} (h : Cur S f) : Cur S (rvl f) := by
  refine ⟨h.1.rvl, fun g hg hp d hd => ?_⟩
  rw [per_rvl] at hp
  refine h.2 (EB.rvl g) hg.rvl (by rwa [per_rvl]) (-d - 15 * per g) (fun i h1 h2 => ?_)
  rw [per_rvl] at h2
  have := hd (-1 - i) (by omega) (by omega)
  simp only [rvl_apply] at this ⊢
  rw [← this, S.inv_inv]; congr 1; ring

theorem Cur.smul {f : ℤ → S.E} (h : Cur S f) (g : G) : Cur S (g • f) := by
  refine ⟨h.1.smul g, fun k hk hp d hd => ?_⟩
  rw [per_smul] at hp
  refine h.2 (g⁻¹ • k) (hk.smul _) (by rwa [per_smul]) d (fun i h1 h2 => ?_)
  rw [per_smul] at h2
  have := hd i h1 h2
  simp only [Pi.smul_apply] at this ⊢
  rw [← this, inv_smul_smul]

/-- Every line contains a block of a current line. -/
theorem exists_cur {f : ℤ → S.E} (R : Rules S n) (hf : Lin S f) :
    ∃ g c, Cur S g ∧ per g ≤ per f ∧ Agree g f c (c + 15 * per g) := by
  induction hp : per f using Nat.strong_induction_on generalizing f with
  | _ p ih =>
    by_cases hc : Cur S f
    · exact ⟨f, 0, hc, by omega, fun i _ _ => rfl⟩
    · have : ∃ g, Lin S g ∧ per g < per f ∧ ∃ c, Agree f g c (c + 15 * per g) := by
        by_contra hcon; push_neg at hcon
        exact hc ⟨hf, fun g hg h1 c => hcon g hg h1 c⟩
      obtain ⟨g, hg, h1, c, hag⟩ := this
      obtain ⟨k, d, hk, h2, hkg⟩ := ih (per g) (by omega) hg rfl
      -- move the block of k along g into the piece that lies on f
      have pk := hk.1.pos
      have pg := hg.pos
      have hlen : 8 * per k ≤ per g ∨ k = g := by
        by_contra hcon; push_neg at hcon
        exact hcon.2 (R.contact hk.1 hg hkg (by omega))
      rcases hlen with hlen | rfl
      swap
      · exact ⟨k, c, hk, by omega, fun i a b => (hag i a b).symm⟩
      obtain ⟨q, hq1, hq2⟩ : ∃ q : ℤ, c ≤ d + q * per g ∧ d + q * per g < c + per g := by
        refine ⟨-((d - c) / per g), ?_, ?_⟩
        · have := Int.emod_nonneg (d - c) (show (per g : ℤ) ≠ 0 by omega)
          have := Int.emod_add_mul_ediv (d - c) (per g); nlinarith
        · have := Int.emod_lt_of_pos (d - c) (show (0 : ℤ) < per g by omega)
          have := Int.emod_add_mul_ediv (d - c) (per g); nlinarith
      refine ⟨EB.shf ((sh g ^ q) • k) (-(q * per g)), d + q * per g, (hk.smul _).shf _, ?_, ?_⟩
      · rw [per_shf, per_smul]; omega
      · rw [per_shf, per_smul]
        intro i h3 h4
        have e := hkg (i - q * per g) (by omega) (by omega)
        simp only [shf_apply, Pi.smul_apply]
        rw [show i + -(q * (per g : ℤ)) = i - q * per g by ring, e, hg.sh_zpow,
          hag i (by omega) (by omega)]
        congr 1; ring

end EB
