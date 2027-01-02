import InfiniteBurnside.Even.Runs

/-! The path from a point to the positive end of a line. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- Two paths with the same start that share a block agree up to its end. -/
theorem Rules.same_start (R : Rules S n) {a b b' : G} {f : ℤ → S.E} (hf : Lin S f) {c : ℤ} {m i i' : ℕ}
    (hm : 7 * per f ≤ m) (h1 : At (S.path a b) i f c m) (h2 : At (S.path a b') i' f c m) :
    i = i' ∧ ∀ k < i + m, (S.path a b)[k]? = (S.path a b')[k]? := by
  have hp := hf.pos
  have l1 := h1.len (by omega)
  have e := R.ex hf hm h1 h2
  have h3 : At (S.path a b') i f c m := h1.of_ex (le_refl _) l1 _ e
  have hi := R.uniq hf hm h3 h2
  refine ⟨hi, fun k hk => ?_⟩
  rw [e, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk]

theorem Rules.fk_cut (R : Rules S n) {a b : G} (z : G) {f : ℤ → S.E} (hf : Lin S f)
    {c : ℤ} {m i j l : ℕ} (hm : 15 * per f ≤ m) (h1 : At (S.path a b) i f c m)
    (hj : j + 4 * per f ≤ l ∧ 8 * per f ≤ l ∧ j + 8 * per f ≤ m ∧ l ≤ m) :
    (∀ k < i+j, (S.path a z)[k]? = (S.path a b)[k]?) ∨
    (∃ d : ℤ, 0 ≤ (i+l : ℕ) + d ∧ (S.path z b).length = (S.path a b).length + d ∧
      ∀ k : ℕ, i+l ≤ k → (S.path z b)[(k + d).toNat]? = (S.path a b)[k]?) := by
  have hp := hf.pos
  have l1 := h1.len (by omega)
  rcases R.cut z hf hm h1 hj with ⟨V, h⟩ | ⟨U, h⟩
  · left; intro k hk
    rw [← h, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hk]
  · right
    have hl : (S.path z b).length = U.length + ((S.path a b).length - (i+l)) := by rw [← h]; simp
    refine ⟨(U.length : ℤ) - (i+l : ℕ), by omega, by omega, fun k hk => ?_⟩
    rw [← h, List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

theorem Rules.fk (R : Rules S n) {a b : G} (z : G) {f : ℤ → S.E} (hf : Lin S f) {c : ℤ} {m i : ℕ}
    (hm : 15 * per f ≤ m) (h1 : At (S.path a b) i f c m) :
    (∀ k < i, (S.path a z)[k]? = (S.path a b)[k]?) ∨
    (∃ d : ℤ, 0 ≤ (i + m : ℕ) + d ∧ (S.path z b).length = (S.path a b).length + d ∧
      ∀ k : ℕ, i + m ≤ k → (S.path z b)[(k + d).toNat]? = (S.path a b)[k]?) := by
  rcases R.fk_cut z hf hm h1 (j := 0) (l := m) (by omega) with h | ⟨d, d1,d2,d3⟩
  · exact Or.inl (fun k hk => h k (by omega))
  · exact Or.inr ⟨d, by omega, d2, fun k hk => d3 k (by omega)⟩

/-- Data of the path from `a` to the positive end of `f`: the edges `e`, and from place `p` on it runs on `f`,
starting with index `i`. -/
def IsOut (f : ℤ → S.E) (a : G) (e : ℕ → S.E) (p : ℕ) (i : ℤ) : Prop :=
  (∀ j : ℕ, e (p + j) = f (i + j)) ∧
  ∀ j : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ j' ≤ j, (S.path a (sh f ^ k))[j']? = some (e j')

theorem smul_getElem? (g : G) (a b : G) (k : ℕ) :
    (S.path (g * a) (g * b))[k]? = ((S.path a b)[k]?).map (fun e => g • e) := by
  rw [S.smul_path, List.getElem?_map]

theorem At.sh {f : ℤ → S.E} (hf : Lin S f) {a b : G} {c : ℤ} {m i : ℕ} (h : At (S.path a b) i f c m) (q : ℕ) :
    At (S.path (EB.sh f ^ q * a) (EB.sh f ^ q * b)) i f (c + q * per f) m := by
  intro k hk
  rw [smul_getElem?, h k hk]
  simp only [Option.map_some, Option.some.injEq]
  have := hf.sh_zpow q (c + k); rw [zpow_natCast] at this; rw [this]; congr 1; ring

theorem exists_out (R : Rules S n) {f : ℤ → S.E} (hf : Lin S f) (a : G) : ∃ e p i, IsOut f a e p i := by
  have hp := hf.pos
  set r := per f with hr
  -- a path with a long piece of f
  obtain ⟨a₀, b₀, hs⟩ := hf.occ 0 (15 * r)
  obtain ⟨p₀, h0⟩ := infix_at hs
  have l0 := h0.len (by omega)
  -- the path from a₀ to the translate of b₀
  have far0 : ∀ k : ℕ, At (S.path a₀ (sh f ^ k * b₀)) p₀ f 0 (k * r + 15 * r) := by
    intro k
    obtain ⟨a', b', hs'⟩ := hf.occ 0 (k * r + 15 * r)
    obtain ⟨p', h'⟩ := infix_at hs'
    have h1 : At (S.path a' b') p' f 0 (15 * r) := by simpa using h'.mono 0 (15 * r) (by omega)
    have h2 : At (S.path a' b') (p' + k * r) f (0 + (k * r : ℕ)) (15 * r) := h'.mono (k * r) (15 * r) (by omega)
    have h3 := h0.sh hf k
    have e1 := R.ex hf (by omega) h0 h1
    have l' := h'.len (by omega)
    -- path a₀ b' contains the long piece
    have h4 : At (S.path a₀ b') p₀ f 0 (k * r + 15 * r) := by
      intro j hj
      by_cases hj1 : j < 15 * r
      · rw [e1, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega)]; exact h0 j hj1
      · rw [e1, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        have := h' j hj
        rw [← this]; congr 1; simp only [List.length_take]; omega
    have h5 : At (S.path a₀ b') (p₀ + k * r) f (0 + (k * r : ℕ)) (15 * r) := h4.mono (k * r) (15 * r) (by omega)
    have h3' : At (S.path (sh f ^ k * a₀) (sh f ^ k * b₀)) p₀ f (0 + (k * r : ℕ)) (15 * r) := by
      push_cast; exact h3
    have e2 := R.ex hf (by omega) h5 h3'
    have l4 := h4.len (by omega)
    exact h4.of_ex (i := p₀) (m := k * r + 15 * r) (by omega) l4 _ (by rw [e2, Nat.add_assoc])
  -- the path from a to the translate of b₀
  set A := (S.path a₀ a).length with hA
  obtain ⟨p₁, h1⟩ : ∃ p₁ : ℕ, ∀ k : ℕ, A + 1 + 30 * r ≤ k * r →
      At (S.path a (sh f ^ k * b₀)) p₁ f ((A + 1 + 15 * r : ℕ) : ℤ) (k * r - (A + 1 + 15 * r)) := by
    have each : ∀ k : ℕ, A + 1 + 30 * r ≤ k * r → ∃ p₁ : ℕ,
        At (S.path a (sh f ^ k * b₀)) p₁ f ((A + 1 + 15 * r : ℕ) : ℤ) (k * r - (A + 1 + 15 * r)) := by
      intro k hk
      have hb : At (S.path a₀ (sh f ^ k * b₀)) (p₀ + (A + 1)) f (0 + ((A + 1 : ℕ) : ℤ)) (15 * r) :=
        (far0 k).mono (A + 1) (15 * r) (by omega)
      have lb := (far0 k).len (by omega)
      rcases R.fk a hf (le_refl _) hb with h | ⟨d, hd, hd2, h⟩
      · exfalso
        have e1 := h (p₀ + A) (by omega)
        rw [List.getElem?_eq_none (by omega)] at e1
        have := List.getElem?_eq_none_iff.mp e1.symm
        omega
      · refine ⟨((p₀ + (A + 1) + 15 * r : ℕ) + d).toNat, fun j hj => ?_⟩
        have e1 := h (p₀ + (A + 1) + 15 * r + j) (by omega)
        have e2 := far0 k (A + 1 + 15 * r + j) (by omega)
        rw [show p₀ + (A + 1 + 15 * r + j) = p₀ + (A + 1) + 15 * r + j by omega] at e2
        rw [e2] at e1
        rw [show ((p₀ + (A + 1) + 15 * r : ℕ) + d).toNat + j = (((p₀ + (A + 1) + 15 * r + j : ℕ) : ℤ) + d).toNat by omega, e1]
        congr 2; push_cast; ring
    have hk0 : A + 1 + 30 * r ≤ (A + 1 + 30) * r := by nlinarith
    obtain ⟨p₁, h1⟩ := each (A + 1 + 30) hk0
    refine ⟨p₁, fun k hk => ?_⟩
    obtain ⟨p₂, h2⟩ := each k hk
    have h1' : At (S.path a (sh f ^ (A + 1 + 30) * b₀)) p₁ f ((A + 1 + 15 * r : ℕ) : ℤ) (15 * r) := by
      simpa using h1.mono 0 (15 * r) (by omega)
    have h2' : At (S.path a (sh f ^ k * b₀)) p₂ f ((A + 1 + 15 * r : ℕ) : ℤ) (15 * r) := by
      simpa using h2.mono 0 (15 * r) (by omega)
    rw [(R.same_start hf (by omega) h1' h2').1]; exact h2
  set B := (S.path 1 b₀).length with hB
  -- now from a to the translate of 1
  have h2 : ∀ j k : ℕ, A + 1 + 30 * r + j + B + 1 ≤ k * r →
      ∀ x < p₁ + j, (S.path a (sh f ^ k))[x]? = (S.path a (sh f ^ k * b₀))[x]? := by
    intro j k hk x hx
    have hb := (h1 k (by omega)).mono j (15 * r) (by omega)
    have lb := (h1 k (by omega)).len (by omega)
    rcases R.fk (sh f ^ k) hf (le_refl _) hb with h | ⟨d, hd, hd2, h⟩
    · exact h x hx
    · exfalso
      have : (S.path (sh f ^ k) (sh f ^ k * b₀)).length = B := by
        have := S.smul_path (sh f ^ k) 1 b₀; rw [mul_one] at this; rw [this]; simp [hB]
      omega
  -- stable prefixes
  have h3 : ∀ j k k' : ℕ, A + 1 + 30 * r + j ≤ k * r → A + 1 + 30 * r + j ≤ k' * r →
      ∀ x < p₁ + j, (S.path a (sh f ^ k * b₀))[x]? = (S.path a (sh f ^ k' * b₀))[x]? := by
    intro j k k' hk hk' x hx
    have a1 := (h1 k (by omega)).mono 0 (j + 15 * r) (by omega)
    have a2 := (h1 k' (by omega)).mono 0 (j + 15 * r) (by omega)
    exact (R.same_start hf (by omega) a1 a2).2 x (by omega)
  -- define the limit
  let κ : ℕ → ℕ := fun j => A + 1 + 30 + j + B + 3
  have hκ : ∀ j, A + 1 + 30 * r + j + B + 1 ≤ κ j * r := fun j => by simp only [κ]; nlinarith
  have hκ2 : ∀ j, A + 1 + 30 * r + (j + 1) + B + 1 ≤ κ j * r := fun j => by simp only [κ]; nlinarith
  have hsome : ∀ j, ∃ e, (S.path a (sh f ^ κ j))[p₁ + j]? = some e := fun j => by
    have := h2 (j + 1) (κ (j + 1)) (hκ _) (p₁ + j) (by omega)
    have h5 := h2 (j + 1) (κ (j + 1)) (hκ _) (p₁ + j) (by omega)
    rw [h2 (j + 1) (κ j) (by simp only [κ]; nlinarith) (p₁ + j) (by omega), h1 (κ j) (by have := hκ j; omega) j (by have := hκ j; omega)]
    exact ⟨_, rfl⟩
  have hall : ∀ x, ∃ e, (S.path a (sh f ^ κ x))[x]? = some e := fun x => by
    have := h2 (x + 1) (κ x) (by simp only [κ]; nlinarith) x (by omega)
    rw [this]
    have l1 := (h1 (κ x) (by have := hκ x; omega)).len (by have := hκ x; omega)
    have := hκ x
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  choose e he using hall
  refine ⟨e, p₁, ((A + 1 + 15 * r : ℕ) : ℤ), fun j => ?_, fun j => ⟨κ j, fun k hk j' hj' => ?_⟩⟩
  · have h6 := he (p₁ + j)
    rw [h2 (j + 1) (κ (p₁ + j)) (by simp only [κ]; nlinarith) (p₁ + j) (by omega),
      h1 (κ (p₁ + j)) (by have := hκ (p₁ + j); omega) j (by have := hκ (p₁ + j); omega)] at h6
    exact (Option.some.inj h6).symm
  · have hk1 : κ j * r ≤ k * r := Nat.mul_le_mul_right _ hk
    have hk2 := hκ j
    have hk3 := hκ j'
    have hk4 : κ j' ≤ κ j := by simp only [κ]; omega
    have hk5 := hκ2 j
    have hk6 := hκ2 j'
    rw [← he j', h2 (j' + 1) k (by omega) j' (by omega), h2 (j' + 1) (κ j') (by omega) j' (by omega)]
    exact h3 (j' + 1) k (κ j') (by omega) (by omega) j' (by omega)

end EB
