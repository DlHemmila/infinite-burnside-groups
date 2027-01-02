import InfiniteBurnside.Even.Signal
import InfiniteBurnside.Even.ThueMorse

/-! The chain of an object and its reading. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- A line of a chain: the periods of the earlier lines, the place where it starts, the line, and its two values. -/
structure St (S : PathSys G) where
  h : List ℕ
  a : ℤ
  f : ℤ → S.E
  A : ℤ
  B : ℤ

/-- The number of earlier lines with the same period after the last one with a larger period. -/
def cnt (p : ℕ) (h : List ℕ) : ℕ := (h.takeWhile (· ≤ p)).count p

noncomputable def St.g (s : St S) : ℤ := if EWords.tm (cnt (per s.f) s.h) then 46 else 34
theorem St.g_cases (s : St S) : s.g = 34 ∨ s.g = 46 := by unfold St.g; split <;> simp

/-- `t` follows the line of `s` for `N` laps. -/
def lp (t : ℤ → Option S.E) (s : St S) (N : ℤ) : Prop := On t s.f s.a (s.a + N * per s.f)
def ps (t : ℤ → Option S.E) (s : St S) : Prop := lp t s s.g

theorem lp.mono {t : ℤ → Option S.E} {s : St S} {N M : ℤ} (h : lp t s N) (hM : M ≤ N) : lp t s M :=
  On.mono h le_rfl (by have := Int.mul_le_mul_of_nonneg_right hM (Int.natCast_nonneg (per s.f)); omega)
theorem ps.sig {t : ℤ → Option S.E} {s : St S} (h : ps t s) : lp t s 34 := lp.mono h (by rcases s.g_cases with h | h <;> omega)
theorem St.gm (s : St S) : s.g * per s.f = 34 * per s.f ∨ s.g * per s.f = 46 * per s.f := by
  rcases s.g_cases with h | h <;> rw [h] <;> simp

/-- The first signal after the place `r`. -/
def Nx (X : ℤ → S.E) (t : ℤ → Option S.E) (r a : ℤ) (f : ℤ → S.E) : Prop :=
  Sg X t f a ∧ r < a ∧ ∀ f' a', Sg X t f' a' → r < a' → a ≤ a'

/-- The link between a line of the chain and the next signal. `t'` belongs to the back end of this signal. -/
def Lk (t t' : ℤ → Option S.E) (s : St S) : Prop := (¬ ps t s ∧ ps t' s) ∨ (¬ lp t' s 34 ∧ ps t s)

noncomputable def St.nx (s : St S) (t : ℤ → Option S.E) (a : ℤ) (f : ℤ → S.E) : St S :=
  ⟨per s.f :: s.h, a, f, if ps t s then s.B else s.A, if ps t s then s.A else s.B⟩

noncomputable def St.ini (X : ℤ → S.E) (a : ℤ) (f : ℤ → S.E) : St S :=
  ⟨[], a, f, bt X (.nd f) + bt X (.nd (rvl f)), 2 * bt X (.nd f)⟩

/-- The chain of `z`. -/
inductive Ch (X : ℤ → S.E) (z : Obj S) : St S → Prop
  | ini (a : ℤ) (f : ℤ → S.E) : Nx X (Pi X z) (-1) a f → bt X (.nd f) ≠ bt X (.nd (rvl f)) → Ch X z (St.ini X a f)
  | nxt (s : St S) (a : ℤ) (f : ℤ → S.E) : Ch X z s → Nx X (Pi X z) s.a a f →
      Lk (Pi X z) (Pi X (.nd (rvl f))) s → Ch X z (s.nx (Pi X z) a f)

def Fi (X : ℤ → S.E) (z : Obj S) (s : St S) : Prop :=
  ∀ a f, Nx X (Pi X z) s.a a f → ¬ Lk (Pi X z) (Pi X (.nd (rvl f))) s

noncomputable def St.v (s : St S) (t : ℤ → Option S.E) : ℤ := if ps t s then s.A else s.B

/-- `v` is the reading of `z`. -/
def Rd (X : ℤ → S.E) (z : Obj S) (v : ℤ) : Prop :=
  (∃ s, Ch X z s ∧ Fi X z s ∧ v = s.v (Pi X z)) ∨ ((∀ s, ¬ Ch X z s) ∧ v = 2 * bt X z)

variable {X : ℤ → S.E} {t t' : ℤ → Option S.E} {f f' : ℤ → S.E} {a a' e r : ℤ} {z z' : Obj S} {s s' : St S}

theorem Nx.uniq (R : Rules S n) (h : Nx X t r a f) (h' : Nx X t r a' f') : a = a' ∧ f = f' := by
  have e1 := h.2.2 _ _ h'.1 h'.2.1
  have e2 := h'.2.2 _ _ h.1 h.2.1
  have : a = a' := by omega
  subst this; exact ⟨rfl, sg_eq R h.1 h'.1⟩

theorem Ch.sg (h : Ch X z s) : Sg X (Pi X z) s.f s.a := by cases h with
  | ini a f h _ => exact h.1
  | nxt s a f _ h _ => exact h.1

theorem Ch.eq (R : Rules S n) (h : Ch X z s) : ∀ {s'}, Ch X z s' → s.a = s'.a → s = s' := by
  induction h with
  | ini a f h h1 =>
    intro s' h' e
    cases h' with
    | ini a' f' k k1 => obtain ⟨rfl, rfl⟩ := h.uniq R k; rfl
    | nxt s a' f' k k1 k2 =>
      exfalso
      have := h.2.2 _ _ k.sg (by have := k.sg.nn; omega)
      have := k1.2.1
      simp only [St.ini, St.nx] at e; omega
  | nxt s a f h h1 h2 ih =>
    intro s' h' e
    cases h' with
    | ini a' f' k k1 =>
      exfalso
      have := k.2.2 _ _ h.sg (by have := h.sg.nn; omega)
      have := h1.2.1
      simp only [St.ini, St.nx] at e; omega
    | nxt s' a' f' k k1 k2 =>
      simp only [St.nx] at e
      have l1 := h1.2.1
      have l2 := k1.2.1
      have : s.a = s'.a := by
        rcases lt_trichotomy s.a s'.a with c | c | c
        · have := h1.2.2 _ _ k.sg c; omega
        · exact c
        · have := k1.2.2 _ _ h.sg c; omega
      have := ih k this
      subst this
      obtain ⟨rfl, rfl⟩ := h1.uniq R k1; rfl

theorem Ch.le (R : Rules S n) (h : Ch X z s) (hf : Fi X z s) {s' : St S} (h' : Ch X z s') : s'.a ≤ s.a := by
  induction h' with
  | ini a f k _ => exact k.2.2 _ _ h.sg (by have := h.sg.nn; omega)
  | nxt s' a f k k1 k2 ih =>
    rcases lt_or_eq_of_le ih with c | c
    · exact k1.2.2 _ _ h.sg c
    · have := k.eq R h c
      subst this; exact (hf _ _ k1 k2).elim

theorem Rd.uniq (R : Rules S n) {v v' : ℤ} (h : Rd X z v) (h' : Rd X z v') : v = v' := by
  rcases h with ⟨s, h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨s', k1, k2, k3⟩ | ⟨k1, k2⟩
  · have e1 := h1.le R h2 k1
    have e2 := k1.le R k2 h1
    have := h1.eq R k1 (by omega)
    subst this; rw [h3, k3]
  · exact (k1 _ h1).elim
  · exact (h1 _ k1).elim
  · rw [h2, k2]

theorem rd_exists (R : Rules S n) (hX : Cur S X) (hz : z.ck) (o : Off X z) : ∃ v, Rd X z v := by
  by_cases h : ∃ s, Ch X z s
  · obtain ⟨Q, hQ⟩ := sg_bd R hX hz o
    obtain ⟨s, h⟩ := h
    have key : ∀ m : ℕ, ∀ s, Ch X z s → (Q - s.a).toNat = m → ∃ s', Ch X z s' ∧ Fi X z s' := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
      intro s h hm
      by_cases hf : Fi X z s
      · exact ⟨s, h, hf⟩
      · unfold Fi at hf; push_neg at hf
        obtain ⟨a, f, h1, h2⟩ := hf
        have h3 := Ch.nxt s a f h h1 h2
        have := hQ _ _ h1.1
        exact ih _ (by have := h1.2.1; simp only [St.nx]; omega) _ h3 rfl
    obtain ⟨s', h1, h2⟩ := key _ s h rfl
    exact ⟨_, Or.inl ⟨s', h1, h2, rfl⟩⟩
  · push_neg at h; exact ⟨_, Or.inr ⟨h, rfl⟩⟩

/-! Transfer to an object whose common end agrees for a while. -/
theorem run_tr (R : Rules S n) (ht : ∀ q < e, t' q = t q) (h : Sg X t f a) (h' : Sg X t f' a') (hl : a < a')
    (he : a' + 34 * per f' ≤ e) (y : ℤ) : On t' f a y ↔ On t f a y := by
  have p' := h'.1.1.pos
  constructor
  · intro h1
    by_contra hc
    have : e < y := by
      by_contra hy; exact hc (fun q h2 h3 => by rw [← ht q (by omega)]; exact h1 q h2 h3)
    have := (sg_two R h h' hl (e := e) (fun q h2 h3 => by rw [← ht q h3]; exact h1 q h2 (by omega))).2
    omega
  · intro h1 q h2 h3
    have := (sg_two R h h' hl h1).2
    rw [ht q (by omega)]; exact h1 q h2 h3

theorem Nx.tr (R : Rules S n) (ht : ∀ q < e, t' q = t q) (h : Nx X t r a f) (he : a + 34 * per f ≤ e) : Nx X t' r a f := by
  have h1 := h.1.loc he ht
  have p := h.1.1.1.pos
  refine ⟨h1, h.2.1, fun f' a' h2 h3 => ?_⟩
  by_contra hc
  have := (sg_two R h2 h1 (by omega) h2.2.2.1).2
  have := h.2.2 _ _ (h2.loc (e := e) (by omega) (fun q hq => (ht q hq).symm)) h3
  omega

theorem Ch.tr (R : Rules S n) (ht : ∀ q < e, Pi X z' q = Pi X z q) (h : Ch X z s) (he : s.a + 34 * per s.f ≤ e) : Ch X z' s := by
  induction h with
  | ini a f h h1 => exact Ch.ini a f (h.tr R ht he) h1
  | nxt s a f h h1 h2 ih =>
    have p := h1.1.1.1.pos
    have he : a + 34 * per f ≤ e := he
    have e1 := (sg_two R h.sg h1.1 h1.2.1 h.sg.2.2.1).2
    have h3 : ps (Pi X z') s ↔ ps (Pi X z) s := run_tr R ht h.sg h1.1 h1.2.1 he _
    have h4 := Ch.nxt s a f (ih (by omega)) (h1.tr R ht he) (by unfold Lk at h2 ⊢; rw [h3]; exact h2)
    have : s.nx (Pi X z') a f = s.nx (Pi X z) a f := by unfold St.nx; simp only [h3]
    rwa [this] at h4

end EB
