import InfiniteBurnside.Even.Sigs

/-! Both ends of a line have the same reading. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X : ℤ → S.E} {t t' : ℤ → Option S.E} {f f' l l' : ℤ → S.E} {a a' e r : ℤ} {z z' : Obj S} {s s' : St S}

theorem pth_shf (R : Rules S n) (hX : Lin S X) (hf : Lin S f) (o : Off X (.nd f)) (c : ℤ) :
    pth X (.nd (shf f c)) = pth X (.nd f) := funext (T_shR R (u := .nd (rvl X)) hf hX.rvl o.2 c)

/-- The common end of an end of a line runs on this line, after its last signal. -/
theorem tail (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) :
    ∃ a c, Sg X (Pi X (.nd l)) (shf l c) a ∧ ∀ q ≥ a, Pi X (.nd l) q = some (shf l c q) := by
  obtain ⟨q₀, c₀, h⟩ := T_tail R (u := .nd (rvl X)) hX.1.rvl hl.1 (off_nd nl).2
  obtain ⟨a, ⟨h0, h1⟩, hm⟩ := Int.exists_least_of_bdd
    (P := fun x => 0 ≤ x ∧ ∀ q ≥ x, Pi X (.nd l) q = some (shf l (cw X (.nd l) + c₀) q)) ⟨0, fun x hx => hx.1⟩
    ⟨max 0 (q₀ - cw X (.nd l)), by omega, fun q hq => by
      rw [Pi_nn (by omega)]; unfold pth; rw [h _ (by omega)]; simp only [shf_apply]; congr 2; ring⟩
  refine ⟨a, _, ⟨hl.shf _, fun h => nl (h.trans (SL.shf l _).symm), fun q hq _ => h1 q hq, fun hc => ?_⟩, h1⟩
  have := hm (a - 1) ⟨Pi_some hc, fun q hq => by
    by_cases e : q = a - 1
    · rw [e]; exact hc
    · exact h1 q (by omega)⟩
  omega

theorem pi_shf (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) (c : ℤ) :
    Pi X (.nd (shf l c)) = Pi X (.nd l) := by
  obtain ⟨a, c', h1, h2⟩ := tail R hX hl nl
  have o := off_nd nl
  have o' : Off X (.nd (shf l c)) := off_nd (fun h => nl (h.trans (SL.shf l c).symm))
  have hz : (Obj.nd l).ok := hl.1
  have hz' : (Obj.nd (shf l c)).ok := hl.1.shf c
  funext q
  have cl : Cl X (.nd l) (.nd (shf l c)) (max (a + 15 * per (shf l c')) (q + 1)) :=
    ⟨fun _ _ => by rw [pth_shf R hX.1 hl.1 o], fun _ _ => by rw [pth_shf R hX.1.rvl hl.1 o.rvl]⟩
  exact cl.pi R hX.1 hz o hz' o' h1.1.1 (x := a) (by omega) (fun q hq _ => h2 q hq) q (by omega)

theorem bt_shf (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) (c : ℤ) : bt X (.nd (shf l c)) = bt X (.nd l) := by
  obtain ⟨a, c', h1, h2⟩ := tail R hX hl nl
  have o := off_nd nl
  have o' : Off X (.nd (shf l c)) := off_nd (fun h => nl (h.trans (SL.shf l c).symm))
  have hz : (Obj.nd l).ok := hl.1
  have hz' : (Obj.nd (shf l c)).ok := hl.1.shf c
  have h0 := h1.nn
  have p := h1.1.1.pos
  have cl : Cl X (.nd l) (.nd (shf l c)) (max (a + 7 * per (shf l c')) (Lv X (.nd l) - cw X (.nd l) + 1)) :=
    ⟨fun _ _ => by rw [pth_shf R hX.1 hl.1 o], fun _ _ => by rw [pth_shf R hX.1.rvl hl.1 o.rvl]⟩
  have cc := cl.cw R hX.1 hz o hz' o' h1.1.1 (x := a) (by omega) (fun q hq _ => h2 q hq)
  exact cl.bt R hX.1 hz o hz' o' cc (by omega) (Or.inl (by omega))

theorem rvl_shf (f : ℤ → S.E) (c : ℤ) : rvl (shf f c) = shf (rvl f) (-c) := by
  funext q; simp only [rvl_apply, shf_apply]; congr 2; ring

/-- The common ends `t`, `t'` of the two ends of a line. -/
structure Tw (X : ℤ → S.E) (t t' : ℤ → Option S.E) (a : ℤ) (l : ℤ → S.E) (a' : ℤ) (l' : ℤ → S.E) : Prop where
  sg : Sg X t l a
  tl : ∀ q ≥ a, t q = some (l q)
  sg' : Sg X t' l' a'
  tl' : ∀ q ≥ a', t' q = some (l' q)
  bk : Pi X (.nd (rvl l)) = t'
  bk' : Pi X (.nd (rvl l')) = t
  lg : ∀ U x, Sg X t U x → x < a → ∃ b, x + 15 * per U ≤ b ∧ (∀ q < b, t' q = t q) ∧ t' b ≠ t b
  lg' : ∀ U x, Sg X t' U x → x < a' → ∃ b, x + 15 * per U ≤ b ∧ (∀ q < b, t q = t' q) ∧ t b ≠ t' b
  no : ∀ x, ¬ Sg X t' l x
  no' : ∀ x, ¬ Sg X t l' x

theorem Tw.symm (T : Tw X t t' a l a' l') : Tw X t' t a' l' a l :=
  ⟨T.sg', T.tl', T.sg, T.tl, T.bk', T.bk, T.lg', T.lg, T.no', T.no⟩

theorem no_rvl (R : Rules S n) (hl : Lin S l) {c c' : ℤ} (h : shf l c = shf (rvl l) c') : False :=
  R.noflip hl (c - c') 0 (fun q _ _ => by
    have := congrFun h (q - c'); simp only [shf_apply] at this
    rw [show q - c' + c = q + (c - c') by ring, show q - c' + c' = q by ring] at this; exact this)

theorem last_uniq (R : Rules S n) (hX : Cur S X) (hz : z.ok) (o : Off X z) (h : Sg X (Pi X z) f a) (h' : Sg X (Pi X z) f' a')
    (hs : SL f f') : f = f' := by
  rcases lt_trichotomy a a' with c | c | c
  · exact (sg_ne R hX hz o h h' c hs).elim
  · subst c; exact sg_eq R h h'
  · exact (sg_ne R hX hz o h' h c hs.symm).elim

theorem tw_exists (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) :
    ∃ a c a' c', Tw X (Pi X (.nd l)) (Pi X (.nd (rvl l))) a (shf l c) a' (shf (rvl l) c') := by
  have nl' : ¬ SL X (rvl l) := fun h => nl h.rvl_right
  obtain ⟨a, c, h1, h2⟩ := tail R hX hl nl
  obtain ⟨a', c', h3, h4⟩ := tail R hX hl.rvl nl'
  have hz : (Obj.nd l).ok := hl.1
  have hz' : (Obj.nd (rvl l)).ok := hl.1.rvl
  refine ⟨a, c, a', c', h1, h2, h3, h4, ?_, ?_, fun U x h hx => ?_, fun U x h hx => ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [rvl_shf, pi_shf R hX hl.rvl nl']
  · rw [rvl_shf, rvl_rvl, pi_shf R hX hl nl]
  · have nU := sg_ne R hX hz (off_nd nl) h h1 hx
    obtain ⟨b, b1, _, b2, b3, _⟩ := lag R hX hl nl h.1 h.2.1 (fun h' => nU (h'.trans (SL.shf l c))) h.2.2.1
    exact ⟨b, b1, b2, b3⟩
  · have nU := sg_ne R hX hz' (off_nd nl') h h3 hx
    obtain ⟨b, b1, _, b2, b3, _⟩ := lag R hX hl.rvl nl' h.1 h.2.1 (fun h' => nU (h'.trans (SL.shf _ c'))) h.2.2.1
    rw [rvl_rvl] at b2 b3
    exact ⟨b, b1, b2, b3⟩
  · exact no_rvl R hl.1 (last_uniq R hX hz' (off_nd nl') h h3 ((SL.shf l c).symm.trans ((SL.rvl l).trans (SL.shf _ c'))))
  · exact no_rvl R hl.1 (last_uniq R hX hz (off_nd nl) h h1 ((SL.shf _ c').symm.trans ((SL.rvl l).symm.trans (SL.shf _ c)))).symm

theorem Tw.le (R : Rules S n) (T : Tw X t t' a l a' l') {x : ℤ} (h : Sg X t f x) : x ≤ a ∧ (x = a → f = l) := by
  have p := h.1.1.pos
  refine ⟨?_, fun e => by subst e; exact sg_eq R h T.sg⟩
  by_contra hc
  have := (sg_two R T.sg h (by omega) (e := x + 34 * per f) (fun q hq _ => T.tl q hq)).2
  omega

theorem Tw.nx (R : Rules S n) (T : Tw X t t' a l a' l') (hr : r < a) (h : ∀ U x, Sg X t U x → r < x → x < a → False) :
    Nx X t r a l :=
  ⟨T.sg, hr, fun U x h1 h2 => by by_contra hc; exact h U x h1 h2 (by omega)⟩

theorem Tw.ps (T : Tw X t t' a l a' l') (ha : s.a = a) (hf : s.f = l) : ps t s :=
  fun q hq _ => by rw [hf]; exact T.tl q (by omega)

/-- After the last signal there is nothing. -/
theorem Tw.fi (R : Rules S n) (T : Tw X (Pi X z) t' a l a' l') (ha : s.a = a) : Fi X z s := by
  intro x f h
  have := (T.le R h.1).1
  have := h.2.1; omega

/-- One end passes the last common line, the other one does not. -/
theorem Tw.split (R : Rules S n) (T : Tw X (Pi X z) (Pi X z') a l a' l') (h : Ch X z s) (h' : Ch X z' s)
    (n1 : ¬ EB.ps (Pi X z) s) (n2 : EB.ps (Pi X z') s) : Rd X z s.A ∧ Rd X z' s.A := by
  have sa : s.a < a := by
    obtain ⟨h1, h2⟩ := T.le R h.sg
    rcases lt_or_eq_of_le h1 with h3 | h3
    · exact h3
    · have := h'.sg; rw [h2 h3] at this; exact (T.no _ this).elim
  have sa' : s.a < a' := by
    obtain ⟨h1, h2⟩ := T.symm.le R h'.sg
    rcases lt_or_eq_of_le h1 with h3 | h3
    · exact h3
    · have := h.sg; rw [h2 h3] at this; exact (T.no' _ this).elim
  have N : Nx X (Pi X z) s.a a l := T.nx R sa (fun U x h1 h2 h3 => by
    obtain ⟨b, b1, b2, _⟩ := T.lg U x h1 h3
    have p := h1.1.1.pos
    by_cases hb : s.a + s.g * per s.f ≤ b
    · exact n1 (fun q h4 h5 => by rw [← b2 q (by omega)]; exact n2 q h4 h5)
    · have := (sg_two R h.sg h1 h2 (e := b) (fun q h4 h5 => by rw [← b2 q h5]; exact n2 q h4 (by omega))).2
      omega)
  have N' : Nx X (Pi X z') s.a a' l' := T.symm.nx R sa' (fun U x h1 h2 h3 => by
    obtain ⟨b, b1, b2, _⟩ := T.lg' U x h1 h3
    have := (sg_two R h'.sg h1 h2 n2).2
    exact n1 (fun q h4 h5 => by rw [b2 q (by omega)]; exact n2 q h4 h5))
  constructor
  · have c := Ch.nxt s a l h N (by rw [T.bk]; exact Or.inl ⟨n1, n2⟩)
    refine Or.inl ⟨_, c, T.fi R rfl, ?_⟩
    unfold St.v; rw [if_pos (T.ps rfl rfl)]; simp only [St.nx, if_neg n1]
  · refine Or.inl ⟨s, h', fun x f h1 h2 => ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ := h1.uniq R N'
      rw [T.bk'] at h2
      rcases h2 with h2 | h2
      · exact h2.1 n2
      · exact h2.1 h.sg.2.2.1
    · unfold St.v; rw [if_pos n2]

/-- The chain of `z` goes on after the place `r` with the state `s`. -/
def Go (X : ℤ → S.E) (z : Obj S) (r : ℤ) (s : St S) : Prop := Ch X z s ∧ Nx X (Pi X z) r s.a s.f

/-- One end has a further line, the other one leaves it before it can count. -/
theorem Tw.side (R : Rules S n) (T : Tw X (Pi X z) (Pi X z') a l a' l') (h : Go X z r s) (hs : s.a ≠ a)
    (hc : Sg X (Pi X z') s.f s.a → False) :
    Rd X z s.B ∧ ∀ f x, Nx X (Pi X z') r x f → x = a' := by
  obtain ⟨h, hN⟩ := h
  have sa : s.a < a := by have := (T.le R h.sg).1; omega
  obtain ⟨b, b1, b2, b3⟩ := T.lg _ _ h.sg sa
  have p := h.sg.1.1.pos
  have n49 : ¬ lp (Pi X z') s 34 := fun h1 => hc ⟨h.sg.1, h.sg.2.1, h1, by rw [b2 _ (by omega)]; exact h.sg.2.2.2⟩
  have hb : b < s.a + 34 * per s.f := by
    by_contra hb; exact n49 (fun q h1 h2 => by rw [b2 q (by omega)]; exact h.sg.2.2.1 q h1 h2)
  have on : On (Pi X z) s.f s.a (b + 1) := h.sg.2.2.1.mono le_rfl (by omega)
  constructor
  · have N : Nx X (Pi X z) s.a a l := T.nx R sa (fun U x h1 h2 h3 => by
      obtain ⟨d, d1, d2, d3⟩ := T.lg U x h1 h3
      have p := h1.1.1.pos
      have := (sg_two R h.sg h1 h2 on).2
      exact b3 (d2 b (by omega)))
    by_cases hp : EB.ps (Pi X z) s
    · have c := Ch.nxt s a l h N (by rw [T.bk]; exact Or.inr ⟨n49, hp⟩)
      refine Or.inl ⟨_, c, T.fi R rfl, ?_⟩
      unfold St.v; rw [if_pos (T.ps rfl rfl)]; simp only [St.nx, if_pos hp]
    · refine Or.inl ⟨s, h, fun x f h1 h2 => ?_, by unfold St.v; rw [if_neg hp]⟩
      obtain ⟨rfl, rfl⟩ := h1.uniq R N
      rw [T.bk] at h2
      rcases h2 with h2 | h2
      · exact n49 h2.2.sig
      · exact hp h2.2
  · intro V x hV
    by_contra hx
    have hx : x < a' := by have := (T.symm.le R hV.1).1; omega
    obtain ⟨d, d1, d2, d3⟩ := T.lg' V x hV.1 hx
    have e1 : d = b := by
      rcases lt_trichotomy d b with c | c | c
      · exact (d3 (b2 d c).symm).elim
      · exact c
      · exact (b3 (d2 b c).symm).elim
    subst e1
    have pV := hV.1.1.1.pos
    rcases lt_trichotomy x s.a with c | c | c
    · by_cases h4 : x + 34 * per V ≤ d
      · have := hN.2.2 _ _ (hV.1.loc h4 d2) hV.2.1; omega
      · have h5 : On (Pi X z) V x d := fun q h1 h2 => by rw [d2 q h2]; exact hV.1.2.2.1 q h1 (by omega)
        have : V = s.f := on_eq R hV.1.1 h.sg.1 (h5.mono c.le le_rfl) (on.mono le_rfl (by omega)) (Or.inr (by omega))
        subst this
        exact h.sg.2.2.2 (h5 _ (by omega) (by omega))
    · subst c
      have : V = s.f := on_eq R hV.1.1 h.sg.1 (t := Pi X z) (x := s.a) (y := s.a + 15 * per V)
        (fun q h1 h2 => by rw [d2 q (by omega)]; exact hV.1.2.2.1 q h1 (by omega)) (on.mono le_rfl (by omega)) (Or.inl le_rfl)
      subst this; exact n49 hV.1.2.2.1
    · have h5 : On (Pi X z') s.f s.a d := fun q h1 h2 => by rw [← d2 q h2]; exact on q h1 (by omega)
      have : V = s.f := on_eq R hV.1.1 h.sg.1 (t := Pi X z') (x := x) (y := x + 15 * per V)
        (hV.1.2.2.1.mono le_rfl (by omega)) (h5.mono c.le (by omega)) (Or.inl le_rfl)
      subst this
      exact hV.1.2.2.2 (h5 _ (by omega) (by omega))

/-- The last common line of two chains, or none. -/
theorem common (Q : ℤ) (hQ : ∀ s, Ch X z s → s.a ≤ Q) :
    (∀ s, Ch X z s → Ch X z' s → False) ∨ ∃ s, Ch X z s ∧ Ch X z' s ∧ ∀ s', Ch X z s' → Ch X z' s' → s'.a ≤ s.a := by
  by_cases h : ∃ s, Ch X z s ∧ Ch X z' s
  · right
    obtain ⟨m, ⟨s, h1, h2, h3⟩, hm⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ s, Ch X z s ∧ Ch X z' s ∧ s.a = m)
      ⟨Q, fun m hm => by obtain ⟨s, h1, _, h2⟩ := hm; have := hQ s h1; omega⟩ (by obtain ⟨s, h1, h2⟩ := h; exact ⟨_, s, h1, h2, rfl⟩)
    exact ⟨s, h1, h2, fun s' k1 k2 => by have := hm _ ⟨s', k1, k2, rfl⟩; omega⟩
  · left; exact fun s h1 h2 => h ⟨s, h1, h2⟩

/-- The case in which both ends treat the last common line in the same way. -/
theorem Tw.same (R : Rules S n) (T : Tw X (Pi X z) (Pi X z') a l a' l') {δ : ℤ}
    (d : ∀ s, Go X z r s → s.B = δ) (d' : ∀ s, Go X z' r s → s.B = δ)
    (n1 : ∀ s, Go X z r s → s.a ≠ a) (n2 : ∀ s, Go X z' r s → s.a ≠ a')
    (tr : ∀ s, Go X z r s → Nx X (Pi X z') r s.a s.f → Go X z' r s)
    (tr' : ∀ s, Go X z' r s → Nx X (Pi X z) r s.a s.f → Go X z r s)
    (mx : ∀ s, Go X z r s → Go X z' r s → False)
    (e : (∀ s, ¬ Go X z r s) → Rd X z δ) (e' : (∀ s, ¬ Go X z' r s) → Rd X z' δ) : Rd X z δ ∧ Rd X z' δ := by
  have half : ∀ {z z' : Obj S} {a a' : ℤ} {l l' : ℤ → S.E}, Tw X (Pi X z) (Pi X z') a l a' l' →
      (∀ s, Go X z r s → s.B = δ) → (∀ s, Go X z r s → s.a ≠ a) → (∀ s, Go X z' r s → s.a ≠ a') →
      (∀ s, Go X z r s → Nx X (Pi X z') r s.a s.f → Go X z' r s) → (∀ s, Go X z r s → Go X z' r s → False) →
      ((∀ s, ¬ Go X z' r s) → Rd X z' δ) → ∀ s, Go X z r s → Rd X z δ ∧ Rd X z' δ := by
    intro z z' a a' l l' T d n1 n2 tr mx e' s h
    have sa : s.a < a := by have := (T.le R h.1.sg).1; have := n1 s h; omega
    obtain ⟨b, b1, b2, b3⟩ := T.lg _ _ h.1.sg sa
    have p := h.1.sg.1.1.pos
    have hc : Sg X (Pi X z') s.f s.a → False := fun h1 => by
      refine mx s h (tr s h ⟨h1, h.2.2.1, fun U x h2 h3 => ?_⟩)
      by_contra hx
      have pU := h2.1.1.pos
      have := (sg_two R h2 h1 (by omega) h2.2.2.1).2
      have := h.2.2.2 _ _ (h2.loc (e := b) (by omega) (fun q hq => (b2 q hq).symm)) h3
      omega
    obtain ⟨k1, k2⟩ := T.side R h (n1 s h) hc
    rw [d s h] at k1
    exact ⟨k1, e' (fun s' h' => n2 s' h' (k2 _ _ h'.2))⟩
  by_cases h : ∃ s, Go X z r s
  · obtain ⟨s, h⟩ := h; exact half T d n1 n2 tr mx e' s h
  by_cases h' : ∃ s, Go X z' r s
  · obtain ⟨s, h'⟩ := h'
    exact (half T.symm d' n2 n1 tr' (fun s h1 h2 => mx s h2 h1) e s h').symm
  · push_neg at h h'; exact ⟨e h, e' h'⟩

theorem go_nxt (h : Ch X z s) (hs : Go X z s.a s') (R : Rules S n) :
    Lk (Pi X z) (Pi X (.nd (rvl s'.f))) s ∧ s' = s.nx (Pi X z) s'.a s'.f := by
  obtain ⟨h1, h2⟩ := hs
  cases h1 with
  | ini a f k _ =>
    have := k.2.2 _ _ h.sg (by have := h.sg.nn; omega)
    have := h2.2.1; simp only [St.ini] at this; omega
  | nxt s₁ a f k k1 k2 =>
    have l1 := k1.2.1
    have l2 := h2.2.1
    simp only [St.nx] at l2
    have : s₁ = s := k.eq R h (by
      rcases lt_trichotomy s₁.a s.a with c | c | c
      · have := k1.2.2 _ _ h.sg c; omega
      · exact c
      · have := h2.2.2 _ _ k.sg c; simp only [St.nx] at this; omega)
    subst this; exact ⟨k2, rfl⟩

theorem go_ini (hs : Go X z (-1) s) : bt X (.nd s.f) ≠ bt X (.nd (rvl s.f)) ∧ s = St.ini X s.a s.f := by
  obtain ⟨h1, h2⟩ := hs
  cases h1 with
  | ini a f _ k => exact ⟨k, rfl⟩
  | nxt s₁ a f k k1 k2 =>
    have l1 := k1.2.1
    have := h2.2.2 _ _ k.sg (by have := k.sg.nn; omega)
    simp only [St.nx] at this; omega

/-- If a chain does not go on after `s`, it ends there. -/
theorem fi_of (h : Ch X z s) (hn : ∀ s', ¬ Go X z s.a s') : Rd X z (s.v (Pi X z)) :=
  Or.inl ⟨s, h, fun a f h1 h2 => hn _ ⟨Ch.nxt s a f h h1 h2, h1⟩, rfl⟩

theorem ch_go (R : Rules S n) (h : Ch X z s) : ∃ s', Go X z (-1) s' := by
  induction h with
  | ini a f h h1 => exact ⟨_, Ch.ini a f h h1, h⟩
  | nxt _ _ _ _ _ _ ih => exact ih

theorem both (R : Rules S n) (hX : Cur S X) (hl : Cur S l) (nl : ¬ SL X l) :
    ∃ v, Rd X (.nd l) v ∧ Rd X (.nd (rvl l)) v := by
  have nl' : ¬ SL X (rvl l) := fun h => nl h.rvl_right
  have o := off_nd nl
  have o' := off_nd nl'
  have hz : (Obj.nd l).ok := hl.1
  have hz' : (Obj.nd (rvl l)).ok := hl.1.rvl
  obtain ⟨a, c, a', c', T⟩ := tw_exists R hX hl nl
  have b1 : bt X (.nd (shf l c)) = bt X (.nd l) := bt_shf R hX hl nl c
  have b2 : bt X (.nd (rvl (shf l c))) = bt X (.nd (rvl l)) := by rw [rvl_shf]; exact bt_shf R hX hl.rvl nl' _
  have b1' : bt X (.nd (shf (rvl l) c')) = bt X (.nd (rvl l)) := bt_shf R hX hl.rvl nl' c'
  have b2' : bt X (.nd (rvl (shf (rvl l) c'))) = bt X (.nd l) := by rw [rvl_shf, rvl_rvl]; exact bt_shf R hX hl nl _
  by_cases hb : bt X (.nd l) = bt X (.nd (rvl l))
  swap
  · -- `l` is the only signal of both ends
    have key : ∀ l : ℤ → S.E, Cur S l → ¬ SL X l → bt X (.nd l) ≠ bt X (.nd (rvl l)) → ∀ a c t' a' l', Tw X (Pi X (.nd l)) t' a (shf l c) a' l' →
        Rd X (.nd l) (bt X (.nd l) + bt X (.nd (rvl l))) := by
      intro l hl nl hb a c t' a' l' T
      have nl' : ¬ SL X (rvl l) := fun h => nl h.rvl_right
      have hz : (Obj.nd l).ok := hl.1
      have b1 : bt X (.nd (shf l c)) = bt X (.nd l) := bt_shf R hX hl nl c
      have b2 : bt X (.nd (rvl (shf l c))) = bt X (.nd (rvl l)) := by rw [rvl_shf]; exact bt_shf R hX hl.rvl nl' _
      have N : Nx X (Pi X (.nd l)) (-1) a (shf l c) := T.nx R (by have := T.sg.nn; omega) (fun U x h1 h2 h3 => by
        have nU := sg_ne R hX hz (off_nd nl) h1 T.sg h3
        obtain ⟨_, _, _, _, _, _, h⟩ := lag R hX hl nl h1.1 h1.2.1 (fun h' => nU (h'.trans (SL.shf l c))) h1.2.2.1
        exact hb h.symm)
      refine Or.inl ⟨_, Ch.ini a _ N (by rw [b1, b2]; exact hb), T.fi R rfl, ?_⟩
      unfold St.v; rw [if_pos (T.ps rfl rfl)]; simp only [St.ini, b1, b2]
    refine ⟨_, key l hl nl hb _ _ _ _ _ T, ?_⟩
    have := key (rvl l) hl.rvl nl' (by rw [rvl_rvl]; exact fun h => hb h.symm) _ _ _ _ _ T.symm
    rwa [rvl_rvl, add_comm] at this
  rcases common (X := X) (z := .nd l) (z' := .nd (rvl l)) a (fun s h => (T.le R h.sg).1) with h | ⟨s, h1, h2, h3⟩
  · -- the chains have no common line
    have B : ∀ {z : Obj S}, z.ok → Off X z → ∀ s, Go X z (-1) s → s.B = 2 * bt X z := by
      intro z hz o s hs
      have g := hs.1.sg
      have p := g.1.1.pos
      rw [(go_ini hs).2, ← (front R hX hz o g.1 g.2.1 (by omega) g.2.2.1).2.2.2]; rfl
    refine ⟨2 * bt X (.nd l), T.same R (r := -1) (B hz o) (fun s hs => by rw [B hz' o' s hs, hb]) (fun s hs e => ?_) (fun s hs e => ?_)
      (fun s hs hN => ?_) (fun s hs hN => ?_) (fun s k1 k2 => h s k1.1 k2.1) (fun hn => Or.inr ⟨fun s hs => ?_, rfl⟩)
      (fun hn => Or.inr ⟨fun s hs => ?_, by rw [hb]⟩)⟩
    · have := (go_ini hs).1
      rw [(T.le R hs.1.sg).2 e, b1, b2] at this; exact this hb
    · have := (go_ini hs).1
      rw [(T.symm.le R hs.1.sg).2 e, b1', b2'] at this; exact this hb.symm
    · obtain ⟨k1, k2⟩ := go_ini hs
      have := Ch.ini _ _ hN k1; rw [← k2] at this; exact ⟨this, hN⟩
    · obtain ⟨k1, k2⟩ := go_ini hs
      have := Ch.ini _ _ hN k1; rw [← k2] at this; exact ⟨this, hN⟩
    · obtain ⟨s', h'⟩ := ch_go R hs; exact hn _ h'
    · obtain ⟨s', h'⟩ := ch_go R hs; exact hn _ h'
  · by_cases p1 : ps (Pi X (.nd l)) s <;> by_cases p2 : ps (Pi X (.nd (rvl l))) s
    · refine ⟨s.v (Pi X (.nd l)), ?_⟩
      have ev : s.v (Pi X (.nd (rvl l))) = s.v (Pi X (.nd l)) := by unfold St.v; rw [if_pos p1, if_pos p2]
      have en : ∀ a f, s.nx (Pi X (.nd (rvl l))) a f = s.nx (Pi X (.nd l)) a f := fun a f => by unfold St.nx; simp only [if_pos p1, if_pos p2]
      have el : ∀ t, Lk (Pi X (.nd (rvl l))) t s ↔ Lk (Pi X (.nd l)) t s := fun t => by unfold Lk; simp only [p1, p2]
      refine T.same R (r := s.a) (fun s' hs => ?_) (fun s' hs => ?_) (fun s' hs e => ?_) (fun s' hs e => ?_)
        (fun s' hs hN => ?_) (fun s' hs hN => ?_) (fun s' k1 k2 => by have := h3 s' k1.1 k2.1; have := k1.2.2.1; omega)
        (fi_of h1) (fun hn => by rw [← ev]; exact fi_of h2 hn)
      · rw [(go_nxt h1 hs R).2]; rfl
      · rw [(go_nxt h2 hs R).2, ← ev]; rfl
      · have := (go_nxt h1 hs R).1
        rw [(T.le R hs.1.sg).2 e, T.bk] at this
        rcases this with h | h
        · exact h.1 p1
        · exact h.1 h2.sg.2.2.1
      · have := (go_nxt h2 hs R).1
        rw [(T.symm.le R hs.1.sg).2 e, T.bk'] at this
        rcases this with h | h
        · exact h.1 p2
        · exact h.1 h1.sg.2.2.1
      · obtain ⟨k1, k2⟩ := go_nxt h1 hs R
        have := Ch.nxt s _ _ h2 hN ((el _).mpr k1); rw [en, ← k2] at this; exact ⟨this, hN⟩
      · obtain ⟨k1, k2⟩ := go_nxt h2 hs R
        have := Ch.nxt s _ _ h1 hN ((el _).mp k1); rw [← en, ← k2] at this; exact ⟨this, hN⟩
    · exact ⟨_, (T.symm.split R h2 h1 p2 p1).symm⟩
    · exact ⟨_, T.split R h1 h2 p1 p2⟩
    · refine ⟨s.v (Pi X (.nd l)), ?_⟩
      have ev : s.v (Pi X (.nd (rvl l))) = s.v (Pi X (.nd l)) := by unfold St.v; rw [if_neg p1, if_neg p2]
      have en : ∀ a f, s.nx (Pi X (.nd (rvl l))) a f = s.nx (Pi X (.nd l)) a f := fun a f => by unfold St.nx; simp only [if_neg p1, if_neg p2]
      have el : ∀ t, Lk (Pi X (.nd (rvl l))) t s ↔ Lk (Pi X (.nd l)) t s := fun t => by unfold Lk; simp only [p1, p2]
      refine T.same R (r := s.a) (fun s' hs => ?_) (fun s' hs => ?_) (fun s' hs e => ?_) (fun s' hs e => ?_)
        (fun s' hs hN => ?_) (fun s' hs hN => ?_) (fun s' k1 k2 => by have := h3 s' k1.1 k2.1; have := k1.2.2.1; omega)
        (fi_of h1) (fun hn => by rw [← ev]; exact fi_of h2 hn)
      · rw [(go_nxt h1 hs R).2]; rfl
      · rw [(go_nxt h2 hs R).2, ← ev]; rfl
      · have := (go_nxt h1 hs R).1
        rw [(T.le R hs.1.sg).2 e, T.bk] at this
        rcases this with h | h
        · exact p2 h.2
        · exact p1 h.2
      · have := (go_nxt h2 hs R).1
        rw [(T.symm.le R hs.1.sg).2 e, T.bk'] at this
        rcases this with h | h
        · exact p1 h.2
        · exact p2 h.2
      · obtain ⟨k1, k2⟩ := go_nxt h1 hs R
        have := Ch.nxt s _ _ h2 hN ((el _).mpr k1); rw [en, ← k2] at this; exact ⟨this, hN⟩
      · obtain ⟨k1, k2⟩ := go_nxt h2 hs R
        have := Ch.nxt s _ _ h1 hN ((el _).mp k1); rw [← en, ← k2] at this; exact ⟨this, hN⟩

end EB
