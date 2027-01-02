import InfiniteBurnside.Even.Strong

/-! Gates on a later line without very long runs. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V f f' : ℤ → S.E} {b : Obj S} {s s' : St S} {a a' : ℤ} {r : ℕ}

theorem Ch.all (R : Rules S n) (h : Ch X b s) (hf : Sg X (Pi X b) f a) (ha : a ≤ s.a) : ∃ s', Ch X b s' ∧ s'.a = a ∧ s'.f = f := by
  induction h with
  | ini x g h h1 =>
    have := h.2.2 _ _ hf (by have := hf.nn; omega)
    have e : x = a := by simp only [St.ini] at ha; omega
    subst e; exact ⟨_, Ch.ini x g h h1, rfl, sg_eq R h.1 hf⟩
  | nxt s x g h h1 h2 ih =>
    by_cases c : a ≤ s.a
    · exact ih c
    · have := h1.2.2 _ _ hf (by omega)
      have e : x = a := by simp only [St.nx] at ha; omega
      subst e; exact ⟨_, Ch.nxt s x g h h1 h2, rfl, sg_eq R h1.1 hf⟩

theorem Ch.next (R : Rules S n) (h : Ch X b s) {s₁ : St S} (h₁ : Ch X b s₁) (hl : s₁.a < s.a) :
    ∃ a f, Nx X (Pi X b) s₁.a a f ∧ Lk (Pi X b) (Pi X (.nd (rvl f))) s₁ := by
  induction h with
  | ini x g h h1 =>
    have := h.2.2 _ _ h₁.sg (by have := h₁.sg.nn; omega)
    simp only [St.ini] at hl; omega
  | nxt s x g h h1 h2 ih =>
    simp only [St.nx] at hl
    rcases lt_trichotomy s₁.a s.a with c | c | c
    · exact ih c
    · have := h₁.eq R h c; subst this; exact ⟨x, g, h1, h2⟩
    · have := h1.2.2 _ _ h₁.sg c; omega

/-- The back end of the next signal follows the line for at least 15 laps. -/
theorem bk (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (h : Sg X (Pi X b) f a) (h' : Sg X (Pi X b) f' a') (hl : a < a') :
    On (Pi X (.nd (rvl f'))) f a (a + 15 * per f) ∧ cw X (.nd (rvl f')) = cw X b ∧
    (per f' ≤ per f → On (Pi X b) f a (a + 46 * per f) → On (Pi X (.nd (rvl f'))) f a (a + 34 * per f)) := by
  have p := h.1.1.pos
  have p' := h'.1.1.pos
  obtain ⟨c1, c2, _, _⟩ := front R hX hb o h'.1 h'.2.1 (y := a' + 34 * per f') (by omega) h'.2.2.1
  have ne := sg_ne R hX hb o h h' hl
  have l1 := (sg_two R h h' hl h.2.2.1).2
  have on : On (Pi X (.nd f')) f a (a + 34 * per f) := fun q h1 h2 => by rw [c2 q (by omega)]; exact h.2.2.1 q h1 h2
  obtain ⟨d, d1, d2, d3, _, d5, _⟩ := lag R hX h'.1 h'.2.1 h.1 h.2.1 ne on
  have hz : (Obj.nd f').ok := h'.1.1
  have hz' : (Obj.nd (rvl f')).ok := h'.1.1.rvl
  have o1 := off_nd h'.2.1
  have o2 : Off X (.nd (rvl f')) := off_nd (fun h => h'.2.1 h.rvl_right)
  have h'on : On (Pi X b) f' a' (a' + 7 * per f') := h'.2.2.1.mono le_rfl (by omega)
  refine ⟨fun q h1 h2 => by rw [d3 q (by omega)]; exact on q h1 (by omega), ?_, fun hp h69 => ?_⟩
  · rw [(d2.cw R hX.1 hz o1 hz' o2 h.1.1 (x := a) (by omega) (on.mono le_rfl (by omega))).1,
      (c1.cw R hX.1 hb o hz o1 h'.1.1 (x := a') (by omega) h'on).1]
  · have l2 := (sg_two R h h' hl h69).2
    have on' : On (Pi X (.nd f')) f a (a + 46 * per f) := fun q h1 h2 => by rw [c2 q (by omega)]; exact h69 q h1 h2
    have hd : a + 34 * per f ≤ d := by
      by_contra hc
      have := (d5 f (a + 34 * per f - 1) (a + 46 * per f) h.1 ne (by omega) (on'.mono (by omega) le_rfl)).2 hp
      omega
    exact fun q h1 h2 => by rw [d3 q (by omega)]; exact on q h1 h2

/-- The gate of a line of the chain that is followed by a line with a shorter or equal lap. -/
theorem gate_iff (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (h : Ch X b s) (h1 : Nx X (Pi X b) s.a a' f')
    (h2 : Lk (Pi X b) (Pi X (.nd (rvl f'))) s) (hp : per f' ≤ per s.f) : s.g = 46 ↔ lp (Pi X (.nd (rvl f'))) s 34 := by
  constructor
  · intro hg
    rcases h2 with h2 | h2
    · exact h2.2.sig
    · have h69 : lp (Pi X b) s 46 := by have := h2.2; unfold ps at this; rwa [hg] at this
      exact (h2.1 ((bk R hX hb o h.sg h1.1 h1.2.1).2.2 hp h69)).elim
  · intro hl
    rcases h2 with h2 | h2
    · rcases s.g_cases with hg | hg
      · exact (h2.1 (by unfold ps; rw [hg]; exact h.sg.2.2.1)).elim
      · exact hg
    · exact (h2.1 hl).elim

/-- Strong pieces of `Y` and signals. -/
theorem Wi.sg (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {N : ℕ} {w σ E : ℤ} (W : Wi X b Y Z N w σ E) (ha : max 0 w < a) (ha' : σ + 15 * per Z ≤ a)
    (he : a + 34 * per f ≤ E) : Sg X (Pi X b) f a ↔ Str Y f a := by
  constructor
  · intro h
    refine ⟨h.1, fun q h1 h2 => ?_, fun hc => h.2.2.2 ?_⟩
    · have := h.2.2.1 q h1 h2
      rw [W.on q (by omega) (by omega)] at this; exact Option.some.inj this
    · rw [W.on _ (by omega) (by have := h.1.1.pos; omega), hc]
  · intro h
    have p := h.1.1.pos
    have on : On (Pi X b) f a (a + 34 * per f) := fun q h1 h2 => by rw [W.on q (by omega) (by omega), h.2.1 q h1 h2]
    have hL := W.hL
    refine ⟨h.1, fun hs => ?_, on, fun hc => h.2.2 ?_⟩
    · exact not_SL R hX hb o (h.1.shf (- cw X b)) (x := cw X b + a) (by omega)
        ((on.pth (by omega)).mono le_rfl (by rw [per_shf]; omega)) (hs.trans (SL.shf f _))
    · rw [W.on _ (by omega) (by omega)] at hc; exact Option.some.inj hc

theorem rvl_tr (k : ℤ) : rvl (tr Y k f) = shf (sh Y ^ k • rvl f) (k * per Y) := by
  unfold tr; rw [rvl_shf, rvl_smul, neg_neg]

/-- One lap later the back end of the next signal looks the same. -/
theorem bk_per (R : Rules S n) (hX : Cur S X) (hf' : Cur S f') (n1 : ¬ SL X f') (n2 : ¬ SL X (tr Y 1 f')) (hf : Cur S f) {w : ℤ}
    (w1 : cw X (.nd (rvl f')) = w) (w2 : cw X (.nd (rvl (tr Y 1 f'))) = w) (ha : 0 ≤ a)
    (h1 : On (Pi X (.nd (rvl f'))) f a (a + 15 * per f)) (h2 : On (Pi X (.nd (rvl (tr Y 1 f')))) (tr Y 1 f) (a + per Y) (a + per Y + 15 * per f)) :
    ∀ q ≥ a, Pi X (.nd (rvl (tr Y 1 f'))) (q + per Y) = (Pi X (.nd (rvl f')) q).map (fun e => sh Y • e) := by
  have p := hf.1.pos
  have hF : rvl (tr Y 1 f') = shf (sh Y • rvl f') (per Y) := by rw [rvl_tr, zpow_one, one_mul]
  have hz : (Obj.nd (sh Y • rvl f')).ok := hf'.1.rvl.smul _
  have n2' : ¬ SL X (sh Y • rvl f') := fun h => n2 (by
    refine h.trans ((SL.shf _ (per Y)).trans ?_); rw [← hF]; exact (SL.rvl _).symm)
  have o2 := off_nd n2'
  have n1' : ¬ SL X (rvl f') := fun h => n1 h.rvl_right
  have hz1 : (Obj.nd (rvl f')).ok := hf'.1.rvl
  have pe : pth X (.nd (rvl (tr Y 1 f'))) = pth X (.nd (sh Y • rvl f')) := by rw [hF]; exact pth_shf R hX.1 hz o2 _
  have sm1 : ∀ q, T (.nd (sh Y • rvl X)) (.nd (sh Y • rvl f')) q = (pth X (.nd (rvl f')) q).map (fun e => sh Y • e) :=
    T_smul R (u := .nd (rvl X)) (v := .nd (rvl f')) hX.1.rvl hz1 (off_nd n1').2 (sh Y)
  have ht : ∀ q, tr Y 1 f (q + per Y) = sh Y • f q := fun q => by have := tr_apply (Y := Y) (f := f) 1 q; rwa [one_mul, zpow_one] at this
  have k1 := h2.pth (by omega)
  rw [w2, pe] at k1
  have k2 := h1.pth (by omega)
  rw [w1] at k2
  have key := (T_ex R (u := .nd (rvl X)) (v := .nd (sh Y • rvl f')) (u' := .nd (sh Y • rvl X)) (v' := .nd (sh Y • rvl f'))
    hX.1.rvl hz (hX.1.rvl.smul _) hz o2.2 (adm_sm (sh Y) (off_nd n1').2) o2.2 ((cur_tr (Y := Y) hf 1).1.shf (-w)) (x := w + (a + per Y))
    (c := - per Y) (m := 15 * per f) (by rw [per_shf, per_tr]; omega) (k1.mono le_rfl (by push_cast; omega)) (fun q h3 h4 => by
      push_cast at h4
      simp only
      rw [sm1, k2 _ (by omega) (by omega)]
      simp only [shf_apply, Option.map_some]
      rw [← ht]; congr 2; ring)).2
  intro q hq
  rw [Pi_nn (by omega), Pi_nn (by omega), w1, w2, pe]
  have := key (w + (q + per Y)) (by omega)
  unfold pth at this ⊢; rw [this]
  have e1 := sm1 (w + (q + per Y) + - per Y)
  rw [e1]; unfold pth; congr 2; ring

/-- The same gate one lap later. -/
theorem gate_per (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (h : Ch X b s) (h' : Ch X b s') (es : s'.a = s.a + per Y)
    (ef : s'.f = tr Y 1 s.f) (h1 : Nx X (Pi X b) s.a a f) (h2 : Lk (Pi X b) (Pi X (.nd (rvl f))) s)
    (h1' : Nx X (Pi X b) s'.a (a + per Y) (tr Y 1 f)) (h2' : Lk (Pi X b) (Pi X (.nd (rvl (tr Y 1 f)))) s') (hp : per f ≤ per s.f) :
    s.g = s'.g := by
  have g1 := gate_iff R hX hb o h h1 h2 hp
  have g2 := gate_iff R hX hb o h' h1' h2' (by rw [ef, per_tr, per_tr]; exact hp)
  obtain ⟨k1, w1, _⟩ := bk R hX hb o h.sg h1.1 h1.2.1
  obtain ⟨k2, w2, _⟩ := bk R hX hb o h'.sg h1'.1 h1'.2.1
  rw [es, ef, per_tr] at k2
  have key := bk_per R hX h1.1.1 h1.1.2.1 h1'.1.2.1 h.sg.1 w1 w2 h.sg.nn k1 k2
  have ht : ∀ q, tr Y 1 s.f (q + per Y) = sh Y • s.f q := fun q => by have := tr_apply (Y := Y) (f := s.f) 1 q; rwa [one_mul, zpow_one] at this
  have : lp (Pi X (.nd (rvl f))) s 34 ↔ lp (Pi X (.nd (rvl (tr Y 1 f)))) s' 34 := by
    unfold lp; rw [es, ef, per_tr]
    constructor
    · intro h3 q h4 h5
      have := key (q - per Y) (by omega)
      rw [sub_add_cancel, h3 _ (by omega) (by omega)] at this
      rw [this, ← sub_add_cancel q (per Y : ℤ), ht]; simp
    · intro h3 q h4 h5
      have := key q h4
      rw [h3 _ (by omega) (by omega), ht] at this
      rcases hq : Pi X (.nd (rvl f)) q with _ | x
      · rw [hq] at this; cases this
      · rw [hq] at this; rw [MulAction.injective _ (Option.some.inj this)]
  rcases s.g_cases with c | c <;> rcases s'.g_cases with c' | c'
  · rw [c, c']
  · have := g1.mpr (this.mpr (g2.mp c')); omega
  · have := g2.mpr (this.mp (g1.mp c)); omega
  · rw [c, c']

end EB
