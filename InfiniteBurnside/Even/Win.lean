import InfiniteBurnside.Even.Move

/-! A window on a later line fixes the reading: starts, and the lines without long runs. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V : ℤ → S.E} {b b' : Obj S}

/-- A marker that cannot be continued to the left. -/
def Sta (Y : ℤ → S.E) (N : ℕ) (Z : ℤ → S.E) (e : ℤ) : Prop := Mk Y N Z e ∧ Y (e - 1) ≠ Z (e - 1)

theorem Sta.lap {N : ℕ} {e : ℤ} (hY : Lin S Y) (h : Sta Y N Z e) (k : ℤ) :
    ∃ Z', per Z' = per Z ∧ Sta Y N Z' (e + k * per Y) := by
  have hp : per (EB.shf ((sh Y ^ k) • Z) (-(k * per Y))) = per Z := by rw [per_shf, per_smul]
  have key : ∀ q, Y q = EB.shf ((sh Y ^ k) • Z) (-(k * per Y)) q ↔ Y (q - k * per Y) = Z (q - k * per Y) := fun q => by
    simp only [shf_apply, Pi.smul_apply]
    have e1 := hY.sh_zpow k (q - k * per Y)
    rw [sub_add_cancel] at e1
    rw [← e1, ← sub_eq_add_neg]
    exact ⟨fun h => MulAction.injective _ h, fun h => by rw [h]⟩
  refine ⟨_, hp, ⟨(h.1.1.smul _).shf _, fun q h1 h2 => (key q).mpr (h.1.2 _ (by omega) (by rw [hp] at h2; omega))⟩, fun hc => h.2 ?_⟩
  have := (key _).mp hc
  rwa [show e + k * (per Y : ℤ) - 1 - k * per Y = e - 1 by ring] at this

theorem Sta.shf {N : ℕ} {e : ℤ} (h : Sta Y N Z e) (c : ℤ) : Sta (EB.shf Y c) N (EB.shf Z c) (e - c) :=
  ⟨h.1.shf c, by simp only [shf_apply]; rw [show e - c - 1 + c = e - 1 by ring]; exact h.2⟩

/-- There is a start in every lap. -/
theorem sta_at (R : Rules S n) (hY : Ltr Y) {N : ℕ} {e : ℤ} (h : Mk Y N Z e) (w : ℤ) :
    ∃ Z' σ, per Z' = per Z ∧ Sta Y N Z' σ ∧ w < σ ∧ σ ≤ w + per Y := by
  have hp := hY.1.pos
  obtain ⟨a, ⟨h1, h2⟩, hm⟩ := Int.exists_least_of_bdd (P := fun a => a ≤ e ∧ ∀ q, a ≤ q → q < e + N * per Z → Y q = Z q)
    ⟨e + N * per Z - (7 * per Z + per Y), fun a ha => by have := hY.short R h.1 ha.2; omega⟩ ⟨e, le_rfl, h.2⟩
  have h3 : Sta Y N Z a := ⟨⟨h.1, fun q h3 h4 => h2 q h3 (by omega)⟩, fun hc => by
    have := hm (a - 1) ⟨by omega, fun q h3 h4 => by
      by_cases c : q = a - 1
      · rw [c]; exact hc
      · exact h2 q (by omega) h4⟩
    omega⟩
  have e1 := Int.emod_nonneg (a - (w + 1)) (show (per Y : ℤ) ≠ 0 by omega)
  have e2 := Int.emod_lt_of_pos (a - (w + 1)) (show (0 : ℤ) < per Y by omega)
  have e3 := Int.emod_add_mul_ediv (a - (w + 1)) (per Y)
  have e4 : -((a - (w + 1)) / (per Y : ℤ)) * per Y = -((per Y : ℤ) * ((a - (w + 1)) / per Y)) := by ring
  obtain ⟨Z', p, m⟩ := h3.lap hY.1 (-((a - (w + 1)) / per Y))
  exact ⟨Z', _, p, m, by rw [e4]; omega, by rw [e4]; omega⟩

/-- **Contact step.** A current line that contains a piece of `Y` from before a start on ends before its marker does. -/
theorem stp (R : Rules S n) {N : ℕ} {σ : ℤ} (hm : Sta Y N Z σ) (hN : 15 ≤ N) (hV : Cur S V) {g t : ℤ} (hg : g < σ)
    (h : ∀ q, g ≤ q → q < t → Y q = V q) : t < σ + 15 * per Z := by
  by_contra hc
  have p := hm.1.1.1.pos
  have hN' : (15 : ℤ) * per Z ≤ N * per Z := by have := Nat.mul_le_mul_right (per Z) hN; exact_mod_cast this
  have : Z = V := cur_eq R hm.1.1 hV (a := σ) (b := σ + 15 * per Z) (fun q h1 h2 => by
    rw [← hm.1.2 q h1 (by omega), h q (by omega) (by omega)]) (Or.inl le_rfl)
  subst this
  exact hm.2 (h _ (by omega) (by omega))

/-- If the paths to the two ends of `V` separate before the place `P`, then `V` contains what follows later gaps. -/
theorem sepa (R : Rules S n) (hX : Cur S X) (hV : Cur S V) (nV : ¬ SL X V) {P : ℤ} (h : ¬ Cl X (.nd V) (.nd (rvl V)) P)
    {g : ℤ → S.E} (hg : Lin S g) {x d l : ℤ} (hx : P ≤ d)
    (hc : x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + 15 * per g ∧ l ≤ x + 15 * per g)
    (hon : On (Pi X (.nd V)) g x (x + 15 * per g)) : ∃ s, ∀ q ≥ l, Pi X (.nd V) q = some (V (q + s)) := by
  have p := hg.pos
  have o : Off X (.nd V) := off_nd nV
  have hz : (Obj.nd V).ok := hV.1
  have h0 := Pi_some (hon x le_rfl (by omega))
  have oX : Off V (.nd (rvl X)) := off_x nV
  have oX' : Off V (.nd (rvl (rvl X))) := off_x (fun h' => nV (sl_rvl_left h'))
  obtain ⟨b₁, d1⟩ := bf_exists R (u := .nd (rvl X)) hX.1.rvl hV.1 oX
  obtain ⟨b₂, d2⟩ := bf_exists R (u := .nd (rvl (rvl X))) hX.1.rvl.rvl hV.1 oX'
  have : b₁ < cw X (.nd V) + P ∨ b₂ < cw (rvl X) (.nd V) + P := by
    by_contra hc
    exact h ⟨fun q hq => (d1.1 q (by omega)).symm, fun q hq => (d2.1 q (by omega)).symm⟩
  rcases this with c | c
  · obtain ⟨s, hs⟩ := after_g R (u := .nd (rvl X)) hX.1.rvl hV.1 oX (hg.shf (- cw X (.nd V))) d1 (x := cw X (.nd V) + x)
      (d := cw X (.nd V) + d) (l := cw X (.nd V) + l) (by omega) (by rw [per_shf]; omega)
      ((hon.pth (by omega)).mono le_rfl (by rw [per_shf]; omega))
    refine ⟨cw X (.nd V) + s, fun q hq => ?_⟩
    rw [Pi_nn (by omega)]; unfold pth; rw [hs _ (by omega)]; congr 2; ring
  · have hon' : On (Pi (rvl X) (.nd V)) g x (x + 15 * per g) := by rw [Pi_rvl R hX.1 hz o]; exact hon
    obtain ⟨s, hs⟩ := after_g R (u := .nd (rvl (rvl X))) hX.1.rvl.rvl hV.1 oX' (hg.shf (- cw (rvl X) (.nd V))) d2
      (x := cw (rvl X) (.nd V) + x) (d := cw (rvl X) (.nd V) + d) (l := cw (rvl X) (.nd V) + l) (by omega) (by rw [per_shf]; omega)
      ((hon'.pth (by omega)).mono le_rfl (by rw [per_shf]; omega))
    refine ⟨cw (rvl X) (.nd V) + s, fun q hq => ?_⟩
    rw [← Pi_rvl R hX.1 hz o, Pi_nn (by omega)]; unfold pth; rw [hs _ (by omega)]; congr 2; ring

/-- The common end of `b` runs on the later line `Y` from the place `max 0 w` to the place `E`, and `σ` is the first start after `w`. -/
structure Wi (X : ℤ → S.E) (b : Obj S) (Y Z : ℤ → S.E) (N : ℕ) (w σ E : ℤ) : Prop where
  hY : Ltr Y
  st : Sta Y N Z σ
  hN : 15 ≤ N
  on : On (Pi X b) Y (max 0 w) E
  lo : w < σ
  h0 : 0 ≤ σ + per Y + 11 * per Z
  hL : Lv X b < cw X b + σ + 15 * per Z

theorem Wi.rs (R : Rules S n) {N : ℕ} {w σ E : ℤ} (h : Wi X b Y Z N w σ E) : 8 * (per Z : ℤ) < per Y ∧ 0 < per Z := by
  have := (h.st.1.mono h.hN).bound R h.hY; push_cast at this
  exact ⟨by omega, h.st.1.1.1.pos⟩

variable {U : ℤ → S.E} {a x k E v : ℤ}

/-- The prefix before k supplies every trace that returns from beyond k. -/
structure Fall (X : ℤ → S.E) (b : Obj S) (k : ℤ) : Prop where
  skip : ∀ U, ¬ Ps X (Pi X b) U k
  later : ∀ V x, Sg X (Pi X b) V x → k < x →
    bt X (.nd (rvl V)) = bt X b ∧ ∀ U a, a ≤ k →
      (Pb X V U a ↔ a < k ∧ Ps X (Pi X b) U a)

def Prior (X : ℤ → S.E) (b : Obj S) (k v : ℤ) : Prop :=
  (∃ U a, a < k ∧ Ps X (Pi X b) U a ∧ (∀ W c, c < k → Ps X (Pi X b) W c → c ≤ a) ∧ Vl X U v) ∨
    ((∀ U a, a < k → ¬ Ps X (Pi X b) U a) ∧ v = 2 * bt X b)

theorem prior_exists (R : Rules S n) (hX : Cur S X) (b : Obj S) (k : ℤ) : ∃ v, Prior X b k v := by
  rcases last_of (P := fun U a => a < k ∧ Ps X (Pi X b) U a) (Q := k) (fun _ _ h => h.1.le) with no | ⟨U,a,⟨l,p⟩,mx⟩
  · exact ⟨_, Or.inr ⟨fun U a ha h => no U a ⟨ha,h⟩, rfl⟩⟩
  obtain ⟨v,h⟩ := vl_exists R hX p.1.1 p.1.2.1
  exact ⟨v, Or.inl ⟨U,a,l,p,fun W c hc h => mx W c ⟨hc,h⟩,h⟩⟩

theorem Fall.rd (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (F : Fall X b k) (h : Prior X b k v) : Rd X b v := by
  have late : ∀ V x, Sg X (Pi X b) V x → k < x → Vl X V v := by
    intro V x hV hx
    obtain ⟨u,hu⟩ := vl_exists R hX hV.1 hV.2.1
    suffices u = v by rwa [← this]
    induction hu generalizing x with
    | ini V no =>
      rcases h with ⟨U,a,l,p,_⟩ | ⟨_,rfl⟩
      · exact (no U a (((F.later V x hV hx).2 U a l.le).mpr ⟨l,p⟩)).elim
      have := hV.1.1.pos
      rw [(front R hX hb o hV.1 hV.2.1 (by omega) hV.2.2.1).2.2.2, (F.later V x hV hx).1]; ring
    | nx V U a u p mx hu ih =>
      by_cases l : k < a
      · have f := fr_of R hX hb o hV
        exact ih a ((f.sg U a (f.pb R hX hV.1 hV.2.1 p.1).le).mp p.1.1) l
      obtain ⟨lt,pu⟩ := ((F.later V x hV hx).2 U a (by omega)).mp p
      rcases h with ⟨W,c,lc,pw,mw,hw⟩ | ⟨no,_⟩
      · have e := le_antisymm (mw U a lt pu) (mx W c (((F.later V x hV hx).2 W c lc.le).mpr ⟨lc,pw⟩))
        subst e
        rw [sg_eq R pu.1 pw.1] at hu
        exact hu.uniq R hw
      · exact (no U a lt pu).elim
  rcases h with ⟨U,a,l,p,m,h⟩ | ⟨no,e⟩
  · refine Or.inl ⟨U,a,p,fun W c hw hc => late W c hw.1 ?_,h⟩
    rcases lt_trichotomy c k with t | t | t
    · have := m W c t hw; omega
    · subst t; exact (F.skip W hw).elim
    · exact t
  by_cases ex : ∃ U a, Ps X (Pi X b) U a
  · obtain ⟨U,a,p⟩ := ex
    have l : k < a := by
      rcases lt_trichotomy a k with t | t | t
      · exact (no U a t p).elim
      · subst t; exact (F.skip U p).elim
      · exact t
    exact Or.inl ⟨U,a,p,fun W c hw hc => late W c hw.1 (by omega),late U a p.1 l⟩
  · push_neg at ex; exact Or.inr ⟨ex,e⟩

theorem rd_same (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b')
    (F : Fall X b k) (F' : Fall X b' k) (e : bt X b' = bt X b)
    (p : ∀ U a, a < k → (Ps X (Pi X b') U a ↔ Ps X (Pi X b) U a)) (h : Rd X b v) : Rd X b' v := by
  obtain ⟨u,hu⟩ := prior_exists R hX b k
  rw [h.uniq R (F.rd R hX hb o hu)]
  apply F'.rd R hX hb' o'
  rcases hu with ⟨U,a,l,h,m,w⟩ | ⟨no,rfl⟩
  · exact Or.inl ⟨U,a,l,(p U a l).mpr h,fun W c lt h' => m W c lt ((p W c lt).mp h'),w⟩
  · exact Or.inr ⟨fun U a l h => no U a l ((p U a l).mp h),by rw [e]⟩

/-- Prefix agreement through the first missing edge preserves a pass in both directions. -/
theorem ps_before (R : Rules S n) {t t' : ℤ → Option S.E} (ag : ∀ q < E, t' q = t q)
    (h : Sg X t U a) (no : ¬ On t U a E) : Ps X t' U a ↔ Ps X t U a := by
  have bound : ∀ m, On t U a m → m < E := fun m hm => by
    by_contra hc; exact no (hm.mono le_rfl (by omega))
  have l := bound _ h.2.2.1
  unfold Ps
  rw [gt_loc R ag h l.le]
  constructor
  · rintro ⟨_,p⟩
    have e : a + gt X t U a * per U < E := by
      by_contra hc; exact no (fun q h1 h2 => by rw [← ag q h2]; exact p q h1 (by omega))
    exact ⟨h, fun q h1 h2 => by rw [← ag q (by omega)]; exact p q h1 h2⟩
  · rintro ⟨_,p⟩
    have := bound _ p
    exact ⟨h.loc l.le ag,fun q h1 h2 => by rw [ag q (by omega)]; exact p q h1 h2⟩

/-- Earlier signals are proper common signals if the split follows their runs. -/
theorem pb_before (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (hV : Sg X (Pi X b) V x) (lt : a < x)
    (keep : Sg X (Pi X b) U a → ∃ d, (∀ q < d, Pi X (.nd (rvl V)) q = Pi X b q) ∧ ¬ On (Pi X b) U a d) :
    Pb X V U a ↔ Ps X (Pi X b) U a := by
  have f := fr_of R hX hb o hV
  constructor
  · rintro ⟨⟨h,_⟩,p | p⟩
    · exact (f.ps _ _ lt).mp p
    · have s := (f.sg _ _ lt.le).mp h
      obtain ⟨_,ag,no⟩ := keep s
      exact (ps_before R ag s no).mp p
  · intro p
    obtain ⟨_,ag,no⟩ := keep p.1
    exact ⟨⟨(f.sg _ _ lt.le).mpr p.1,((ps_before R ag p.1 no).mpr p).1⟩,Or.inl ((f.ps _ _ lt).mpr p)⟩

/-- A line without 27 laps on it, and a line `V` that is followed beyond `E`: both ends of `V` agree with `b` for a while. -/
theorem Wi.late (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {w σ E : ℤ} (W : Wi X b Y Z 15 w σ E)
    (hE : σ + 4 * per Y + 15 * per Z ≤ E) {a : ℤ} (hV : Sg X (Pi X b) V a) (h : On (Pi X b) V a E) :
    Cl X (.nd V) (.nd (rvl V)) (σ + 2 * per Y + 10 * per Z) := by
  by_contra hc
  obtain ⟨r1, r2⟩ := W.rs R
  have lo := W.lo
  have h0 := W.h0
  have pV := hV.1.1.pos
  obtain ⟨_, f1, _, _⟩ := front R hX hb o hV.1 hV.2.1 (a := a) (y := max E (a + 27 * per V)) (by omega) (fun q h1 h2 => by
    by_cases c : q < E
    · exact h q h1 c
    · exact hV.2.2.1 q h1 (by omega))
  obtain ⟨Z₃, p, m⟩ := W.st.lap W.hY.1 3
  obtain ⟨Z₄, p4, m4⟩ := W.st.lap W.hY.1 4
  obtain ⟨s, hs⟩ := sepa R hX hV.1 hV.2.1 hc m.1.1.1 (x := σ + 3 * per Y) (d := max (σ + 3 * per Y) (σ + 2 * per Y + 10 * per Z))
    (l := σ + 3 * per Y + 8 * per Z) (by omega) (by rw [p]; omega) (fun q h1 h2 => by
      rw [p] at h2
      rw [f1 q (by omega), W.on q (by omega) (by omega), m.1.2 q h1 (by rw [p]; push_cast; exact h2)])
  have := stp R m4 le_rfl (hV.1.shf s) (g := σ + 3 * per Y + 8 * per Z) (t := E) (by omega) (fun q h1 h2 => by
    have e1 := hs q h1
    rw [f1 q (by omega), W.on q (by omega) h2] at e1; exact Option.some.inj e1)
  rw [p4] at this; omega

theorem Wi.piece (R : Rules S n) {w σ : ℤ} {N : ℕ} (W : Wi X b Y Z N w σ E)
    {i : ℤ} (hi : 3 ≤ i) (hE : σ + i * per Y + 15 * per Z ≤ E)
    (hV : Cur S V) (ha : a < σ + i * per Y) : ¬ On (Pi X b) V a E := by
  obtain ⟨p,r⟩ := W.rs R
  have lo := W.lo
  have h0 := W.h0
  have := Int.mul_le_mul_of_nonneg_right hi (Int.natCast_nonneg (per Y))
  obtain ⟨Z',ep,m⟩ := W.st.lap W.hY.1 i
  intro h
  have := stp R m W.hN hV (g := max a (max 0 w)) (t := E) (by omega) (fun q l u => by
    have e := h q (by omega) u
    rw [W.on q (by omega) u] at e; exact Option.some.inj e)
  rw [ep] at this; omega

theorem Wi.one (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {w σ : ℤ}
    (W : Wi X b Y Z 15 w σ E) (hE : σ + 4 * per Y + 15 * per Z ≤ E) (no : ¬ Has Y 27) :
    Fall X b (σ + 2 * per Y + 10 * per Z) ∧
    ∀ U a, a < σ + 2 * per Y + 10 * per Z → Sg X (Pi X b) U a → ¬ On (Pi X b) U a E := by
  obtain ⟨r1,r2⟩ := W.rs R
  have lo := W.lo
  have h0 := W.h0
  have hL := W.hL
  let k := σ + 2 * (per Y : ℤ) + 10 * per Z
  have early : ∀ U a, a ≤ k → Sg X (Pi X b) U a → ¬ On (Pi X b) U a k := by
    intro U a l h on
    have nn := h.nn
    have short := W.piece R (i := 4) (by decide) hE h.1 (a := a) (by unfold k at l; omega)
    have len : a + 27 * per U < E := by by_contra hc; exact short (h.2.2.1.mono le_rfl (by omega))
    by_cases c : max 0 w ≤ a
    · exact no ⟨U,a,h.1,fun q h1 h2 => by
        push_cast at h2
        have e := h.2.2.1 q h1 h2
        rw [W.on q (by omega) (by omega)] at e; exact Option.some.inj e⟩
    have := stp R W.st le_rfl h.1 (g := max 0 w) (t := k) (by omega) (fun q h1 h2 => by
      have e := on q (by omega) h2
      rw [W.on q h1 (by unfold k at h2; omega)] at e; exact Option.some.inj e)
    unfold k at this; omega
  have skip : ∀ U, ¬ Sg X (Pi X b) U k := fun U h => early U k le_rfl h (fun _ l u => by omega)
  refine ⟨⟨fun U p => skip U p.1, ?_⟩,fun U a l h => W.piece R (i := 4) (by decide) hE h.1 (by omega)⟩
  intro V x hV hx
  have on : On (Pi X b) V x E := by
    by_contra hc
    have len : x + 27 * per V < E := by by_contra h; exact hc (hV.2.2.1.mono le_rfl (by omega))
    exact no ⟨V,x,hV.1,fun q h1 h2 => by
      push_cast at h2
      have e := hV.2.2.1 q h1 h2
      rw [W.on q (by omega) (by omega)] at e; exact Option.some.inj e⟩
  have cl := W.late R hX hb o hE hV on
  have p := hV.1.1.pos
  obtain ⟨c1,f1,_,bt1⟩ := front R hX hb o hV.1 hV.2.1 (a := x) (y := max E (x + 27 * per V)) (by omega)
    (fun q l u => by by_cases c : q < E; exact on q l c; exact hV.2.2.1 q l (by omega))
  have hz : (Obj.nd V).ok := hV.1.1
  have hz' : (Obj.nd (rvl V)).ok := hV.1.1.rvl
  have ov := off_nd hV.2.1
  have ov' := off_nd (nl_rvl hV.2.1)
  obtain ⟨Z₂,p2,m2⟩ := W.st.lap W.hY.1 2
  have arc : On (Pi X b) Z₂ (σ + 2 * per Y + 3 * per Z) (σ + 2 * per Y + 3 * per Z + 7 * per Z₂) := fun q l u => by
    rw [p2] at u; rw [W.on q (by omega) (by omega),m2.1.2 q (by omega) (by rw [p2]; push_cast; omega)]
  have arc' : On (Pi X (.nd V)) Z₂ (σ + 2 * per Y + 3 * per Z) (σ + 2 * per Y + 3 * per Z + 7 * per Z₂) :=
    fun q l u => by rw [f1 q (by rw [p2] at u; omega)]; exact arc q l u
  have cc := cl.cw R hX.1 hz ov hz' ov' m2.1.1.1 (by rw [p2]; omega) arc'
  constructor
  · have l1 : Lv X (.nd V) = Lv X b := ((Lv_spec R hX.1 hb o).agree (e := cw X b + E) (by omega) (fun q hq => c1.1 q (by omega))).eq
    have w1 := (c1.cw R hX.1 hb o hz ov m2.1.1.1 (by rw [p2]; omega) arc).1
    exact (cl.bt R hX.1 hz ov hz' ov' cc (by omega) (Or.inl (by omega))).trans bt1
  · intro U a l
    rw [pb_before R hX hb o hV (lt_of_le_of_lt l hx) (fun h =>
      ⟨k,fun q hq => (cl.pi R hX.1 hz ov hz' ov' m2.1.1.1 (by rw [p2]; omega) arc' q hq).trans
        (f1 q (by unfold k at hq; omega)),early U a l h⟩)]
    exact ⟨fun h => ⟨lt_of_le_of_ne l (by rintro rfl; exact skip _ h.1),h⟩,And.right⟩

end EB
