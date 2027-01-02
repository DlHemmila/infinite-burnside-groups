import InfiniteBurnside.Even.Gate

/-! The sharper window. Work on the finite prefix shared by the two objects. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V f f' : ℤ → S.E} {b b' : Obj S} {a x w σ E d v : ℤ}

structure Zone (X : ℤ → S.E) (b : Obj S) (Y Z : ℤ → S.E) (w σ E : ℤ) : Prop where
  win : Wi X b Y Z 27 w σ E
  ok : b.ok
  off : Off X b
  nn : 0 ≤ σ + 19 * per Z
  len : σ + 5 * per Y + 15 * per Z ≤ E
  mx : ∀ U a, Mk Y 27 U a → per U ≤ per Z

theorem Zone.bounds (R : Rules S n) (W : Zone X b Y Z w σ E) :
    20 * (per Z : ℤ) < per Y ∧ max 0 w < σ + per Y ∧ 0 < per Z := by
  have := W.win.st.1.bound R W.win.hY
  push_cast at this
  have := W.nn
  have := W.win.lo
  have p := W.win.st.1.1.1.pos
  omega

theorem Zone.early (R : Rules S n) (W : Zone X b Y Z w σ E) (h : Sg X (Pi X b) f a)
    (hi : a ≤ σ + 4 * per Y) : a + 27 * per f < E ∧ ¬ On (Pi X b) f a E := by
  have := W.win.hY.1.pos
  have no := W.win.piece R (i := 5) (by decide) W.len h.1 (a := a) (by omega)
  exact ⟨by by_contra hc; exact no (h.2.2.1.mono le_rfl (by omega)),no⟩

theorem Zone.str (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 4 * per Y) : Sg X (Pi X b) f a ↔ Str Y f a := by
  obtain ⟨bd,l,p⟩ := W.bounds R
  have e := W.len
  constructor
  · intro h
    exact (W.win.sg R hX W.ok W.off (by omega) (by omega) (W.early R h hi).1.le).mp h
  · intro h
    have := W.mx _ _ ⟨h.1,fun q l u => h.2.1 q l (by push_cast at u; exact u)⟩
    exact (W.win.sg R hX W.ok W.off (by omega) (by omega) (by omega)).mpr h

theorem Zone.small (R : Rules S n) (W : Zone X b Y Z w σ E)
    (h : Sg X (Pi X b) f a) (lo : max 0 w ≤ a) (hi : a ≤ σ + 4 * per Y) : per f ≤ per Z := by
  have := (W.early R h hi).1
  refine W.mx f a ⟨h.1,fun q l u => ?_⟩
  push_cast at u
  have e := h.2.2.1 q l u
  rw [W.win.on q (by omega) (by omega)] at e; exact Option.some.inj e

theorem Zone.safe (R : Rules S n) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 4 * per Y)
    (h : Sg X (Pi X b) V x) (l : x < a) (p : per Z < per V) : ¬ On (Pi X b) V x a := by
  intro run
  have start : x < max 0 w := by
    by_contra hc; exact (not_lt_of_ge (W.small R h (by omega) (by omega))) p
  have nn := h.nn
  have := W.win.lo
  have e := W.len
  obtain ⟨bd,_,pz⟩ := W.bounds R
  have := stp R W.win.st W.win.hN h.1 (g := max 0 w) (t := a) (by omega) (fun q l u => by
    have eq := run q (by omega) u
    rw [W.win.on q l (by omega)] at eq; exact Option.some.inj eq)
  omega

theorem Zone.clean (R : Rules S n) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 4 * per Y) (p : per f = per Z) : ¬ Overhang X (Pi X b) f a := by
  rintro ⟨V,x,h,l,big,run⟩
  exact W.safe R lo hi h l (by omega) (run.mono le_rfl (by omega))

/-- The next copy of this very piece bounds all candidate starts.
A signal after the copy would have to split at least eight laps into it. -/
theorem Zone.reach (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 3 * per Y) (p : per f = per Z)
    (h : Sg X (Pi X b) f a) (D : Branch X b V x d) (run : On (Pi X b) f a d) :
    x ≤ a + per Y := by
  obtain ⟨bd,l,pz⟩ := W.bounds R
  have en : d < E := by
    by_contra hc; exact (W.early R h (by omega)).2 (run.mono le_rfl (by omega))
  have small := W.win.hY.short R h.1 (x := a) (y := d) (fun q l1 l2 => by
    have e := run q l1 l2; rw [W.win.on q (by omega) (by omega)] at e; exact Option.some.inj e)
  have ht := ((W.str R hX lo (by omega)).mp h).tr W.win.hY.1 1
  rw [one_mul] at ht
  have next := (W.str R hX (by omega) (by omega)).mpr ht
  by_contra hc
  have := (D.low _ _ next (by omega)).1
  rw [per_tr] at this; omega

/-- Restrict extension tests to one lap of candidate starts. -/
theorem Zone.test (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 3 * per Y) (p : per f = per Z)
    (h : Sg X (Pi X b) f a) (short : ¬ On (Pi X b) f a (a + 39 * per f)) :
    ExtendsAt X b f a ↔ ∃ V x, Str Y V x ∧ a < x ∧ x ≤ a + per Y ∧
      On (Pi X (.nd (rvl V))) f a (a + 39 * per f) := by
  constructor
  · rintro ⟨V,x,k,l,on⟩
    obtain ⟨d,D⟩ := branch R hX W.ok W.off h k l
    have bound := W.reach R hX lo hi p h D (D.extends_run h l short on).1
    exact ⟨V,x,(W.str R hX (by omega) (by omega)).mp k,l,bound,on⟩
  · rintro ⟨V,x,k,l,bound,on⟩
    exact ⟨V,x,(W.str R hX (by omega) (by omega)).mpr k,l,on⟩

/-- Count the eligible starts by disjoint union with the intervening big pieces. -/
theorem Zone.count (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 3 * per Y) :
    (Ct X (Pi X b) (per Z) a).ncard = (Ct X (Pi X b) (per Z) (σ + per Y)).ncard +
      Kn Y (per Z) (σ + per Y) a := by
  let t := Pi X b
  let a₀ := σ + (per Y : ℤ)
  have l := (W.bounds R).2.1
  have sm : ∀ U y, Sg X t U y → a₀ ≤ y → y < a → per U ≤ per Z := by
    intro U y h l' u
    unfold a₀ at l'; exact W.small R h (by omega) (by omega)
  have eq : Ct X t (per Z) a = Ct X t (per Z) a₀ ∪ {y | (a₀ ≤ y ∧ y < a) ∧ Big Y (per Z) y} := by
    ext y
    constructor
    · rintro ⟨u,⟨U,h,p,n⟩,m⟩
      rcases lt_or_ge y a₀ with c | c
      · exact Or.inl ⟨c,⟨U,h,p,n⟩,fun V x k l' u' => m V x k l' (u'.trans_le lo)⟩
      · exact Or.inr ⟨⟨c,u⟩,U,(W.str R hX c (by omega)).mp h,p⟩
    · rintro (⟨u,k,m⟩ | ⟨⟨l',u⟩,U,h,p⟩)
      · refine ⟨u.trans_le lo,k,fun V x h l' u' => ?_⟩
        rcases lt_or_ge x a₀ with c | c
        · exact m V x h l' c
        · exact sm V x h c u'
      · exact ⟨u,⟨U,(W.str R hX l' (by omega)).mpr h,p,W.clean R l' (by omega) p⟩,
          fun V x k lt u' => sm V x k (l'.trans lt.le) u'⟩
  have fin : (Ct X t (per Z) a₀).Finite := by
    refine (Set.finite_Ico 0 a₀).subset ?_
    rintro y ⟨u,⟨U,h,_⟩,_⟩; exact ⟨h.nn,u⟩
  unfold Kn
  rw [eq,Set.ncard_union_eq _ fin (kn_fin a₀ a)]
  rw [Set.disjoint_left]; exact fun _ h k => (not_lt_of_ge k.1.1) h.1

/-- Across two windows, the same short big piece has the same test.
Here the back paths use exactly the same observer and target. -/
theorem Zone.lock (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E) (W' : Zone X b' Y Z w σ E)
    (ag : ∀ q < E, Pi X b' q = Pi X b q)
    (fail : ∀ u, Rd X b u → Rd X b' u → False)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 3 * per Y) (p : per f = per Z)
    (pass : Ps X (Pi X b) f a) (test : On (Pi X b) f a (a + 39 * per f) ∨ ExtendsAt X b f a)
    {u : ℤ} (hu : Vl X f u) : Rd X b u := by
  obtain ⟨bd,l,pz⟩ := W.bounds R
  refine passed R hX W.ok W.off pass hu (fun V x d D lt on => ?_) test
  have := W.reach R hX lo hi p pass.1 D on
  have early := W.early R D.sg (by omega)
  refine ⟨by have := W.small R D.sg (by omega) (by omega); omega,fun run => ?_⟩
  have len : x + 46 * per V < E := by by_contra hc; exact early.2 (run.mono le_rfl (by omega))
  obtain ⟨v,hv⟩ := vl_exists R hX D.sg.1 D.sg.2.1
  exact fail v (long_vl R hX W.ok W.off D.sg run hv)
    (long_vl R hX W'.ok W'.off (D.sg.loc early.1.le ag)
      (fun q l h => by rw [ag q (by omega)]; exact run q l h) hv)

/-- Under disagreement the big piece is short, and the high gate is
equivalent to the existence of an extending back path. -/
theorem gate_iff (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E) (W' : Zone X b' Y Z w σ E)
    (ag : ∀ q < E, Pi X b' q = Pi X b q) (base : bt X b' = bt X b)
    (hv : Rd X b v) (fail : ¬ Rd X b' v)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 3 * per Y) (p : per f = per Z) (str : Str Y f a) :
    ¬ On (Pi X b) f a (a + 39 * per f) ∧
    (EWords.tm (Ct X (Pi X b) (per Z) a).ncard = true ↔ ExtendsAt X b f a) := by
  have h := (W.str R hX lo (by omega)).mpr str
  have h' := (W'.str R hX lo (by omega)).mpr str
  have early := W.early R h (by omega)
  have pass := ps_before R ag h early.2
  have dis : ∀ u, Rd X b u → Rd X b' u → False := fun u h1 h2 => fail (by rw [hv.uniq R h1]; exact h2)
  have lock : Ps X (Pi X b) f a → (On (Pi X b) f a (a + 39 * per f) ∨ ExtendsAt X b f a) →
      (On (Pi X b') f a (a + 39 * per f) ∨ ExtendsAt X b' f a) → False := by
    intro ps t t'
    obtain ⟨u,hu⟩ := vl_exists R hX h.1 h.2.1
    exact dis u (W.lock R hX W' ag dis lo hi p ps t hu)
      (W'.lock R hX W (fun q l => (ag q l).symm) (fun v a b => dis v b a) lo hi p (pass.mpr ps) t' hu)
  have gate : gt X (Pi X b) f a = if EWords.tm (Ct X (Pi X b) (per Z) a).ncard then 39 else 27 := by
    unfold gt; rw [if_neg (W.clean R lo (by omega) p),p]
  have same : On (Pi X b') f a (a + 39 * per f) ↔ On (Pi X b) f a (a + 39 * per f) := by
    constructor
    · intro run
      have l : a + 39 * per f < E := by
        by_contra hc; exact early.2 (fun q l u => by rw [← ag q u]; exact run q l (by omega))
      exact fun q h1 h2 => by rw [← ag q (by omega)]; exact run q h1 h2
    · intro run
      have l : a + 39 * per f < E := by by_contra hc; exact early.2 (run.mono le_rfl (by omega))
      exact fun q h1 h2 => by rw [ag q (by omega)]; exact run q h1 h2
  have short : ¬ On (Pi X b) f a (a + 39 * per f) := fun run =>
    lock ⟨h,by rw [gate]; split; exact run; exact h.2.2.1⟩ (Or.inl run) (Or.inl (same.mpr run))
  have short' := mt same.mp short
  have test : ExtendsAt X b' f a ↔ ExtendsAt X b f a :=
    (W'.test R hX lo hi p h' short').trans (W.test R hX lo hi p h short).symm
  refine ⟨short,?_,?_⟩
  · intro tm
    by_contra no
    rw [if_pos tm] at gate
    have gate' := (gt_loc R ag h early.1.le).trans gate
    have F := unpassed R hX W.ok W.off h gate short no
      (fun U y s l big => W.safe R lo (by omega) s l (by omega))
    have F' := unpassed R hX W'.ok W'.off h' gate' short' (mt test.mp no)
      (fun U y s l big => W'.safe R lo (by omega) s l (by omega))
    have f1 := fr_of R hX W.ok W.off h
    have f2 := fr_of R hX W'.ok W'.off h'
    exact fail (rd_same R hX W.ok W.off W'.ok W'.off F F' base
      (fun U x l => (f2.ps U x l).symm.trans (f1.ps U x l)) hv)
  · intro t
    by_contra low
    exact lock ⟨h,by rw [gate,if_neg low]; exact h.2.2.1⟩ (Or.inr t) (Or.inr (test.mpr t))

/-- Periodicity is proved for the whole existential test. Reindex
the witness in the reverse implication with the inverse shift. -/
theorem gate_per (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E)
    (lo : σ + per Y ≤ a) (hi : a ≤ σ + 2 * per Y) (p : per f = per Z) (str : Str Y f a)
    (short : ¬ On (Pi X b) f a (a + 39 * per f))
    (short' : ¬ On (Pi X b) (tr Y 1 f) (a + per Y) (a + per Y + 39 * per (tr Y 1 f))) :
    ExtendsAt X b f a ↔ ExtendsAt X b (tr Y 1 f) (a + per Y) := by
  have hY := W.win.hY.1
  have st' := str.tr hY 1
  rw [one_mul] at st'
  have h := (W.str R hX lo (by omega)).mpr str
  have h' := (W.str R hX (by omega) (by omega)).mpr st'
  rw [W.test R hX lo (by omega) p h short,W.test R hX (by omega) (by omega) (by rw [per_tr,p]) h' short']
  constructor
  · rintro ⟨V,x,k,l,u,on⟩
    have k' := k.tr hY 1
    rw [one_mul] at k'
    exact ⟨_,_,k',by omega,by omega,(back39_per R hX W.ok W.off h h'
      ((W.str R hX (by omega) (by omega)).mpr k) ((W.str R hX (by omega) (by omega)).mpr k') l).mp on⟩
  · rintro ⟨V,x,k,l,u,on⟩
    have k' := k.tr hY (-1)
    rw [neg_one_mul,← sub_eq_add_neg] at k'
    have kt := k'.tr hY 1
    rw [one_mul,sub_add_cancel] at kt
    have eq := k.uniq R kt
    rw [eq] at on
    refine ⟨_,_,k',by omega,by omega,(back39_per R hX W.ok W.off h h'
      ((W.str R hX (by omega) (by omega)).mpr k') ?_ (by omega)).mpr on⟩
    rw [sub_add_cancel]; exact (W.str R hX (by omega) (by omega)).mpr kt

theorem Wi.two (R : Rules S n) (hX : Cur S X) (W : Zone X b Y Z w σ E) (W' : Zone X b' Y Z w σ E)
    (ag : ∀ q < E, Pi X b' q = Pi X b q) (base : bt X b' = bt X b)
    (hv : Rd X b v) : Rd X b' v := by
  by_contra fail
  have hY := W.win.hY.1
  have hp := hY.pos
  let a₀ := σ + (per Y : ℤ)
  have first : Big Y (per Z) σ :=
    ⟨Z,⟨W.win.st.1.1,fun q l u => W.win.st.1.2 q l (by push_cast; exact u),W.win.st.2⟩,rfl⟩
  have B : Big Y (per Z) a₀ := (big_iff hY).mpr first
  have pos : 0 < Kn Y (per Z) a₀ (a₀ + per Y) := by
    unfold Kn; rw [Set.ncard_pos (kn_fin a₀ _)]; exact ⟨a₀,⟨le_rfl,by omega⟩,B⟩
  refine EWords.tm_no_overlap _ pos (Ct X (Pi X b) (per Z) a₀).ncard (fun i hi => ?_)
  obtain ⟨a,⟨f,h,p⟩,l,u,k⟩ := kn_enum hY B i hi
  have h' := h.tr hY 1
  rw [one_mul] at h'
  unfold a₀ at *
  obtain ⟨s,t⟩ := gate_iff R hX W W' ag base hv fail l (by omega) p h
  obtain ⟨s',t'⟩ := gate_iff R hX W W' ag base hv fail (by omega) (by omega) (by rw [per_tr,p]) h'
  have eq := t.trans ((gate_per R hX W l (by omega) p h s s').trans t'.symm)
  rw [W.count R hX l (by omega),W.count R hX (a := a + per Y) (by omega) (by omega),
    kn_per hY l,k,← add_assoc] at eq
  exact Bool.eq_iff_iff.mpr eq

/-- The three types of a later line, with the first start `σ` after `w`. `D` is the length that fixes a reading. -/
def KK (Y Z : ℤ → S.E) (w σ D : ℤ) : Prop := w < σ ∧ σ ≤ w + per Y ∧
  ((Sta Y 15 Z σ ∧ ¬ Has Y 27 ∧ D = σ - w + 4 * per Y + 15 * per Z) ∨
   (Sta Y 27 Z σ ∧ (∀ Z' e', Mk Y 27 Z' e' → per Z' ≤ per Z) ∧ D = σ - w + 5 * per Y + 15 * per Z) ∨
   (Sta Y 46 Z σ ∧ D = σ - w + per Y + 46 * per Z))

/-- The strict margin holds for every choice of the marked window. -/
theorem KK.bound (R : Rules S n) (hY : Ltr Y) {D : ℤ} (hk : KK Y Z w σ D) :
    8 * D < 55 * per Y := by
  obtain ⟨_,u,hk⟩ := hk
  rcases hk with ⟨h,_,rfl⟩ | ⟨h,_,rfl⟩ | ⟨h,rfl⟩ <;>
    have bd := h.1.bound R hY <;> push_cast at bd <;> omega

theorem kk_at (R : Rules S n) (hY : Ltr Y) (w : ℤ) : ∃ Z σ D, KK Y Z w σ D ∧ 8 * D ≤ 55 * per Y := by
  by_cases h1 : Has Y 46
  · obtain ⟨Z, e, h⟩ := h1
    obtain ⟨Z', σ, _, m, a, b⟩ := sta_at R hY h w
    have bd := m.1.bound R hY
    push_cast at bd
    exact ⟨Z', σ, _, ⟨a, b, Or.inr (Or.inr ⟨m, rfl⟩)⟩, by omega⟩
  by_cases h2 : Has Y 27
  · obtain ⟨m, ⟨Z₁, e₁, h1, h2⟩, hm⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ Z' e', Mk Y 27 Z' e' ∧ (per Z' : ℤ) = m)
      ⟨per Y, fun m hm => by obtain ⟨Z', e', h1, h2⟩ := hm; have := h1.bound R hY; push_cast at this; omega⟩
      (by obtain ⟨Z', e', h⟩ := h2; exact ⟨_, Z', e', h, rfl⟩)
    obtain ⟨Z', σ, p, m', a, b⟩ := sta_at R hY h1 w
    have bd := m'.1.bound R hY
    push_cast at bd
    exact ⟨Z', σ, _, ⟨a, b, Or.inr (Or.inl ⟨m', fun Z' e' h => by have := hm _ ⟨Z', e', h, rfl⟩; omega, rfl⟩)⟩, by omega⟩
  · obtain ⟨Z, e, h⟩ := hY.has R
    obtain ⟨Z', σ, _, m, a, b⟩ := sta_at R hY h w
    have bd := m.1.bound R hY
    push_cast at bd
    exact ⟨Z', σ, _, ⟨a, b, Or.inl ⟨m, h2, rfl⟩⟩, by omega⟩

/-- Two objects behind the same path, when the paths from the other end of `X` join at the place `u`, before an arc. -/
theorem win_set (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b') {y u A : ℤ} {g : ℤ → S.E}
    (hg : Lin S g) (h1 : On (pth X b) g A (A + 7 * per g)) (hu : u ≤ A) (hA : A + 7 * per g ≤ y) (hag : ∀ q < y, pth X b' q = pth X b q)
    (hL : Lv X b < y) (j : ∃ σ : ℤ, ∀ q ≥ u, pth (rvl X) b (q + σ) = pth X b q) (j' : ∃ σ : ℤ, ∀ q ≥ u, pth (rvl X) b' (q + σ) = pth X b' q) :
    cw X b ≤ u ∧ cw X b' = cw X b ∧ (∀ q < y - cw X b, Pi X b' q = Pi X b q) ∧ bt X b' = bt X b := by
  have pg := hg.pos
  have h1' : On (pth X b') g A (A + 7 * per g) := fun q h2 h3 => by rw [hag q (by omega)]; exact h1 q h2 h3
  have setup : ∀ b : Obj S, b.ok → Off X b → On (pth X b) g A (A + 7 * per g) → (∃ σ : ℤ, ∀ q ≥ u, pth (rvl X) b (q + σ) = pth X b q) →
      cw X b ≤ u ∧ (∀ q ≥ u, pth (rvl X) b (q + (cw (rvl X) b - cw X b)) = pth X b q) := by
    rintro b hb o h1 ⟨σ, h2⟩
    have C := cw_spec R hX.1 hb o
    obtain ⟨c1, c2⟩ := C.key R hX.1 hb o hg (x := A) (c := σ) h1 (fun q h3 h4 => by simp only; rw [h2 q (by omega)]; exact h1 q h3 h4)
    have w1 : cw X b ≤ u := by
      by_contra hc
      have := h2 (cw X b - 1) (by omega)
      rw [c1, show cw X b - 1 + (cw (rvl X) b - cw X b) = cw (rvl X) b - 1 by ring] at this
      exact C.ne this.symm
    exact ⟨w1, by rw [← c1]; exact h2⟩
  obtain ⟨w1, j1⟩ := setup b hb o h1 j
  obtain ⟨_, j2⟩ := setup b' hb' o' h1' j'
  set w := cw X b with hw
  set σ := cw (rvl X) b - w with hσ
  set σ' := cw (rvl X) b' - cw X b' with hσ'
  -- both paths from the other end agree, too
  have both : ∀ q < y + σ, pth (rvl X) b' q = pth (rvl X) b q := by
    have pX : ∀ b q, pth (rvl X) b q = T (S := S) (.nd X) b q := fun b q => by unfold pth; rw [rvl_rvl]
    have key := T_same R (u := .nd X) (v := b) (v' := b') hX.1 hb hb' o.1 o'.1 (hg.shf (-σ)) (x := A + σ) (c := σ' - σ)
      (m := 7 * per g) (by rw [per_shf])
      (fun q h3 h4 => by
        push_cast at h4
        have e1 := j1 (q - σ) (by omega)
        rw [pX, sub_add_cancel, h1 _ (by omega) (by omega)] at e1; rw [e1]; rfl)
      (fun q h3 h4 => by
        push_cast at h4
        have e1 := j2 (q - σ) (by omega)
        rw [pX, h1' _ (by omega) (by omega)] at e1
        simp only; rw [show q + (σ' - σ) = q - σ + σ' by ring, e1]; rfl)
    intro q hq
    by_cases c : q < A + σ + 7 * per g
    · rw [pX, pX]; exact (key.2 q (by push_cast; omega)).symm
    · have e1 := j1 (q - σ) (by omega)
      have e2 := j2 (q - σ) (by omega)
      rw [show q - σ + σ' = q by omega, hag _ (by omega), ← e1, sub_add_cancel] at e2
      exact e2
  have cl : Cl X b b' (y - w) := ⟨fun q hq => hag q (by omega), fun q hq => both q (by omega)⟩
  have bl : On (Pi X b) (shf g w) (A - w) (A - w + 7 * per (shf g w)) := fun q h2 h3 => by
    rw [per_shf] at h3
    rw [Pi_nn (by omega), h1 _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring
  have cc := cl.cw R hX.1 hb o hb' o' (hg.shf w) (by rw [per_shf]; omega) bl
  exact ⟨w1, cc.1, cl.pi R hX.1 hb o hb' o' (hg.shf w) (by rw [per_shf]; omega) bl,
    cl.bt R hX.1 hb o hb' o' cc (by omega) (Or.inl (by omega))⟩

/-- **Window.** Two objects behind the same window have the same reading. -/
theorem window (R : Rules S n) (hX : Cur S X) (hY : Ltr Y) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b') {w σ D y : ℤ}
    (hk : KK Y Z w σ D) (hon : On (pth X b) Y w y) (hy : w + D ≤ y) (hag : ∀ q < y, pth X b' q = pth X b q)
    {v : ℤ} (hv : Rd X b v) : Rd X b' v := by
  obtain ⟨lo, hi, hk⟩ := hk
  have pY := hY.1.pos
  obtain ⟨N, hN, st⟩ : ∃ N, 15 ≤ N ∧ Sta Y N Z σ := by
    rcases hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨15, le_rfl, h⟩
    · exact ⟨27, by norm_num, h⟩
    · exact ⟨46, by norm_num, h⟩
  have pZ := st.1.1.1.pos
  have bd := (st.1.mono hN).bound R hY
  push_cast at bd
  have hy2 : σ + per Y + 46 * per Z ≤ y ∨ σ + 4 * per Y + 15 * per Z ≤ y := by
    rcases hk with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  have hys : σ + 15 * per Z ≤ y := by omega
  have hL := Lv_spec R hX.1 hb o
  have hon' : On (pth X b') Y w y := fun q h1 h2 => by rw [hag q h2]; exact hon q h1 h2
  -- `X` is left soon
  have l0 : Lv X b < σ + 15 * per Z := by
    by_contra hc
    have := stp R st hN hX (g := w) (t := σ + 15 * per Z) lo (fun q h1 h2 => by
      have e1 := hL.1 q (by omega)
      rw [hon q h1 (by omega)] at e1; exact Option.some.inj e1)
    omega
  have l0' : Lv X b' = Lv X b := (hL.agree (e := y) (by omega) hag).eq
  have join : ∀ b : Obj S, b.ok → Off X b → Lv X b < σ + 15 * per Z → ∀ {g : ℤ → S.E}, Lin S g → ∀ {x d l : ℤ}, Lv X b < d →
      (x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + 15 * per g ∧ l ≤ x + 15 * per g) →
      On (pth X b) g x (x + 15 * per g) → ∃ s : ℤ, ∀ q ≥ l, pth (rvl X) b (q + s) = pth X b q := by
    intro b hb o _ g hg x d l hd hc h
    have hL := Lv_spec R hX.1 hb o
    rcases T_cut R (u := .nd (rvl X)) (v := b) (w := .nd X) hX.1.rvl hb hX.1 o.2 (adm_rev R hX.1) o.1 hg (x := x)
      (m := 15 * per g) le_rfl (d := d) (l := l) (by push_cast; omega) (fun q h1 h2 => by
        push_cast at h2; exact h q h1 h2) with h | ⟨s, h⟩
    · exact absurd (by have := h _ hd; rw [T_line R hX.1] at this; exact this.symm) hL.2
    · exact ⟨s, fun q hq => by unfold pth; rw [rvl_rvl]; exact h q hq⟩
  obtain ⟨Z₁, p1, m1⟩ := st.lap hY.1 1
  rcases hk with ⟨hm, h27, hD⟩ | hk
  · -- no long runs
    obtain ⟨Z₂, p2, m2⟩ := st.lap hY.1 2
    have jn : ∀ b : Obj S, b.ok → Off X b → Lv X b < σ + 15 * per Z → On (pth X b) Y w y →
        ∃ s : ℤ, ∀ q ≥ σ + per Y + 11 * per Z, pth (rvl X) b (q + s) = pth X b q := fun b hb o h hon =>
      join b hb o h m1.1.1.1 (x := σ + 1 * per Y) (d := max (σ + 1 * per Y) (Lv X b + 1)) (by omega) (by rw [p1]; omega) (fun q h1 h2 => by
        rw [p1] at h2
        rw [hon q (by omega) (by omega), m1.1.2 q h1 (by
          have : (15 : ℤ) * per Z₁ ≤ N * per Z₁ := by have := Nat.mul_le_mul_right (per Z₁) hN; exact_mod_cast this
          rw [p1] at this ⊢; omega)])
    have h15 : (15 : ℤ) * per Z₂ ≤ N * per Z₂ := by have := Nat.mul_le_mul_right (per Z₂) hN; exact_mod_cast this
    obtain ⟨w1, w2, w3, w4⟩ := win_set R hX hb o hb' o' (y := y) (u := σ + per Y + 11 * per Z) (A := σ + 2 * per Y + 3 * per Z) m2.1.1.1
      (fun q h1 h2 => by
        rw [hon q (by omega) (by rw [p2] at h2; omega), m2.1.2 q (by omega) (by rw [p2] at h2 h15 ⊢; omega)])
      (by omega) (by rw [p2]; omega) hag (by omega) (jn b hb o l0 hon) (jn b' hb' o' (by omega) hon')
    have mkW : ∀ b : Obj S, b.ok → Off X b → cw X b = cw X b' → On (pth X b) Y w y → Lv X b = Lv X b' →
        Wi X b (shf Y (cw X b')) (shf Z (cw X b')) 15 (w - cw X b') (σ - cw X b') (y - cw X b') := by
      intro b hb o e1 hon e2
      have W : Wi X b (shf Y (cw X b')) (shf Z (cw X b')) 15 (w - cw X b') (σ - cw X b') (y - cw X b') :=
        ⟨hY.shf _, hm.shf _, le_rfl, fun q h1 h2 => by
          rw [Pi_nn (by omega), e1, hon _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring,
          by omega, by rw [per_shf, per_shf]; omega, by rw [per_shf]; omega⟩
      exact W
    have one := (mkW b hb o w2.symm hon l0'.symm).one R hX hb o
      (by rw [per_shf, per_shf]; omega) (fun h => h27 h.of_shf)
    have two := (mkW b' hb' o' rfl hon' rfl).one R hX hb' o'
      (by rw [per_shf, per_shf]; omega) (fun h => h27 h.of_shf)
    have ag : ∀ q < y - cw X b', Pi X b' q = Pi X b q := fun q hq => w3 q (by omega)
    refine rd_same R hX hb o hb' o' one.1 two.1 w4 (fun U a l => ?_) hv
    exact ⟨fun p => (ps_before R (fun q hq => (ag q hq).symm) p.1 (two.2 U a l p.1)).mpr p,
      fun p => (ps_before R ag p.1 (one.2 U a l p.1)).mpr p⟩
  -- a line with long runs
  obtain ⟨M, hM, stM, hDM⟩ : ∃ M, 27 ≤ M ∧ Sta Y M Z σ ∧ σ + per Y + 46 * per Z ≤ y := by
    rcases hk with ⟨h, _, h'⟩ | ⟨h, h'⟩
    · have bd := h.1.bound R hY
      push_cast at bd
      exact ⟨27, le_rfl, h, by omega⟩
    · exact ⟨46, by norm_num, h, by omega⟩
  have bM := (stM.1.mono hM).bound R hY
  push_cast at bM
  have jn : ∀ b : Obj S, b.ok → Off X b → Lv X b < σ + 15 * per Z → On (pth X b) Y w y →
      ∃ s : ℤ, ∀ q ≥ σ + 19 * per Z, pth (rvl X) b (q + s) = pth X b q := fun b hb o h hon => by
    obtain ⟨s, hs⟩ := join b hb o h (stM.1.mono hM).1.1 (x := σ + 11 * per Z) (d := σ + 15 * per Z)
      (l := σ + 19 * per Z) (by omega) (by omega) (fun q h1 h2 => by
        rw [hon q (by omega) (by omega), (stM.1.mono hM).2 q (by omega) (by push_cast; omega)])
    exact ⟨s, fun q hq => hs q (by omega)⟩
  obtain ⟨Z₁, p1, m1⟩ := stM.lap hY.1 1
  have m1' := m1.1.mono hM
  obtain ⟨w1, w2, w3, w4⟩ := win_set R hX hb o hb' o' (y := y) (u := σ + 19 * per Z) (A := σ + 1 * per Y) m1'.1.1
    (fun q h1 h2 => by
      rw [p1] at h2
      rw [hon q (by omega) (by omega), m1'.2 q h1 (by rw [p1]; push_cast; omega)])
    (by omega) (by rw [p1]; omega) hag (by omega) (jn b hb o l0 hon) (jn b' hb' o' (by omega) hon')
  rcases hk with ⟨hm, mx, hD⟩ | ⟨hm, hD⟩
  · have mkW : ∀ b : Obj S, b.ok → Off X b → cw X b = cw X b' → On (pth X b) Y w y → Lv X b = Lv X b' →
        Zone X b (shf Y (cw X b')) (shf Z (cw X b')) (w - cw X b') (σ - cw X b') (y - cw X b') := by
      intro b hb o e1 hon e2
      have W : Wi X b (shf Y (cw X b')) (shf Z (cw X b')) 27 (w - cw X b') (σ - cw X b') (y - cw X b') :=
        ⟨hY.shf _, hm.shf _, by norm_num, fun q h1 h2 => by
          rw [Pi_nn (by omega), e1, hon _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring,
          by omega, by rw [per_shf, per_shf]; omega, by rw [per_shf]; omega⟩
      refine ⟨W,hb,o,by rw [per_shf]; omega,by rw [per_shf, per_shf]; omega,fun Z' e' h => ?_⟩
      have := h.shf (-(cw X b'))
      rw [show shf (shf Y (cw X b')) (-(cw X b')) = Y by funext q; simp only [shf_apply]; congr 1; ring] at this
      have := mx _ _ this
      rwa [per_shf] at this ⊢
    exact Wi.two R hX (mkW b hb o w2.symm hon l0'.symm) (mkW b' hb' o' rfl hon' rfl)
      (fun q hq => w3 q (by omega)) w4 hv
  · -- one long run
    obtain ⟨Z₂, p2, m2⟩ := hm.lap hY.1 1
    have on2 : On (pth X b) Z₂ (σ + 1 * per Y) (σ + 1 * per Y + 46 * per Z₂) := fun q h1 h2 => by
      rw [p2] at h2
      rw [hon q (by omega) (by omega), m2.1.2 q h1 (by rw [p2]; push_cast; exact h2)]
    have nS2 : ¬ SL X Z₂ := not_SL R hX hb o m2.1.1 (x := σ + 1 * per Y) (by omega) (on2.mono le_rfl (by omega))
    have hk : (Obj.nd Z₂).ck := m2.1.1
    obtain ⟨v₂, hv₂⟩ := rd_exists R hX hk (off_nd nS2)
    have nS3 : ¬ SL X (shf Z₂ (cw X b)) := fun h => nS2 (h.trans (SL.shf Z₂ _).symm)
    have hv₃ := rd_shf R hX m2.1.1 nS2 (cw X b) hv₂
    have l1 := long' R hX hb o (m2.1.1.shf (cw X b)) nS3 (x := σ + 1 * per Y - cw X b) (fun q h2 h3 => by
      rw [per_shf] at h3
      rw [Pi_nn (by omega), on2 _ (by omega) (by omega)]
      simp only [shf_apply]; congr 2; ring) hv₃
    have l2 := long' R hX hb' o' (m2.1.1.shf (cw X b)) nS3 (x := σ + 1 * per Y - cw X b) (fun q h2 h3 => by
      rw [per_shf] at h3
      rw [w3 q (by rw [p2] at h3; omega), Pi_nn (by omega), on2 _ (by omega) (by omega)]
      simp only [shf_apply]; congr 2; ring) hv₃
    rw [hv.uniq R l1]; exact l2

/-- Seven laps of a later line fix the reading on every line `X` from which the path comes. -/
theorem window' (R : Rules S n) (hX : Cur S X) (hY : Ltr Y) (hb : b.ok) (o : Off X b) (hb' : b'.ok) (o' : Off X b') {w y : ℤ}
    (hon : On (pth X b) Y w y) (hy : 8 * w + 55 * per Y ≤ 8 * y) (hag : ∀ q < y, pth X b' q = pth X b q)
    {v : ℤ} (hv : Rd X b v) : Rd X b' v := by
  obtain ⟨Z, σ, D, hk, hD⟩ := kk_at R hY w
  exact window R hX hY hb o hb' o' hk hon (by omega) hag hv

end EB
