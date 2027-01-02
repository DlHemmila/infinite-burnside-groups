import InfiniteBurnside.Even.Leave

/-! What happens after the paths to the two ends of a line separate. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- First place where two paths differ. -/
def Dif {E : Type} (t t' : ℤ → Option E) (b : ℤ) : Prop := (∀ q < b, t q = t' q) ∧ t b ≠ t' b

theorem Dif.uniq {E : Type} {t t' : ℤ → Option E} {b b' : ℤ} (h : Dif t t' b) (h' : Dif t t' b') : b = b' := by
  rcases lt_trichotomy b b' with c | c | c
  · exact absurd (h'.1 b c) h.2
  · exact c
  · exact absurd (h.1 b' c) h'.2

theorem Dif.symm {E : Type} {t t' : ℤ → Option E} {b : ℤ} (h : Dif t t' b) : Dif t' t b :=
  ⟨fun q hq => (h.1 q hq).symm, fun hc => h.2 hc.symm⟩

theorem dif_of {E : Type} {t t' : ℤ → Option E} (h1 : ∃ L, ∀ q < L, t q = t' q) (h2 : t ≠ t') : ∃ b, Dif t t' b := by
  obtain ⟨L, hL⟩ := h1
  have h3 : ∃ q, t q ≠ t' q := by by_contra hc; push_neg at hc; exact h2 (funext hc)
  obtain ⟨b, hb, hmin⟩ := Int.exists_least_of_bdd (P := fun q => t q ≠ t' q)
    ⟨L, fun q hq => by by_contra hc; exact hq (hL q (by omega))⟩ h3
  exact ⟨b, fun q hq => by by_contra hc; have := hmin q hc; omega, hb⟩

theorem common_start (R : Rules S n) {u v w : Obj S} (hu : u.ok) (hv : v.ok) (hw : w.ok) (a : Adm u v) (a' : Adm u w) :
    ∃ L, ∀ q < L, T u v q = T u w q := by
  cases u with
  | pt x => exact ⟨0, fun q hq => by rw [T_pt_neg R x hv hq, T_pt_neg R x hw hq]⟩
  | nd f =>
    obtain ⟨L, h1⟩ := T_head R hu hv a
    obtain ⟨L', h2⟩ := T_head R hu hw a'
    exact ⟨min L L', fun q hq => by rw [h1 q (by omega), h2 q (by omega)]⟩

/-- The paths to the two ends of a line separate. -/
theorem bf_exists (R : Rules S n) {u : Obj S} {U : ℤ → S.E} (hu : u.ok) (hU : Lin S U) (o : Off U u) :
    ∃ b, Dif (T u (.nd U)) (T u (.nd (rvl U))) b := by
  refine dif_of (common_start R (v := .nd U) (w := .nd (rvl U)) hu hU hU.rvl o.1.symm o.2.symm) (fun hc => ?_)
  obtain ⟨q₀, c, h1⟩ := T_tail R hu hU o.1.symm
  obtain ⟨q₁, c', h2⟩ := T_tail R hu hU.rvl o.2.symm
  refine R.noflip hU (c - c') (max q₀ q₁ + c') (fun q hq _ => ?_)
  have := h1 (q - c') (by omega)
  rw [hc, h2 _ (by omega)] at this
  have := Option.some.inj this
  rw [show q - c' + c' = q by ring] at this; rw [this]; congr 1; ring

/-- After the separation the path to the end of `U` runs on `U` from the end of the gap on. -/
theorem after_g (R : Rules S n) {u : Obj S} {U g : ℤ → S.E} (hu : u.ok) (hU : Lin S U) (o : Off U u) (hg : Lin S g)
    {b x d l : ℤ} (hb : Dif (T u (.nd U)) (T u (.nd (rvl U))) b) (hx : b < d)
    (hc : x ≤ d ∧ d + 4 * per g ≤ l ∧ x + 8 * per g ≤ l ∧ d + 8 * per g ≤ x + 15 * per g ∧ l ≤ x + 15 * per g)
    (h : On (T u (.nd U)) g x (x + 15 * per g)) : ∃ s, ∀ q ≥ l, T u (.nd U) q = some (U (q + s)) := by
  rcases T_cut R (u := u) (v := .nd U) (w := .nd (rvl U)) hu hU hU.rvl o.1.symm o.2.symm (adm_rev R hU) hg (m := 15 * per g) le_rfl
    (d := d) (l := l) (by push_cast; omega) (by push_cast; exact h) with h1 | ⟨s, h1⟩
  · exact absurd (h1 b hx).symm hb.2
  · exact ⟨s, fun q hq => by rw [← h1 q hq, T_line R hU]⟩

theorem after_b (R : Rules S n) {u : Obj S} {U g : ℤ → S.E} (hu : u.ok) (hU : Lin S U) (o : Off U u) (hg : Lin S g)
    {b x : ℤ} (hb : Dif (T u (.nd U)) (T u (.nd (rvl U))) b) (hx : b < x) {m : ℕ} (hm : 15 * per g ≤ m)
    (h : On (T u (.nd U)) g x (x + m)) : ∃ s, ∀ q ≥ x + 8*per g, T u (.nd U) q = some (U (q + s)) :=
  after_g R hu hU o hg hb (d := x) hx (by omega) (h.mono le_rfl (by omega))

theorem after_a (R : Rules S n) {u : Obj S} {U : ℤ → S.E} (hu : u.ok) (hU : Lin S U) (o : Off U u)
    {b x c : ℤ} (hb : Dif (T u (.nd U)) (T u (.nd (rvl U))) b) {m : ℕ} (hm : 7 * per U ≤ m)
    (h : ∀ q, x ≤ q → q < x + m → T u (.nd U) q = some (U (q + c))) : b < x + m := by
  by_contra hc
  refine T_noret R (f := rvl U) (f' := rvl U) (v := .nd U) (u' := u) hU.rvl hU hu hU.rvl (adm_rev R hU) o.2.symm
    (fun h' => h' ⟨0, fun q => by rw [add_zero]⟩) hU (x := x + c) (c := -c) hm (fun q _ _ => T_line R hU q) (fun q hq hq' => ?_)
  simp only; rw [← hb.1 _ (by omega), h _ (by omega) (by omega)]; congr 2; ring

/-- A run of `V` that began three laps before the separation ends soon after it. -/
theorem after_s (R : Rules S n) {u : Obj S} {U V : ℤ → S.E} (hu : u.ok) (hU : Cur S U) (hV : Cur S V) (o : Off U u)
    (hne : ¬ SL V U) {b y e : ℤ} (hb : Dif (T u (.nd U)) (T u (.nd (rvl U))) b) (hy : b ≤ y)
    (h : On (T u (.nd U)) V (y + 1 - 4 * per V) e) : e ≤ y + 19 * per V ∧ (per U ≤ per V → e ≤ y + 12 * per V) := by
  have hp := hV.1.pos
  have key : y + 12 * per V < e → ∃ s, ∀ q ≥ y + 1 + 4 * per V, T u (.nd U) q = some (U (q + s)) := fun hc =>
    after_g R hu hU.1 o hV.1 hb (d := y + 1) (by omega) (x := y + 1 - 4 * per V) (by omega) (h.mono le_rfl (by omega))
  constructor
  · by_contra hc
    obtain ⟨s, h1⟩ := key (by omega)
    refine cur_ne R hV hU hne (c := s) (x := y + 1 + 4 * per V) (y := e) (Or.inl (by omega)) (fun q hq hq' => ?_)
    have := h1 q hq
    rw [h q (by omega) hq'] at this; exact Option.some.inj this
  · intro hp'
    by_contra hc
    obtain ⟨s, h1⟩ := key (by omega)
    have : V = shf U s := by
      refine R.contact hV.1 (hU.1.shf s) (a := y + 1 + 4 * per V) (b := e) (fun q hq hq' => ?_) (by rw [per_shf]; omega)
      have := h1 q hq
      rw [h q (by omega) hq'] at this; exact Option.some.inj this
    exact hne (SL.symm ⟨s, Or.inl this⟩)

theorem after_c (R : Rules S n) {u : Obj S} {U V : ℤ → S.E} (hu : u.ok) (hU : Cur S U) (hV : Cur S V) (o : Off U u)
    (hne : ¬ SL V U) {b y e : ℤ} (hb : Dif (T u (.nd U)) (T u (.nd (rvl U))) b) (hy : b ≤ y)
    (h : On (T u (.nd U)) V y e) : e < y + 24 * per V := by
  have hp := hV.1.pos
  by_contra hc
  obtain ⟨s, h1⟩ := after_b R hu hU.1 o hV.1 hb (x := y + 1) (by omega) (m := 15 * per V) le_rfl (h.mono (by omega) (by push_cast; omega))
  refine cur_ne R hV hU hne (c := s) (x := y + 1 + 8 * per V) (y := e) (Or.inl (by push_cast; omega)) (fun q hq hq' => ?_)
  have := h1 q hq
  rw [h q (by omega) hq'] at this; exact Option.some.inj this

/-- The path that contains a block of `f` agrees with the path to the end of `f`. -/
theorem to_end (R : Rules S n) {u z : Obj S} {f : ℤ → S.E} (hu : u.ok) (hz : z.ok) (a : Adm u z) (hf : Lin S f) (o : Adm u (.nd f))
    {x e : ℤ} (hl : x + 7 * per f ≤ e) (h : On (T u z) f x e) :
    (∀ q < e, T u (.nd f) q = T u z q) ∧ (∀ q ≥ x, T u (.nd f) q = some (f q)) := by
  have := T_ex R (u := u) (v := z) (u' := .nd (rvl f)) (v' := .nd f) hu hz hf.rvl hf a (adm_rev R hf) o hf (x := x) (c := 0)
    (m := (e - x).toNat) (by omega) (h.mono le_rfl (by omega)) (fun q _ _ => by simp only [add_zero]; exact T_line R hf _)
  refine ⟨fun q hq => this.1 q (by omega), fun q hq => ?_⟩
  rw [this.2 q hq, T_line R hf, add_zero]

/-- On a finite window the target can be replaced by a point. -/
theorem pt_apx (R : Rules S n) {u z : Obj S} (hu : u.ok) (hz : z.ok) (a : Adm u z) (N M : ℤ) :
    ∃ b : G, ∀ q, N ≤ q → q ≤ M → T u z q = T u (.pt b) q := by
  obtain ⟨K, hK⟩ := T_apx R hu hz a N M
  have a' : Adm u (.pt (ap z K)) := by cases u <;> trivial
  obtain ⟨K', hK'⟩ := T_apx R (v := .pt (ap z K)) hu trivial a' N M
  refine ⟨ap z K, fun q h1 h2 => ?_⟩
  rw [← hK (K + K') (by omega) K le_rfl q h1 h2, ← hK' (K + K') (by omega) (K + K') (by omega) q h1 h2]
  rfl

/-- A path does not run along a line in both directions. -/
theorem no_both (R : Rules S n) {u z : Obj S} {f : ℤ → S.E} (hu : u.ok) (hz : z.ok) (a : Adm u z) (hf : Lin S f) (o : Off f u)
    {x x' c c' : ℤ} (h1 : ∀ q, x ≤ q → q < x + 7 * per f → T u z q = some (f (q + c)))
    (h2 : ∀ q, x' ≤ q → q < x' + 7 * per f → T u z q = some (rvl f (q + c'))) : False := by
  obtain ⟨b, hb⟩ := pt_apx R hu hz a (min x x') (max (x + 7 * per f) (x' + 7 * per f))
  have a' : Adm u (.pt b) := by cases u <;> trivial
  have ob : Off f (.pt b) := ⟨trivial, trivial⟩
  have r1 := run_sub R hf hu (v := .pt b) trivial a' o ob (x := x) (y := x + 7 * per f) (c := c) le_rfl
    (fun q h3 h4 => by rw [← hb q (by omega) (by omega)]; exact h1 q h3 h4)
  obtain ⟨s, hs⟩ := T_rev R (v := .pt b) hu trivial a'
  have r2 := run_sub R hf (u := .pt b) trivial hu a'.symm ob o (x := s - x' - 7 * per f + 1) (y := s - x' + 1) (c := -s - 1 - c') (by omega)
    (fun q h3 h4 => by
      rw [hs, ← hb _ (by omega) (by omega), h2 _ (by omega) (by omega), Option.map_some, rvl_apply, S.inv_inv]
      congr 2; ring)
  have l1 := LR R hf hu o
  have l2 := LR R hf (z := .pt b) trivial ob
  omega

/-- Two long pieces of the same line on one path belong to the same run. -/
theorem one_run (R : Rules S n) {u z : Obj S} {f f' : ℤ → S.E} (hu : u.ok) (hz : z.ok) (a : Adm u z) (hf : Lin S f)
    (o : Off f u) (h : SL f f') {x x' : ℤ} (h1 : On (T u z) f x (x + 7 * per f)) (h2 : On (T u z) f' x' (x' + 7 * per f)) :
    f = f' := by
  obtain ⟨c, rfl | rfl⟩ := h
  · have := (T_btw R hu hz a hf (x := x) (x' := x' + c) (c := -c) (m := 7 * per f) (m' := 7 * per f) le_rfl le_rfl
      (h1.mono le_rfl (by push_cast; omega)) (fun q hq hq' => by
        push_cast at hq'
        simp only; rw [h2 _ (by omega) (by omega)]; simp only [shf_apply]; congr 2; ring)).1
    have : c = 0 := by omega
    subst this; funext q; simp only [shf_apply, add_zero]
  · exact (no_both R hu hz a hf o (x := x) (x' := x') (c := 0) (c' := c) (fun q hq hq' => by rw [add_zero]; exact h1 q hq hq')
      (fun q hq hq' => h2 q hq hq')).elim

end EB
