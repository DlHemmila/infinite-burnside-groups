import InfiniteBurnside.Even.ObjRules

/-! The paths between objects do not depend on choices. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- `t` looks like the path from `u` to `v`. -/
def Real (u v : Obj S) (t : ℤ → Option S.E) : Prop :=
  (∀ f, u = .nd f → ∃ L : ℤ, ∀ q < L, t q = some (rvl f q)) ∧
  (∀ f, v = .nd f → ∃ q₀ c : ℤ, ∀ q ≥ q₀, t q = some (f (q + c))) ∧
  ∀ N M : ℤ, ∃ (b d : G) (o : ℤ), (∀ a, u = .pt a → b = a ∧ o = 0) ∧
    (∀ a, v = .pt a → d = a) ∧
    ∀ q, N ≤ q → q ≤ M → gz (S.path b d) (q + o) = t q

theorem T_uniq (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a1 : Adm u v) {t : ℤ → Option S.E}
    (h : Real u v t) : t = T u v := by
  obtain ⟨hs, he, hw⟩ := h
  funext q
  cases u with
  | pt a =>
    cases v with
    | pt b =>
      obtain ⟨b', d', o, h1, h2, h3⟩ := hw q q
      obtain ⟨rfl, rfl⟩ := h1 a rfl
      obtain rfl := h2 b rfl
      rw [T_pt, ← h3 q le_rfl le_rfl, add_zero]
    | nd g =>
      have hg : Lin S g := hv
      obtain ⟨q₀, c₀, h0⟩ := he g rfl
      obtain ⟨q₁, c₁, h1⟩ := T_tail R hu hg a1
      set y := max (max (q₀ + c₀) (q₁ + c₁)) (max (q + c₁) (q + c₀)) with hy
      obtain ⟨b', d', o, k1, _, k3⟩ := hw (min q (y - c₀)) (max q (y - c₀ + 7 * per g))
      obtain ⟨rfl, rfl⟩ := k1 a rfl
      obtain ⟨K, hK⟩ := T_apx R hu hv a1 (min q (y - c₁)) (max q (y - c₁ + 7 * per g))
      have hK := hK K le_rfl K le_rfl
      simp only [off, add_zero] at hK k3
      have := R.sz hg (m := 7 * per g) le_rfl (a := b') (b := ap (S := S) (.nd g) K) (b' := d') (x := y) (o := -c₁) (o' := -c₀)
        (fun j hj hj' => by
          push_cast at hj'
          simp only; rw [show j + -c₁ = j - c₁ by ring]
          have := hK (j - c₁) (by omega) (by omega)
          simp only [ap] at this ⊢; rw [this, h1 _ (by omega)]; congr 2; ring)
        (fun j hj hj' => by
          push_cast at hj'
          simp only; rw [show j + -c₀ = j - c₀ by ring, k3 (j - c₀) (by omega) (by omega), h0 _ (by omega)]; congr 2; ring)
      have e := this.2 (q + c₁) (by have := hg.pos; push_cast; omega)
      rw [show q + c₁ + -c₁ = q by ring] at e
      have e2 := hK q (by omega) (by omega)
      simp only [ap] at e2 e
      rw [← k3 q (by omega) (by omega), ← e, e2]
  | nd f =>
    have hf : Lin S f := hu
    have hp := hf.pos
    obtain ⟨L₀, h0⟩ := hs f rfl
    obtain ⟨L₁, h1⟩ := T_head R hf hv a1
    cases v with
    | pt b =>
      set y := min (min L₀ L₁) q - 7 * per f with hy
      obtain ⟨b', d', o, _, k2, k3⟩ := hw y (max q L₀)
      obtain rfl := k2 b rfl
      obtain ⟨K, hK⟩ := T_apx R (u := .nd f) hf hv a1 y (max q L₀)
      have hK := hK K le_rfl K le_rfl
      have := R.ez hf.rvl (m := 7 * per f) (by rw [per_rvl]) (a := ap (S := S) (.nd f) K) (a' := b') (b := d') (x := y)
        (o := off (S := S) (.nd f) K) (o' := o)
        (fun j hj hj' => by
          push_cast at hj'
          simp only; have := hK j hj (by omega)
          simp only [ap] at this ⊢; rw [this, h1 _ (by omega)])
        (fun j hj hj' => by
          push_cast at hj'
          simp only; rw [k3 j hj (by omega), h0 _ (by omega)])
      have e := this q (by omega)
      have e2 := hK q (by omega) (by omega)
      simp only [ap] at e2 e
      rw [← k3 q (by omega) (by omega), ← e, e2]
    | nd g =>
      have hg : Lin S g := hv
      have hp' := hg.pos
      obtain ⟨q₀, c₀, h2⟩ := he g rfl
      obtain ⟨q₁, c₁, h3⟩ := T_tail R (u := .nd f) hf hg a1
      set y := min (min L₀ L₁) q - 7 * per f with hy
      set z := max (max (max (q₀ + c₀) (q₁ + c₁)) (max (q + c₁) (q + c₀))) (max (L₀ + c₀) (L₀ + c₁)) with hz
      obtain ⟨b', d', o, _, _, k3⟩ := hw y (z - c₀ + 7 * per g)
      obtain ⟨K, hK⟩ := T_apx R (u := .nd f) (v := .nd g) hf hv a1 y (z - c₁ + 7 * per g)
      have hK := hK K le_rfl K le_rfl
      have k4 := (R.xz hf.rvl (m := 7 * per f) (by rw [per_rvl]) (a := ap (S := S) (.nd f) K) (b := ap (S := S) (.nd g) K)
        (a' := b') (b' := d') (x := y) (o := off (S := S) (.nd f) K) (o' := o)
        (fun j hj hj' => by
          push_cast at hj'
          simp only; rw [hK j hj (by omega), h1 _ (by omega)])
        (fun j hj hj' => by
          push_cast at hj'
          simp only; rw [k3 j hj (by omega), h0 _ (by omega)])).2
      have k5 := R.sz hg (m := 7 * per g) le_rfl (a := ap (S := S) (.nd f) K) (b := ap (S := S) (.nd g) K) (b' := d') (x := z)
        (o := off (S := S) (.nd f) K - c₁) (o' := off (S := S) (.nd f) K - c₀)
        (fun j hj hj' => by
          push_cast at hj'
          simp only
          rw [show j + (off (S := S) (.nd f) K - c₁) = (j - c₁) + off (S := S) (.nd f) K by ring, hK _ (by omega) (by omega), h3 _ (by omega)]
          congr 2; ring)
        (fun j hj hj' => by
          push_cast at hj'
          simp only
          rw [show j + (off (S := S) (.nd f) K - c₀) = (j - c₀) + off (S := S) (.nd f) K by ring, k4 _ (by omega), k3 _ (by omega) (by omega), h2 _ (by omega)]
          congr 2; ring)
      have e := k5.2 (q + c₁) (by push_cast; omega)
      rw [show q + c₁ + (off (S := S) (.nd f) K - c₁) = q + off (S := S) (.nd f) K by ring, hK _ (by omega) (by omega), k4 _ (by omega),
        k3 _ (by omega) (by omega)] at e
      exact e.symm

/-- The action on objects. -/
def sm (g : G) : Obj S → Obj S
  | .pt a => .pt (g * a)
  | .nd f => .nd (g • f)

theorem ok_sm (g : G) {u : Obj S} (h : u.ok) : (sm g u).ok := by
  cases u with
  | pt a => trivial
  | nd f => exact Lin.smul h g

theorem adm_sm (g : G) {u v : Obj S} (h : Adm u v) : Adm (sm g u) (sm g v) := by
  cases u <;> cases v <;> try trivial
  rintro ⟨c, hc⟩
  exact h ⟨c, fun q => smul_left_cancel g (hc q)⟩

theorem rvl_smul (g : G) (f : ℤ → S.E) : rvl (g • f) = g • rvl f := by
  funext q; simp only [rvl_apply, Pi.smul_apply, S.smul_inv]

theorem T_smul (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a1 : Adm u v) (g : G) (q : ℤ) :
    T (sm g u) (sm g v) q = (T u v q).map (fun e => g • e) := by
  refine (congrFun (T_uniq R (ok_sm g hu) (ok_sm g hv) (adm_sm g a1) (t := fun q => (T u v q).map (fun e => g • e)) ⟨?_, ?_, ?_⟩) q).symm
  · intro f hf
    cases u with
    | pt a => cases hf
    | nd f' =>
      cases hf
      obtain ⟨L, hL⟩ := T_head R hu hv a1
      exact ⟨L, fun q hq => by simp only; rw [hL q hq, rvl_smul]; rfl⟩
  · intro f hf
    cases v with
    | pt a => cases hf
    | nd f' =>
      cases hf
      obtain ⟨q₀, c, hL⟩ := T_tail R hu hv a1
      exact ⟨q₀, c, fun q hq => by simp only; rw [hL q hq]; rfl⟩
  · intro N M
    obtain ⟨K, hK⟩ := T_apx R hu hv a1 N M
    refine ⟨g * ap u K, g * ap v K, off u K, ?_, ?_, fun q h1 h2 => by rw [gz_smul, hK K le_rfl K le_rfl q h1 h2]⟩
    · intro a ha
      cases u with
      | pt a' => cases ha; exact ⟨rfl, rfl⟩
      | nd f' => cases ha
    · intro a ha
      cases v with
      | nd f' => cases ha
      | pt a' => cases ha; rfl

/-- Moving the origin of the line at the start. -/
theorem T_shL (R : Rules S n) {f : ℤ → S.E} {v : Obj S} (hf : Lin S f) (hv : v.ok) (a1 : Adm (.nd f) v) (c q : ℤ) :
    T (.nd (shf f c)) v q = T (.nd f) v (q - c) := by
  have e : ∀ q, rvl (shf f c) q = rvl f (q - c) := fun q => by
    simp only [rvl_apply, shf_apply]; congr 2; ring
  have a2 : Adm (.nd (shf f c)) v := by
    cases v with
    | pt a => trivial
    | nd g =>
      rintro ⟨c', hc'⟩
      refine a1 ⟨c' - c, fun q => ?_⟩
      have := hc' (q - c); simp only [shf_apply] at this
      rw [show q - c + c = q by ring] at this; rw [this]; congr 1; ring
  refine (congrFun (T_uniq R (u := .nd (shf f c)) (hf.shf c) hv a2 (t := fun q => T (.nd f) v (q - c)) ⟨?_, ?_, ?_⟩) q).symm
  · intro f' hf'; cases hf'
    obtain ⟨L, hL⟩ := T_head R hf hv a1
    exact ⟨L + c, fun q hq => by simp only; rw [hL _ (by omega), e]⟩
  · intro f' hf'; subst hf'
    obtain ⟨q₀, c', hL⟩ := T_tail R (u := .nd f) hf hv a1
    exact ⟨q₀ + c, c' - c, fun q hq => by simp only; rw [hL _ (by omega)]; congr 2; ring⟩
  · intro N M
    obtain ⟨K, hK⟩ := T_apx R (u := .nd f) hf hv a1 (N - c) (M - c)
    refine ⟨ap (S := S) (.nd f) K, ap v K, off (S := S) (.nd f) K - c, (fun a ha => by cases ha), (fun a ha => by subst ha; rfl), fun q h1 h2 => ?_⟩
    simp only; rw [← hK K le_rfl K le_rfl (q - c) (by omega) (by omega)]; congr 1; ring

/-- Moving the origin of the line at the end. -/
theorem T_shR (R : Rules S n) {f : ℤ → S.E} {u : Obj S} (hf : Lin S f) (hu : u.ok) (a1 : Adm u (.nd f)) (c q : ℤ) :
    T u (.nd (shf f c)) q = T u (.nd f) q := by
  have a2 : Adm u (.nd (shf f c)) := by
    cases u with
    | pt a => trivial
    | nd g =>
      rintro ⟨c', hc'⟩
      exact a1 ⟨c' + c, fun q => by rw [hc']; simp only [shf_apply]; congr 1; ring⟩
  refine (congrFun (T_uniq R (v := .nd (shf f c)) hu (hf.shf c) a2 (t := T u (.nd f)) ⟨?_, ?_, ?_⟩) q).symm
  · intro f' hf'; subst hf'
    exact T_head R hu hf a1
  · intro f' hf'; cases hf'
    obtain ⟨q₀, c', hL⟩ := T_tail R hu hf a1
    exact ⟨q₀, c' - c, fun q hq => by rw [hL _ hq]; simp only [shf_apply]; congr 2; ring⟩
  · intro N M
    obtain ⟨K, hK⟩ := T_apx R (v := .nd f) hu hf a1 N M
    exact ⟨ap u K, ap (S := S) (.nd f) K, off u K, (fun a ha => by subst ha; exact ⟨rfl, rfl⟩), (fun a ha => by cases ha),
      fun q h1 h2 => hK K le_rfl K le_rfl q h1 h2⟩

theorem T_pt_neg (R : Rules S n) (a : G) {v : Obj S} (hv : v.ok) {q : ℤ} (hq : q < 0) : T (.pt a) v q = none := by
  obtain ⟨K, hK⟩ := T_apx R (u := .pt a) trivial hv trivial q q
  rw [← hK K le_rfl K le_rfl q le_rfl le_rfl, gz_neg _ (by simpa [off] using hq)]

/-- The path back. -/
theorem T_rev (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a1 : Adm u v) :
    ∃ s : ℤ, ∀ q, T v u q = (T u v (s - q)).map S.inv := by
  cases v with
  | pt b =>
    obtain ⟨D, K₀, hD⟩ := T_len R hu b
    refine ⟨D - 1, fun q => ?_⟩
    refine (congrFun (T_uniq R (u := .pt b) hv hu trivial (t := fun q => (T u (.pt b) (D - 1 - q)).map S.inv) ⟨?_, ?_, ?_⟩) q).symm
    · intro f hf; cases hf
    · intro f hf; subst hf
      obtain ⟨L, hL⟩ := T_head R (v := .pt b) hu trivial a1
      refine ⟨D - L, -D, fun q hq => ?_⟩
      simp only; rw [hL _ (by omega), Option.map_some, rvl_apply, S.inv_inv]; congr 2; ring
    · intro N M
      obtain ⟨K, hK⟩ := T_apx R (v := .pt b) hu trivial a1 (D - 1 - M) (D - 1 - N)
      have e1 := hD (K + K₀) (by omega)
      refine ⟨b, ap u (K + K₀), 0, (fun a ha => by cases ha; exact ⟨rfl, rfl⟩), (fun a ha => by subst ha; rfl), fun q h1 h2 => ?_⟩
      simp only
      rw [gz_rev (ap u (K + K₀)) b, ← hK (K + K₀) (by omega) (K + K₀) (by omega) (D - 1 - q) (by omega) (by omega)]
      show Option.map S.inv (gz (S.path (ap u (K + K₀)) b) _) = Option.map S.inv (gz (S.path (ap u (K + K₀)) b) _)
      congr 2; omega
  | nd g =>
    have hg : Lin S g := hv
    obtain ⟨q₀, c, hc⟩ := T_tail R hu hg a1
    refine ⟨-1 - c, fun q => ?_⟩
    refine (congrFun (T_uniq R (u := .nd g) hv hu a1.symm (t := fun q => (T u (.nd g) (-1 - c - q)).map S.inv) ⟨?_, ?_, ?_⟩) q).symm
    · intro f hf; cases hf
      refine ⟨-1 - c - q₀, fun q hq => ?_⟩
      simp only; rw [hc _ (by omega), Option.map_some, rvl_apply]; congr 3; ring
    · intro f hf; subst hf
      obtain ⟨L, hL⟩ := T_head R (v := .nd g) hu hg a1
      refine ⟨-c - L, c, fun q hq => ?_⟩
      simp only; rw [hL _ (by omega), Option.map_some, rvl_apply, S.inv_inv]; congr 2; ring
    · intro N M
      obtain ⟨K, hK⟩ := T_apx R (v := .nd g) hu hg a1 (-1 - c - M) (-1 - c - N)
      refine ⟨ap (S := S) (.nd g) K, ap u K, (S.path (ap u K) (ap (S := S) (.nd g) K)).length + c - off u K,
        (fun a ha => by cases ha), (fun a ha => by subst ha; rfl), fun q h1 h2 => ?_⟩
      simp only
      rw [gz_rev (ap u K) (ap (S := S) (.nd g) K), ← hK K (by omega) K (by omega) (-1 - c - q) (by omega) (by omega)]
      congr 2; ring

end EB
