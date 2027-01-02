import InfiniteBurnside.Even.Fork2

/-! Left and right: how far objects follow a piece of a later line. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)

/-- The fork rule, when both outer points are finite. Approximate just the third object. -/
theorem cut_reaches (R : Rules S n) {a b : G} {z : Obj S} (hz : z.ok)
    {f : ℤ → S.E} (hf : Lin S f) {u d l : ℤ} {m : ℕ} (hm : 15 * per f ≤ m)
    (hc : u ≤ d ∧ d + 4 * per f ≤ l ∧ u + 8 * per f ≤ l ∧ d + 8 * per f ≤ u + m ∧ l ≤ u + m)
    (h : On (T (.pt a) (.pt b)) f u (u + m)) :
    Rc a b d z ∨ Rc b a ((S.path a b).length - l) z := by
  by_contra fail
  unfold Rc at fail
  push_neg at fail
  obtain ⟨⟨i,hi',di⟩,⟨j,hj',dj⟩⟩ := fail
  obtain ⟨K,ak⟩ := T_apx R (u := .pt a) trivial hz trivial i i
  obtain ⟨M,bk⟩ := T_apx R (u := .pt b) trivial hz trivial j j
  set k := K + M
  have ak' : gz (S.path a (ap z k)) i = T (.pt a) z i := by
    simpa [ap,off] using (ak k (by omega) k (by omega) i le_rfl le_rfl)
  have bk' : gz (S.path b (ap z k)) j = T (.pt b) z j := by
    simpa [ap,off] using (bk k (by omega) k (by omega) j le_rfl le_rfl)
  rcases R.fz_cut (a := a) (b := b) (ap z k) hf hm (x := u) hc (o := 0)
      (fun q h1 h2 => by simp only [add_zero, ← T_pt]; exact h q h1 h2) with alt | ⟨c,ec,alt⟩
  · apply di; rw [← ak', T_pt]; simpa using alt i (by omega)
  · apply dj; rw [← bk', T_pt, gz_rev (ap z k) b j, gz_rev a b j]
    have e := alt ((S.path a b).length - 1 - j) (by omega)
    rw [add_zero, show ((S.path a b).length : ℤ) - 1 - j + c =
       (S.path (ap z k) b).length - 1 - j by omega] at e
    rw [e]

/-- A tight pair whose path contains 15 laps of `Y` at the place `w`, and a gap from `w + p` to `w + p'`. -/
structure Cx (a b : G) (Y : ℤ → S.E) (w p p' : ℤ) (A B : List (NE S)) : Prop where
  hY : Ltr Y
  ht : (rot R hn).Tight (.inl a) (.inl b)
  hab : (.inl a : OO S) ≠ .inl b
  dec : RR R hn (.inl a) (.inl b) = A ++ (seg Y w (15 * per Y)).map NE.old ++ B
  pl : Pl (T (.pt a) (.pt b)) (seg Y w (15 * per Y)) w
  p0 : 0 ≤ p
  p7 : p ≤ 7 * per Y
  q8 : 8 * per Y ≤ p'
  q15 : p' ≤ 15 * per Y
  gap : p + 4 * per Y ≤ p'

variable {R hn} {a b : G} {Y : ℤ → S.E} {w p p' : ℤ} {A B : List (NE S)}

theorem Cx.on (C : Cx R hn a b Y w p p' A B) : On (T (S := S) (.pt a) (.pt b)) Y w (w + 15 * per Y) := by
  have := blk_on C.pl
  rw [sub_self] at this
  intro q h1 h2; rw [this q h1 (by push_cast; exact h2)]; simp only [shf_apply, add_zero]

theorem seg_shf (f : ℤ → S.E) (d c : ℤ) (m : ℕ) : seg (shf f d) c m = seg f (c + d) m := by
  unfold seg; apply List.map_congr_left; intro k _; simp only [shf_apply]; congr 1; ring

theorem Cx.rev (C : Cx R hn a b Y w p p' A B) :
    Cx R hn b a (shf (rvl Y) (-((S.path a b).length : ℤ))) ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p)
      (B.map NE.inv).reverse (A.map NE.inv).reverse := by
  have e : per (shf (rvl Y) (-((S.path a b).length : ℤ))) = per Y := by rw [per_shf, per_rvl]
  have es : seg (shf (rvl Y) (-((S.path a b).length : ℤ))) ((S.path a b).length - w - 15 * per Y) (15 * per Y) = rl (seg Y w (15 * per Y)) := by
    rw [seg_shf, rl_seg]; congr 1; push_cast; ring
  have c0 := C.p0
  have c1 := C.p7
  have c2 := C.q8
  have c3 := C.q15
  have c4 := C.gap
  refine ⟨C.hY.rvl.shf _, C.ht.symm, Ne.symm C.hab, ?_, ?_, by omega, by rw [e]; omega, by rw [e]; omega, by rw [e]; omega, by rw [e]; omega⟩
  · rw [e, es, RR_rev R hn C.ht, C.dec, rev_decomp]
  · rw [e, es]
    have := C.pl.rl (t' := T (.pt b) (.pt a)) (s := (S.path a b).length - 1) (fun q => by rw [T_pt, T_pt, gz_rev a b])
    rw [length_seg] at this
    convert this using 1; push_cast; ring

/-- The data of one side: `σ` is the first start, `κ` laps fix a reading. The guard `E` lies after the cut and after the first
marker, objects that reach `D` are seen well. -/
structure Lf (a b : G) (Y : ℤ → S.E) (w p p' : ℤ) (A B : List (NE S)) (Z : ℤ → S.E) (σ κ E D : ℤ) : Prop where
  cx : Cx R hn a b Y w p p' A B
  kk : KK Y Z w σ κ
  k55 : 8 * κ ≤ 55 * per Y
  k46 : Has Y 46 → 39 * (per Z : ℤ) < per Y ∧ κ = σ - w + per Y + 46 * per Z
  hE : E = max (w + p) (σ + 15 * per Z)
  hD : D = max (w + κ) E

variable {Z : ℤ → S.E} {σ κ E D : ℤ}

/-- In type II the two sides use the same big pieces: the first start of the other side is the end of the last piece. `K` is the place from which the other side
is read. -/
def Pr (len : ℤ) (Y Z : ℤ → S.E) (w σ K : ℤ) : Prop := ¬ Has Y 46 → Has Y 27 → (∀ Z' e', Mk Y 27 Z' e' → per Z' ≤ per Z) ∧ ∃ ℓ j : ℤ,
  27 * per Z ≤ ℓ ∧ (∀ q, σ ≤ q → q < σ + ℓ → Y q = Z q) ∧ Y (σ + ℓ) ≠ Z (σ + ℓ) ∧ w + 14 * per Y ≤ σ + ℓ + j * per Y ∧
  σ + ℓ + j * per Y < w + 15 * per Y ∧ K = len - (σ + ℓ + j * per Y - 5 * per Y - 15 * per Z)

theorem Cx.lf (C : Cx R hn a b Y w p p' A B) : ∃ Z σ κ E D, Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D := by
  by_cases h1 : Has Y 46
  · obtain ⟨Z, e, h⟩ := h1
    obtain ⟨Z', σ, _, m, a1, a2⟩ := sta_at R C.hY h w
    have bd := m.1.bound R C.hY
    push_cast at bd
    exact ⟨Z', σ, _, _, _, C, ⟨a1, a2, Or.inr (Or.inr ⟨m, rfl⟩)⟩, by omega, fun _ => ⟨by omega, rfl⟩, rfl, rfl⟩
  · obtain ⟨Z, σ, D, hk, hD⟩ := kk_at R C.hY w
    exact ⟨Z, σ, D, _, _, C, hk, hD, fun h => (h1 h).elim, rfl, rfl⟩

theorem Cx.lf2 (C : Cx R hn a b Y w p p' A B) {len : ℤ} (hlen : len = (S.path a b).length) : ∃ Z σ κ E D Z' σ' κ' E' D',
    Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D ∧
    Lf (R := R) (hn := hn) b a (shf (rvl Y) (-len)) (len - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p)
      (B.map NE.inv).reverse (A.map NE.inv).reverse Z' σ' κ' E' D' ∧
    Pr len Y Z w σ (len - w - 15 * per Y + κ') ∧ Pr len (shf (rvl Y) (-len)) Z' (len - w - 15 * per Y) σ' (w + κ) := by
  have hY := C.hY
  have e : per (shf (rvl Y) (-len)) = per Y := by rw [per_shf, per_rvl]
  have h46 : Has (shf (rvl Y) (-len)) 46 ↔ Has Y 46 := ⟨fun h => h.of_shf.of_rvl, fun h => h.rvl.shf _⟩
  have h27 : Has (shf (rvl Y) (-len)) 27 ↔ Has Y 27 := ⟨fun h => h.of_shf.of_rvl, fun h => h.rvl.shf _⟩
  have Cr := C.rev
  rw [← hlen] at Cr
  by_cases ty : ¬ Has Y 46 ∧ Has Y 27
  swap
  · obtain ⟨Z, σ, κ, E, D, L⟩ := C.lf
    obtain ⟨Z', σ', κ', E', D', L'⟩ := Cr.lf
    exact ⟨Z, σ, κ, E, D, Z', σ', κ', E', D', L, L', fun h1 h2 => (ty ⟨h1, h2⟩).elim,
      fun h1 h2 => (ty ⟨fun h => h1 (h46.mpr h), h27.mp h2⟩).elim⟩
  obtain ⟨n46, y27⟩ := ty
  obtain ⟨Z, σ, D₀, hk, hD⟩ := kk_at R hY w
  have hk0 := hk
  obtain ⟨k1, k2, hk'⟩ := hk0
  rcases hk' with ⟨_, h, _⟩ | ⟨st, mx, hκ⟩ | ⟨h, _⟩
  · exact (h y27).elim
  swap
  · exact (n46 ⟨_, _, h.1⟩).elim
  have pY := hY.1.pos
  have pZ := st.1.1.1.pos
  have mz := st.1.2
  push_cast at mz
  -- the exact length of a big piece
  obtain ⟨e₁, ⟨e2, e3⟩, e4⟩ := Int.exists_least_of_bdd (P := fun q => σ ≤ q ∧ Y q ≠ Z q) ⟨σ, fun q h => h.1⟩ (by
    by_contra hc
    have := hY.short R st.1.1 (x := σ) (y := σ + 7 * per Z + per Y) (fun q h1 _ => by by_contra h; exact hc ⟨q, h1, h⟩)
    omega)
  have full : ∀ q, σ ≤ q → q < e₁ → Y q = Z q := fun q h1 h2 => by
    by_contra hc; have := e4 q ⟨h1, hc⟩; omega
  have l27 : σ + 27 * per Z ≤ e₁ := by by_contra hc; exact e3 (mz _ e2 (by omega))
  have sh := hY.short R st.1.1 full
  obtain ⟨j, j1, j2⟩ : ∃ j : ℤ, w + 14 * per Y ≤ e₁ + j * per Y ∧ e₁ + j * per Y < w + 15 * per Y := by
    refine ⟨(w + 15 * per Y - 1 - e₁) / per Y, ?_, ?_⟩
    · have := Int.lt_ediv_add_one_mul_self (w + 15 * per Y - 1 - e₁) (show (0 : ℤ) < per Y by omega)
      rw [add_mul, one_mul] at this; omega
    · have := Int.ediv_mul_le (w + 15 * per Y - 1 - e₁) (show (per Y : ℤ) ≠ 0 by omega)
      omega
  have cp : ∀ q, Y (q + j * per Y) = tr Y j Z (q + j * per Y) ↔ Y q = Z q := fun q => tr_iff hY.1 j q
  set Z' := shf (rvl (tr Y j Z)) (-len) with hZ'
  have cZ' : Cur S Z' := (cur_tr st.1.1 j).rvl.shf _
  have pZ' : per Z' = per Z := by rw [hZ', per_shf, per_rvl, per_tr]
  have bk : ∀ q, (shf (rvl Y) (-len) q = Z' q ↔ Y (len - 1 - q - j * per Y) = Z (len - 1 - q - j * per Y)) := fun q => by
    rw [← cp, hZ']
    simp only [shf_apply, rvl_apply]
    rw [show -1 - (q + -len) = len - 1 - q - j * per Y + j * per Y by ring]
    exact ⟨fun h => by have := congrArg S.inv h; rwa [S.inv_inv, S.inv_inv] at this, fun h => by rw [h]⟩
  obtain ⟨σ', hσ'⟩ : ∃ s, s = len - (e₁ + j * per Y) := ⟨_, rfl⟩
  have full' : ∀ q, σ' ≤ q → q < σ' + (e₁ - σ) → shf (rvl Y) (-len) q = Z' q := fun q h1 h2 => (bk q).mpr (full _ (by omega) (by omega))
  have st' : Sta (shf (rvl Y) (-len)) 27 Z' σ' := by
    refine ⟨⟨cZ', fun q h1 h2 => full' q h1 (by rw [pZ'] at h2; push_cast at h2; omega)⟩, fun hc => e3 ?_⟩
    have := (bk _).mp hc
    rwa [show len - 1 - (σ' - 1) - j * per Y = e₁ by omega] at this
  have mx' : ∀ Z₁ e', Mk (shf (rvl Y) (-len)) 27 Z₁ e' → per Z₁ ≤ per Z' := fun Z₁ e' h => by
    have h' := h.shf len
    rw [show shf (shf (rvl Y) (-len)) len = rvl Y by funext q; simp only [shf_apply]; congr 1; ring] at h'
    have h'' := h'.rvl
    rw [rvl_rvl] at h''
    have := mx _ _ h''
    rwa [per_rvl, per_shf, ← pZ'] at this
  refine ⟨Z, σ, D₀, _, _, Z', σ', σ' - (len - w - 15 * per Y) + 5 * per Y + 15 * per Z, _, _,
    ⟨C, hk, hD, fun h => (n46 h).elim, rfl, rfl⟩, ⟨Cr, ⟨by omega, by rw [e]; omega, Or.inr (Or.inl ⟨st', mx', by rw [e, pZ']⟩)⟩, by rw [e]; omega,
      fun h => (n46 (h46.mp h)).elim, rfl, rfl⟩, fun _ _ => ⟨mx, e₁ - σ, j, by omega, fun q h1 h2 => full q h1 (by omega), ?_, by omega, by omega, by omega⟩,
    fun _ _ => ⟨mx', e₁ - σ, j, by rw [pZ']; omega, full', fun hc => st.2 ?_, by rw [e]; omega, by rw [e]; omega, by rw [e, pZ']; omega⟩⟩
  · rw [show σ + (e₁ - σ) = e₁ by ring]; exact e3
  · have := (bk _).mp hc
    rwa [show len - 1 - (σ' + (e₁ - σ)) - j * per Y = σ - 1 by omega] at this

theorem Lf.st (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) : Sta Y 15 Z σ := by
  rcases L.kk.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact ⟨h.1.mono (by norm_num), h.2⟩
  · exact ⟨h.1.mono (by norm_num), h.2⟩

/-- The fork rule at a marker. -/
theorem Cx.cut (C : Cx R hn a b Y w p p' A B) {o : Obj S} (ho : o.ok) {Z : ℤ → S.E} {g d l : ℤ} (hm : Mk Y 15 Z g) (h1 : w ≤ g)
    (h2 : g + 15 * per Z ≤ w + 15 * per Y)
    (hc : g ≤ d ∧ d + 4 * per Z ≤ l ∧ g + 8 * per Z ≤ l ∧ d + 8 * per Z ≤ g + 15 * per Z ∧ l ≤ g + 15 * per Z) :
    Rc a b d o ∨ Rc b a ((S.path a b).length - l) o := by
  refine cut_reaches R ho hm.1.1 (u := g) (m := 15 * per Z) le_rfl (by push_cast; omega) (fun q h5 h6 => ?_)
  push_cast at h6
  rw [C.on q (by omega) (by omega), hm.2 q h5 (by push_cast; exact h6)]

theorem Lf.nums (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) :
    0 < (per Z : ℤ) ∧ 8 * (per Z : ℤ) < per Y ∧ w < σ ∧ σ ≤ w + per Y ∧ w + p ≤ E ∧ σ + 15 * per Z ≤ E ∧ E ≤ w + 7 * per Y ∧
      E ≤ D ∧ w + κ ≤ D ∧ D ≤ w + 7 * per Y := by
  have b := L.st.1.bound R L.cx.hY
  push_cast at b
  have p1 := L.st.1.1.1.pos
  have := L.hE
  have := L.hD
  have := L.kk.1
  have := L.kk.2.1
  have := L.cx.p7
  have := L.k55
  omega

/-- **Fork step for an object.** What leaves before `c` is reached from the other side a little later. -/
theorem Lf.step (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {o : Obj S} (ho : o.ok) {c F : ℤ} (h1 : σ + 15 * per Z ≤ c)
    (h2 : c ≤ w + 7 * per Y) (hF : 8 * c + 9 * per Y ≤ 8 * F) (h : ¬ Rc a b c o) : Rc b a ((S.path a b).length - F) o := by
  obtain ⟨n1, n2, n3, n4, _⟩ := L.nums
  obtain ⟨Z', g, pg, m, g1, g2⟩ := sta_at R L.cx.hY L.st.1 (c - 7 * per Z - 1)
  rcases L.cx.cut ho m.1 (d := max c g) (l := max (c + 4 * per Z) (g + 8 * per Z)) (by omega) (by rw [pg]; omega) (by rw [pg]; omega) with h3 | h3
  · exact (h (h3.mono (by omega))).elim
  · exact h3.mono (by omega)

/-- A line that one of whose ends leaves before the guard is seen from the other side by both ends. -/
theorem Lf.both (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {X : Ln S} (h : ¬ Byd a b E (.inr X)) {F : ℤ}
    (hF : 8 * E + 31 * per Y ≤ 8 * F) (η : Bool) : Rc b a ((S.path a b).length - F) (en (.inr X : OO S) η) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, _⟩ := L.nums
  have hY := L.cx.hY
  have pY := hY.1.pos
  obtain ⟨Zg, g, pg, mg, g1, g2⟩ := sta_at R hY L.st.1 (E - 7 * per Z - 1)
  have key : ∀ U : ℤ → S.E, Cur S U → ¬ Rc a b E (.nd (rvl U)) → Rc b a ((S.path a b).length - F) (.nd U) ∧
      Rc b a ((S.path a b).length - F) (.nd (rvl U)) := by
    intro U hU hc
    have k1 : (Obj.nd U).ok := hU.1
    have k2 : (Obj.nd (rvl U)).ok := hU.1.rvl
    constructor
    swap
    · exact L.step k2 n6 n7 (by omega) hc
    -- the next start
    obtain ⟨Zk, k, pk, mk, kl, kh⟩ : ∃ Zk k, per Zk = per Z ∧ Sta Y 15 Zk k ∧ max (E + 4 * per Z) (g + 8 * per Z) < k ∧
        (k = g + per Y ∨ (k = g + 2 * per Y ∧ k ≤ E + 4 * per Z + per Y)) := by
      by_cases c : max (E + 4 * per Z) (g + 8 * per Z) < g + per Y
      · obtain ⟨Z1, p1, m1⟩ := mg.lap hY.1 1
        rw [one_mul] at m1
        exact ⟨Z1, _, by omega, m1, c, Or.inl rfl⟩
      · obtain ⟨Z2, p2, m2⟩ := mg.lap hY.1 2
        exact ⟨Z2, _, by omega, m2, by omega, Or.inr ⟨rfl, by omega⟩⟩
    obtain ⟨Z3, p3, m3⟩ := mk.lap hY.1 1
    have h0 : ¬ Rc a b (k + 15 * per Z) (.nd U) := by
      intro h1
      have bs := bf_spec R (u := .pt a) trivial hU.1 ⟨trivial, trivial⟩
      have h2 : bf (.pt a) U < E := by
        by_contra h2
        exact hc (fun q hq => by rw [← bs.1 q (by omega)]; exact h1 q (by omega))
      obtain ⟨s, hs⟩ := after_g R (u := .pt a) trivial hU.1 ⟨trivial, trivial⟩ mg.1.1.1 bs (x := g) (d := max E g)
        (l := max (E + 4 * per Z) (g + 8 * per Z)) (by omega) (by rw [pg]; omega) (fun q h3 h4 => by
          rw [pg] at h4
          rw [h1 q (by omega), L.cx.on q (by omega) (by omega), mg.1.2 q h3 (by rw [pg]; push_cast; exact h4)])
      have := stp R mk le_rfl (hU.shf s) (g := max (E + 4 * per Z) (g + 8 * per Z)) (t := k + 15 * per Z) kl (fun q h3 h4 => by
        have e1 := hs q h3
        rw [h1 q h4, L.cx.on q (by omega) (by omega)] at e1; exact Option.some.inj e1)
      rw [pk] at this; omega
    rcases L.cx.cut k1 m3.1 (d := max (k + 15 * per Z) (k + per Y)) (l := max (k + 19 * per Z) (k + per Y + 8 * per Z)) (by omega)
      (by rw [p3, pk]; omega) (by rw [p3, pk]; omega) with h1 | h1
    · exact (h0 (h1.mono (by omega))).elim
    · exact h1.mono (by omega)
  have hX := rp_cur X
  by_cases c : Rc a b E (.nd (rvl (rp X)))
  · have c' : ¬ Rc a b E (.nd (rp X)) := fun c' => h (fun η => by cases η; exact c; exact c')
    have := key (rvl (rp X)) hX.rvl (by rw [rvl_rvl]; exact c')
    rw [rvl_rvl] at this
    cases η
    · exact this.1
    · exact this.2
  · have := key (rp X) hX c
    cases η
    · exact this.2
    · exact this.1

/-! Both sides together. -/
variable {Y' Z' : ℤ → S.E} {σ' κ' E' D' : ℤ} {A' B' : List (NE S)}

theorem len_lr (a b : G) : ((S.path b a).length : ℤ) = (S.path a b).length := by rw [len_rev]

/-- An object is seen well if it reaches `D`, and if it leaves before `M`, it is not reached from the other side as far as `N`. -/
def Dp (a b : G) (D M N : ℤ) (o : Obj S) : Prop := Rc a b D o ∧ (Rc a b M o ∨ ¬ Rc b a N o)

/-- The numbers of the two sides. -/
theorem sides (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) :
    8 * E + 31 * per Y + 8 * E' ≤ 8 * (S.path a b).length ∧ 8 * D + 9 * per Y + 8 * D' ≤ 8 * (S.path a b).length ∧
      (E + 2 * per Y) + (E' + 2 * per Y) ≤ (S.path a b).length ∧ (Has Y 46 → D + (E' + 2 * per Y) ≤ (S.path a b).length) ∧
      (Has Y' 46 → D' + (E + 2 * per Y) ≤ (S.path a b).length) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := L.nums
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := L'.nums
  have hE := L.hE
  have hE' := L'.hE
  have hD := L.hD
  have hD' := L'.hD
  have c0 := L.cx.p0
  have c1 := L.cx.p7
  have c2 := L.cx.q8
  have c3 := L.cx.q15
  have c4 := L.cx.gap
  have k := L.k55
  have k' := L'.k55
  rw [hp] at m2 m4 m7 m10 k'
  refine ⟨by omega, by omega, by omega, fun h => ?_, fun h => ?_⟩
  · have := L.k46 h; omega
  · have := L'.k46 h; rw [hp] at this; omega

/-- Every object is seen from one of the two sides. -/
theorem deep_or (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) {o : Obj S} (ho : o.ok) : Rc a b D o ∨ Rc b a D' o := by
  by_cases h : Rc a b D o
  · exact Or.inl h
  · obtain ⟨_, s2, _⟩ := sides L L' hp
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := L.nums
    exact Or.inr ((L.step ho (F := (S.path a b).length - D') (by omega) n10 (by omega) h).mono (by omega))

/-- An object that does not reach `D` from the left is seen well from the right. -/
theorem deep_r (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) {o : Obj S} (ho : o.ok) (h : ¬ Rc a b D o) :
    Dp b a D' (E' + 2 * per Y) (max ((S.path a b).length - (E' + 2 * per Y)) D) o :=
  ⟨(deep_or L L' hp ho).resolve_left h, Or.inr (fun h1 => h (h1.mono (le_max_right _ _)))⟩

theorem deep_l (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) {o : Obj S} (ho : o.ok) (h : ¬ Rc b a D' o) :
    Dp a b D (E + 2 * per Y) (max ((S.path a b).length - (E + 2 * per Y)) D') o :=
  ⟨(deep_or L L' hp ho).resolve_right h, Or.inr (fun h1 => h (h1.mono (le_max_right _ _)))⟩

/-- Every object is seen well from one of the two sides. -/
theorem deep_lr (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) {o : Obj S} (ho : o.ok) :
    Dp a b D (E + 2 * per Y) (max ((S.path a b).length - (E + 2 * per Y)) D') o ∨
      Dp b a D' (E' + 2 * per Y) (max ((S.path a b).length - (E' + 2 * per Y)) D) o := by
  by_cases h : Rc a b D o
  · by_cases h2 : Rc a b (E + 2 * per Y) o ∨ ¬ Rc b a (max ((S.path a b).length - (E + 2 * per Y)) D') o
    · exact Or.inl ⟨h, h2⟩
    · push_neg at h2
      obtain ⟨_, _, s3, _⟩ := sides L L' hp
      have := le_max_left ((S.path a b).length - (E + 2 * per Y)) D'
      exact Or.inr ⟨h2.2.mono (le_max_right _ _), Or.inl (h2.2.mono (by omega))⟩
  · exact Or.inr (deep_r L L' hp ho h)

/-- Every line is seen by both ends from one of the two sides. -/
theorem cover (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) (X : Ln S) : Byd a b E (.inr X) ∨ Byd b a E' (.inr X) := by
  by_cases h : Byd a b E (.inr X)
  · exact Or.inl h
  · right; intro η
    obtain ⟨s1, _⟩ := sides L L' hp
    exact (L.both h (F := (S.path a b).length - E') (by omega) η).mono (by omega)

variable (R hn)
/-! Blocks with ties -/
/-- A tie in the new path cuts it. -/
theorem q_cut {u v : OO S} (ht : (rot R hn).Tight u v) {P Q : List (newS R hn).E} {x : (newS R hn).E} (hx : kq R hn x = 4)
    (h : (RR R hn u v).map (Orb.mk _) = P ++ x :: Q) :
    ∃ X, (rot R hn).Tie u v X ∧ (RR R hn u X).map (Orb.mk _) = P ∧ (RR R hn X v).map (Orb.mk _) = Q := by
  obtain ⟨A, L, e1, e2, e3⟩ := List.map_eq_append_iff.mp h
  cases L with
  | nil => simp at e3
  | cons y L =>
    simp only [List.map_cons, List.cons.injEq] at e3
    obtain ⟨X, hX, _, f2, f3⟩ := crs_split R hn ht (x := y) (by rw [← kq_mk R hn, e3.1]; exact hx) e1
    exact ⟨X, hX, by rw [← f2]; exact e2, by rw [← f3]; exact e3.2⟩

theorem q_smul_path {u v : OO S} (ht : (rot R hn).Tight u v) {δ : G} (hδ : δ ∈ KD R hn) :
    (RR R hn (δ • u) (δ • v)).map (Orb.mk (KD R hn)) = (RR R hn u v).map (Orb.mk _) := by
  rw [RR_smul R hn ht]; exact Rot.map_mk hδ _

/-- The fork rule at three ties. -/
theorem tie_fork {a b : G} (ht : (rot R hn).Tight (.inl a) (.inl b)) {X₁ X X₃ : OO S} (hX : (rot R hn).Tie (.inl a) (.inl b) X)
    (h1 : (rot R hn).Tie (.inl a) X X₁) (h3 : (rot R hn).Tie X (.inl b) X₃) (z : G) :
    (RR R hn (.inl a) X₁).map (Orb.mk _) <+: qpath R hn a z ∨ (RR R hn X₃ (.inl b)).map (Orb.mk _) <:+ qpath R hn z b := by
  have hN := (rot R hn).hN
  have hL := hX.1
  have t1 := tie_halves R hn ht hX
  have aX := pt_ne R hn (a := a) hL
  have bX := pt_ne R hn (a := b) hL
  obtain ⟨δ, d1, d2, _⟩ := (rot R hn).exists_tight X (.inl z)
  have d2 : (rot R hn).Tight X (.inl (δ * z)) := d2
  have zX := pt_ne R hn (a := δ * z) hL
  obtain ⟨r, hr, r1⟩ := (rot R hn).orb_exists (o := .inl a) (c := .inl (δ * z)) hL zX
  have r1 : (rot R hn).d X (.inl a) (.inl (r * (δ * z))) ≤ 2 * n := r1
  have hrX := (rot R hn).H_fix hL hr
  have tz : (rot R hn).Tight X (.inl (r * (δ * z))) := by have := d2.smul (rot R hn) r; rw [hrX] at this; exact this
  have hrD0 : r ∈ KD R hn := (rot R hn).H_le_D hL hr
  have d1' : δ ∈ KD R hn := d1
  set z₂ := r * (δ * z) with hz₂
  have ez : (z₂ : QQ R hn) = z := ((Orb.qeq _).mpr ⟨r * δ, Subgroup.mul_mem _ hrD0 d1', by rw [mul_assoc]⟩).symm
  have z2X := pt_ne R hn (a := z₂) hL
  -- turn b about the tie to the side of z
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (rot R hn).d X (.inl a) (.inl z₂) + (rot R hn).d X (.inl z₂) (.inl ((rot R hn).ρ X ^ s * b)) = 2 * n := by
    have e : ∀ s : ℤ, (rot R hn).p X (.inl ((rot R hn).ρ X ^ s * b)) = (rot R hn).p X (.inl b) + 2 * (2 * n) * s := fun s => (rot R hn).p_pow hL bX s
    have h4 := hX.2.2.2
    unfold Rot.d at r1 h4 ⊢
    by_cases c1 : (rot R hn).p X (.inl a) < (rot R hn).p X (.inl b)
    · by_cases c2 : (rot R hn).p X (.inl a) ≤ (rot R hn).p X (.inl z₂)
      · exact ⟨0, by rw [e]; omega⟩
      · exact ⟨-1, by rw [e]; omega⟩
    · by_cases c2 : (rot R hn).p X (.inl z₂) ≤ (rot R hn).p X (.inl a)
      · exact ⟨0, by rw [e]; omega⟩
      · exact ⟨1, by rw [e]; omega⟩
  set r' := (rot R hn).ρ X ^ s
  have hr' : r' ∈ (rot R hn).H X := Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have hrX' := (rot R hn).H_fix hL hr'
  have hrD : r' ∈ KD R hn := (rot R hn).H_le_D hL hr'
  have b2X := pt_ne R hn (a := r' * b) hL
  have eb : ((r' * b : G) : QQ R hn) = b := ((Orb.qeq _).mpr ⟨r', hrD, rfl⟩).symm
  have tb : (rot R hn).Tight X (.inl (r' * b)) := by have := t1.2.smul (rot R hn) r'; rw [hrX'] at this; exact this
  by_cases c : 239 < (rot R hn).d X (.inl z₂) (.inl (r' * b))
  · right
    have tt := ((rot R hn).glue_tight hL z2X b2X c (by omega)).mpr ⟨tz.symm, tb⟩
    have h3' := h3.smul (rot R hn) r'
    rw [hrX'] at h3'
    have h3' : (rot R hn).Tie X (.inl (r' * b)) (r' • X₃) := h3'
    have k := ((rot R hn).tie_left hL b2X z2X (by rwa [Rot.d_comm]) (h3'.symm)).1.symm
    rw [← ez, ← eb, qpath_eq R hn tt, RR_split R hn tt k, List.map_append, List.map_cons]
    have := q_smul_path R hn (tie_halves R hn t1.2 h3).2 hrD
    rw [← this]
    exact (List.suffix_cons _ _).trans (List.suffix_append _ _)
  · left
    have c' : 239 < (rot R hn).d X (.inl a) (.inl z₂) := by omega
    have tt := ((rot R hn).glue_tight hL aX z2X c' r1).mpr ⟨t1.1, tz⟩
    have k := ((rot R hn).tie_left hL aX z2X c' h1).1
    rw [← ez, qpath_eq R hn tt, RR_split R hn tt k, List.map_append, List.map_cons]
    exact List.prefix_append _ _

end EB
