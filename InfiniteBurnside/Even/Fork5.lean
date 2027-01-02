import InfiniteBurnside.Even.Fork4
import InfiniteBurnside.Even.Tighten

/-! The two-sided choice at a piece of a later line, and what it gives for the new paths. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} {R : Rules S n} {hn : 239 < n}
variable {a b : G} {Y Z : ℤ → S.E} {w p p' : ℤ} {A B : List (NE S)} {σ κ E D : ℤ}

/-- The first marker as a part of the piece. -/
theorem Lf.parts (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) : ∃ i k : ℕ, σ = w + i ∧ E = σ + 15 * per Z + k ∧
    i + 15 * per Z + k ≤ 15 * per Y ∧ Blk S (seg Y σ (15 * per Z)) ∧
    seg Y w (15 * per Y) = seg Y w i ++ (seg Y σ (15 * per Z) ++ seg Y (σ + 15 * per Z) k) ++ seg Y E (15 * per Y - (i + 15 * per Z + k)) := by
  obtain ⟨n1, n2, n3, n4, _, n5, n6, _⟩ := L.nums
  obtain ⟨i, hi⟩ : ∃ i : ℕ, σ = w + i := ⟨(σ - w).toNat, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, E = σ + 15 * per Z + k := ⟨(E - (σ + 15 * per Z)).toNat, by omega⟩
  have h3 : i + 15 * per Z + k ≤ 15 * per Y := by omega
  refine ⟨i, k, hi, hk, h3, ?_, ?_⟩
  · refine ⟨Z, σ, 15 * per Z, L.st.1.1.1, ?_, by omega⟩
    unfold seg; apply List.map_congr_left; intro k hk
    have := List.mem_range.mp hk
    exact L.st.1.2 (σ + k) (by omega) (by push_cast; omega)
  · obtain ⟨r, hr⟩ : ∃ r, 15 * per Y = i + (15 * per Z + k) + r := ⟨15 * per Y - (i + 15 * per Z + k), by omega⟩
    rw [show 15 * per Y - (i + 15 * per Z + k) = r by omega, hr, seg_add, seg_add, seg_add, ← hi,
      show w + ((i + (15 * per Z + k) : ℕ) : ℤ) = E by push_cast; omega, show σ + ((15 * per Z : ℕ) : ℤ) = σ + 15 * per Z by push_cast; rfl]

theorem Lf.misses (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {X : OO S} (h : InA R hn (.inl a) (.inl b) (seg Y w (15 * per Y)) X) :
    ¬ Byd a b E X := by
  obtain ⟨i, k, h1, h2, h3, h4, h5⟩ := L.parts
  have pl := L.cx.pl
  rw [h5] at pl
  have pl := (Pl.app.mp (Pl.app.mp (Pl.app.mp pl).1).2).1
  rw [length_seg, ← h1] at pl
  refine byd_a R hn L.cx.ht h4 ?_ (seg_blk L.cx.hY.1 w (by omega)) pl (by rw [length_seg]; push_cast; omega) h
  rw [h5]; exact ⟨seg Y w i, seg Y (σ + 15 * per Z) k ++ seg Y E (15 * per Y - (i + 15 * per Z + k)), by simp⟩

/-- The data of one side for the abstract choice. -/
def Lf.flank (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {N K : ℤ} (hK : Pr ((S.path a b).length) Y Z w σ K)
    (hN : N ≤ max (((S.path a b).length : ℤ) - (E + 2 * per Y)) K) (hN' : Has Y 46 → N ≤ ((S.path a b).length : ℤ) - (E + 2 * per Y)) :
    (rot R hn).Flank (.inl a) (.inl b) where
  seen := Byd a b E
  deep q := ∃ η, Dp a b D (E + 2 * per Y) N (en q η)
  old := InA R hn (.inl a) (.inl b) (seg Y w (15 * per Y))
  old_tie _ h := h.1
  old_misses _ h := L.misses h
  transfer := by
    intro X q hL hne hs hd
    refine byd_b R hn hL hs (Ne.symm hne) ?_ hd
    rintro rfl; unfold Rot.d at hd; simp at hd
  pt := by
    rintro (c | X) hz ⟨η, h⟩
    · intro η'
      have h := h.1.mono L.nums.2.2.2.2.2.2.2.1
      cases η <;> cases η' <;> exact h
    · exact (hz ⟨X, rfl⟩).elim
  read := by
    rintro X q ho hne ⟨η, h⟩
    have hk := L.kk
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := L.nums
    refine inA_read R hn L.cx.hab L.cx.ht L.cx.hY (by omega) ho L.cx.pl (Z := Z) (σ := σ) (D := κ) (ℓ := w + κ) ?_ le_rfl (by push_cast; omega)
      (Ne.symm hne) (η := η) (h.1.mono n9)
    have : shf Y (w - w) = Y := by funext i; simp
    rw [this]; exact hk
  rigid := by
    rintro _ q ⟨X, rfl⟩ hne ⟨η, h⟩ hd ho hs
    exact L.rigid (Ne.symm hne) hK hN hN' h hd ho hs

variable {Y' Z' : ℤ → S.E} {σ' κ' E' D' : ℤ} {A' B' : List (NE S)}

theorem gates (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D)
    (L' : Lf (R := R) (hn := hn) b a Y' ((S.path a b).length - w - 15 * per Y) (15 * per Y - p') (15 * per Y - p) A' B' Z' σ' κ' E' D')
    (hp : per Y' = per Y) {N K N' K' : ℤ} (e : N = max (((S.path a b).length : ℤ) - (E + 2 * per Y)) D')
    (e' : N' = max (((S.path b a).length : ℤ) - (E' + 2 * per Y')) D) (hK hN h1 hK' hN' h1') :
    (rot R hn).Gates (L.flank (N := N) (K := K) hK hN h1) (L'.flank (N := N') (K := K') hK' hN' h1') where
  cover := by rintro _ ⟨X, rfl⟩; exact cover L L' hp X
  fork := by
    intro q _
    subst e e'
    rcases deep_lr L L' hp (en_ok q true) with h | h
    · exact Or.inl ⟨true, h⟩
    · exact Or.inr ⟨true, by rw [hp, len_lr]; exact h⟩
  toRight := by
    intro X _ h
    subst e e'
    have : ∃ η, ¬ Rc a b E (en X η) := by by_contra hc; push_neg at hc; exact h hc
    obtain ⟨η, h1⟩ := this
    have h2 := deep_r L L' hp (en_ok X η) (fun h2 => h1 (h2.mono L.nums.2.2.2.2.2.2.2.1))
    exact ⟨η, by rw [hp, len_lr]; exact h2⟩
  toLeft := by
    intro X _ h
    subst e e'
    have : ∃ η, ¬ Rc b a E' (en X η) := by by_contra hc; push_neg at hc; exact h hc
    obtain ⟨η, h1⟩ := this
    exact ⟨η, deep_l L L' hp (en_ok X η) (fun h2 => h1 (h2.mono L'.nums.2.2.2.2.2.2.2.1))⟩

/-- A point that keeps everything on the left has a path that starts in the same way, up to the cut. -/
theorem Lf.keep (L : Lf (R := R) (hn := hn) a b Y w p p' A B Z σ κ E D) {N K : ℤ} {hK hN h1} {y : G} (ht : (rot R hn).Tight (.inl a) (.inl y))
    (k : (L.flank (N := N) (K := K) hK hN h1).Keeps (.inl y)) {j : ℕ} (hj : j ≤ p) : A ++ (seg Y w j).map NE.old <+: RR R hn (.inl a) (.inl y) := by
  obtain ⟨k1, k2, k3⟩ := k
  have k1 : Byd a b E (.inl y) := k1
  obtain ⟨i, k, h1, h2, h3, h4, h5⟩ := L.parts
  obtain ⟨n1, _, _, _, n7, _⟩ := L.nums
  have pl := L.cx.pl
  rw [h5] at pl
  have plM := (Pl.app.mp (Pl.app.mp pl).1).2
  rw [length_seg, ← h1] at plM
  set M := seg Y σ (15 * per Z) ++ seg Y (σ + 15 * per Z) k with hM
  have lM : M.length = 15 * per Z + k := by rw [hM]; simp
  have hb : HB S M := ⟨_, h4, ⟨[], seg Y (σ + 15 * per Z) k, by rw [hM]; simp⟩⟩
  have gd : ∀ X : OO S, Byd a b E X → Gd (.inl a) X M := fun X hX => by
    refine ⟨fun ε η => ⟨σ, ?_⟩, hb⟩
    have := plM.congr (k := 0) (t' := T (.pt a) (en X η)) (fun q _ h6 => by rw [add_zero]; exact hX η q (by rw [lM] at h6; push_cast at h6; omega))
    rwa [add_zero] at this
  have ne : (.inl a : OO S) ≠ .inl y := by
    intro hc
    have hc := Sum.inl.inj hc
    subst hc
    obtain ⟨g, hg⟩ := plM.val (q := σ) le_rfl (by rw [lM]; push_cast; omega)
    rw [← k1 true σ (by omega)] at hg
    have hg : T (S := S) (.pt a) (.pt a) σ = some g := hg
    rw [T_pt, S.path_self] at hg
    unfold gz at hg; split at hg <;> simp at hg
  have hB := seg_blk L.cx.hY.1 w (show 7 * per Y ≤ 15 * per Y by omega)
  have dec := L.cx.dec
  have k2' : ∀ X, InA R hn (.inl a) (.inl b) (seg Y w (15 * per Y)) X → (rot R hn).p X (.inl y) = (rot R hn).p X (.inl b) := k2
  have k3' : ∀ X, (rot R hn).L X → 2 * n ≤ (rot R hn).d X (.inl a) (.inl y) → InA R hn (.inl a) (.inl b) (seg Y w (15 * per Y)) X ∨ Byd a b E X := k3
  rw [h5] at hB dec k2' k3'
  have := prefixA R hn h4 hM hB _ (.inl a) A B rfl L.cx.ht dec ne ht k2'
    (fun X hX => (k3' X hX.1 (le_of_eq hX.2.2.2.symm)).imp id (gd X)) (gd _ k1) (by unfold Rot.cp; ext z; simp [point_L R hn a])
  refine List.IsPrefix.trans ?_ this
  have e1 : seg Y w i ++ M = seg Y w (i + (15 * per Z + k)) := by
    rw [hM, seg_add, seg_add, h1]; congr 3
  rw [e1, show i + (15 * per Z + k) = j + (i + (15 * per Z + k) - j) by omega, seg_add, List.map_append, ← List.append_assoc]
  exact List.prefix_append _ _

/-- The fork rule with a gap, at a piece without ties. -/
theorem Cx.fork (C : Cx R hn a b Y w p p' A B) (z : G) {j k : ℕ} (hj : (j : ℤ) = p) (hk : (k : ℤ) = 15 * per Y - p') :
    ∃ δ ∈ KD R hn, ((rot R hn).Tight (.inl a) (.inl (δ * z)) ∧ A ++ (seg Y w j).map NE.old <+: RR R hn (.inl a) (.inl (δ * z))) ∨
      ((rot R hn).Tight (.inl (δ * z)) (.inl b) ∧ (seg Y (w + p') k).map NE.old ++ B <:+ RR R hn (.inl (δ * z)) (.inl b)) := by
  obtain ⟨Z, σ, κ, E, D, Z', σ', κ', E', D', L, L', P, P'⟩ := C.lf2 rfl
  have hp : per (shf (rvl Y) (-((S.path a b).length : ℤ))) = per Y := by rw [per_shf, per_rvl]
  have hH : Has (shf (rvl Y) (-((S.path a b).length : ℤ))) 46 ↔ Has Y 46 := ⟨fun h => h.of_shf.of_rvl, fun h => h.rvl.shf _⟩
  obtain ⟨_, _, s3, s4, s5⟩ := sides L L' hp
  have hD := L.hD
  have hD' := L'.hD
  have P'' : Pr ((S.path b a).length : ℤ) (shf (rvl Y) (-((S.path a b).length : ℤ))) Z' (((S.path a b).length : ℤ) - w - 15 * per Y) σ' (w + κ) := by
    rw [len_lr a b]; exact P'
  have G := gates L L' hp rfl rfl P (by omega) (fun h => by have := s5 (hH.mpr h); omega) P'' (by rw [hp, len_lr]; omega)
    (fun h => by rw [hp, len_lr]; have := s4 (hH.mp h); omega)
  obtain ⟨δ, d1, h | h⟩ := G.tight_choice (point_L R hn a) (point_L R hn b) (point_L R hn z) C.ht
  · exact ⟨δ, d1, Or.inl ⟨h.1, L.keep h.1 h.2 (by omega)⟩⟩
  · refine ⟨δ, d1, Or.inr ⟨h.1.symm, ?_⟩⟩
    have h1 := L'.keep (y := δ * z) h.1 h.2 (j := k) (by omega)
    have h2 : (rot R hn).Tight (.inl b) (.inl (δ * z)) := h.1
    rw [RR_rev R hn h2]
    obtain ⟨Q, hQ⟩ := h1
    refine ⟨(Q.map NE.inv).reverse, ?_⟩
    have e1 : seg (shf (rvl Y) (-((S.path a b).length : ℤ))) ((S.path a b).length - w - 15 * per Y) k = rl (seg Y (w + p') k) := by
      rw [seg_shf, rl_seg]; congr 1; omega
    rw [← hQ, e1]
    have e3 : (B.map NE.inv).reverse ++ (rl (seg Y (w + p') k)).map NE.old =
        (((seg Y (w + p') k).map NE.old ++ B).map NE.inv).reverse := by
      have := rev_decomp (A := ([] : List (NE S))) (B := B) (seg Y (w + p') k)
      simpa using this.symm
    rw [e3, List.map_append, List.reverse_append, rev_rev]

end EB
