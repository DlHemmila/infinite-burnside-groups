import InfiniteBurnside.Even.Inh1

/-! The structure of finite subgroups passes to the quotient. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable (R : Rules S n) (hn : 239 < n) (h4 : 4 ∣ n) (b : Brn G n) (hs : SmallAll S)

/-- Complete finite subgroups of the quotient: the old ones, and the stabilizers of the new circles. -/
def CpQ (C : Subgroup (QQ R hn)) (θ : QQ R hn → DihedralGroup n) (r : ℕ) : Prop :=
  (∃ (C₀ : Subgroup G) (θ₀ : G → DihedralGroup n), b.Cp C₀ θ₀ r ∧ C = C₀.map (QuotientGroup.mk' (KD R hn)) ∧ ∀ g ∈ C₀, θ (g : QQ R hn) = θ₀ g) ∨
  (∃ X, (rot R hn).L X ∧ C = CX R hn X ∧ θ = thQ R hn X ∧ r = b.L + 1)

include h4 hs in
theorem rk_new {X : OO S} (hX : (rot R hn).L X) {g : G} (hg : g • X = X) :
    rkQ R hn b (g : QQ R hn) = b.L + 1 ↔ ∃ c : ℤ, Rot.Tr (rot R hn) X g c ∧ ¬ (n : ℤ) ∣ c := by
  constructor
  · intro h
    have old : ∀ f : G, (∃ m : ℕ, 0 < m ∧ f ^ m = 1) → (f : QQ R hn) = g → False := fun f hf h1 => by
      have := rkQ_eq R hn h4 b hs hf
      rw [h1, h] at this
      have := b.rk_le f; omega
    rcases Rot.tr_or_rf hX hg with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨c, hc, fun ⟨k, hk⟩ => ?_⟩
      have h1 := (ρ_tr R hn hX (-k)).mul hc
      rw [hk, mul_neg, neg_add_cancel] at h1
      exact old _ (tr_fin R hn hX h1) (mk_eq R hn (ρ_mk R hn hX (-k)))
    · exact (old g (rf_fin R hn hX hc) rfl).elim
  · rintro ⟨c, h1, h2⟩
    unfold rkQ; rw [dif_neg]
    rintro ⟨f, h3, h5⟩
    exact h2 (no_lift R hn hs hX h1 h5 h3)

theorem dvd_c {c : ℤ} : (n : ℤ) ∣ c ↔ ((c : ℤ) : ZMod n) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c n).symm

include h4 hs in
theorem top_new {X : OO S} (hX : (rot R hn).L X) {q : QQ R hn} (hq : q ∈ CX R hn X) :
    rkQ R hn b q = b.L + 1 ↔ ∃ i, i ≠ 0 ∧ thQ R hn X q = .r i := by
  obtain ⟨g, hg, rfl⟩ := hq
  have hg : g • X = X := hg
  refine (rk_new R hn h4 b hs hX hg).trans ?_
  show _ ↔ ∃ i, i ≠ 0 ∧ thQ R hn X (g : QQ R hn) = .r i
  rw [thQ_eq R hn hX hg]
  constructor
  · rintro ⟨c, h1, h2⟩; exact ⟨_, fun h => h2 (dvd_c.mpr h), thG_tr R hn hX h1⟩
  · rintro ⟨i, h1, h2⟩
    rcases Rot.tr_or_rf hX hg with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [thG_tr R hn hX hc] at h2
      have : (c : ZMod n) = i := by injection h2
      exact ⟨c, hc, fun h => h1 (by rw [← this]; exact dvd_c.mp h)⟩
    · rw [thG_rf R hn hX hc] at h2; exact absurd h2 (by simp)

/-! Relations in the stabilizer of a circle -/
include b in
theorem rel_D (h2n : 2 ∣ n) {X : OO S} (hX : (rot R hn).L X) : ∃ (ψ : G → G) (C : Subgroup G), Finite C ∧ HomOn (MulAction.stabilizer G X) ψ ∧
    (∀ g ∈ MulAction.stabilizer G X, ψ g ∈ C) ∧
    ∀ u ∈ MulAction.stabilizer G X, ∀ v ∈ MulAction.stabilizer G X, thG R hn X u = thG R hn X v → ψ u = ψ v → (u : QQ R hn) = v := by
  obtain ⟨ψ, C, hC, h1, h2, h3⟩ := Rot.line_hom (rot_lap R hn) b hX
  refine ⟨ψ, C, hC, h1, h3, fun u hu v hv e1 e2 => ?_⟩
  have hu' : u • X = X := hu
  have hv' : v • X = X := hv
  have hψ : ψ (u * v⁻¹) = 1 := by rw [h1 _ hu _ (Subgroup.inv_mem _ hv), h1.inv hv, e2, mul_inv_cancel]
  have ht : ∃ k : ℤ, Rot.Tr (rot R hn) X (u * v⁻¹) (n * k) := by
    rcases Rot.tr_or_rf hX hu' with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases Rot.tr_or_rf hX hv' with ⟨d, hd⟩ | ⟨d, hd⟩
    · rw [thG_tr R hn hX hc, thG_tr R hn hX hd] at e1
      have : (c : ZMod n) = d := by injection e1
      obtain ⟨k, hk⟩ := dvd_c.mpr (show ((c - d : ℤ) : ZMod n) = 0 by push_cast; rw [this, sub_self])
      exact ⟨k, by have := hc.mul hd.inv; rwa [← sub_eq_add_neg, hk] at this⟩
    · rw [thG_tr R hn hX hc, thG_rf R hn hX hd] at e1; exact absurd e1 (by simp)
    · rw [thG_rf R hn hX hc, thG_tr R hn hX hd] at e1; exact absurd e1 (by simp)
    · rw [thG_rf R hn hX hc, thG_rf R hn hX hd] at e1
      have : ((-c : ℤ) : ZMod n) = (-d : ℤ) := by injection e1
      obtain ⟨k, hk⟩ := dvd_c.mpr (show ((c - d : ℤ) : ZMod n) = 0 by push_cast at this ⊢; rw [neg_inj.mp this, sub_self])
      exact ⟨k, by have := hc.mul hd.inv; rwa [hk] at this⟩
  obtain ⟨k, hk⟩ := ht
  have := Rot.in_D (rot_lap R hn) b hX hC h1 h2 h3 hk hψ
  have h5 : u * v⁻¹ ∈ (rot R hn).D := by rw [this]; exact ρ_mk R hn hX k
  have h6 := mk_eq R hn (g := v) h5
  rwa [inv_mul_cancel_right] at h6

theorem thG_pow {X : OO S} (hX : (rot R hn).L X) {g : G} (hg : g • X = X) (k : ℕ) : thG R hn X (g ^ k) = thG R hn X g ^ k := by
  have h : HomOn (MulAction.stabilizer G X) (thG R hn X) := fun x hx y hy => thG_mul R hn hX hx hy
  exact h.pow (x := g) hg k

/-- Laws pass through homomorphisms. -/
theorem Law.map {B B' : Type} [Group B] [Group B'] {E : Subgroup B} {φ : B → B'} (h : HomOn E φ) {x w : B} (hx : x ∈ E) (hw : w ∈ E) (hl : Law n x w) :
    Law n (φ x) (φ w) := by
  have p := fun k => E.pow_mem hx k
  have q := fun k => E.inv_mem (p k)
  obtain ⟨l1, l2, l3⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.pow hx, ← h _ (p _) _ hw, l1, h _ hw _ (p _)]
  · have e := congrArg φ l2
    rw [h _ (E.mul_mem (q 3) hw) _ (p 3), h _ (q 3) _ hw, h.inv (p 3), h.pow hx,
      h _ (E.mul_mem (E.mul_mem (E.mul_mem (E.inv_mem hx) hw) hx) (E.inv_mem hw)) _ (E.mul_mem (E.mul_mem (q 2) hw) (p 2)),
      h _ (E.mul_mem (E.mul_mem (E.inv_mem hx) hw) hx) _ (E.inv_mem hw), h _ (E.mul_mem (E.inv_mem hx) hw) _ hx, h _ (E.inv_mem hx) _ hw,
      h.inv hx, h.inv hw, h _ (E.mul_mem (q 2) hw) _ (p 2), h _ (q 2) _ hw, h.inv (p 2), h.pow hx] at e
    exact e
  · have e := congrArg φ l3
    rw [h _ (E.mul_mem (q 4) hw) _ (p 4), h _ (q 4) _ hw, h.inv (p 4), h.pow hx,
      h _ (E.mul_mem (E.mul_mem (E.mul_mem (q 2) hw) (p 2)) (E.inv_mem hw)) _ (E.mul_mem (E.mul_mem (q 2) hw) (p 2)),
      h _ (E.mul_mem (E.mul_mem (q 2) hw) (p 2)) _ (E.inv_mem hw),
      h.inv hw, h _ (E.mul_mem (q 2) hw) _ (p 2), h _ (q 2) _ hw, h.inv (p 2), h.pow hx] at e
    exact e

theorem mk_hom (E : Subgroup G) : HomOn E (fun g : G => (g : QQ R hn)) := fun _ _ _ _ => rfl

include h4 b in
theorem lawQ (F : Subgroup (QQ R hn)) (hF : Finite F) : ∀ x ∈ F, ∀ w ∈ F, Law n x w := by
  intro x hx w hw
  rcases lift_or R hn hF with ⟨E, h1, h2, h3⟩ | ⟨X, hX, h, _⟩
  · obtain ⟨x, hx', rfl⟩ := h3 _ hx
    obtain ⟨w, hw', rfl⟩ := h3 _ hw
    exact (b.law E h1 x hx' w hw').map (mk_hom R hn E) hx' hw'
  · obtain ⟨x, hx', rfl⟩ := h _ hx
    obtain ⟨w, hw', rfl⟩ := h _ hw
    obtain ⟨ψ, C, hC, k1, k2, k3⟩ := rel_D R hn b (by omega) hX
    have hxE : x ∈ MulAction.stabilizer G X := hx'
    have hwE : w ∈ MulAction.stabilizer G X := hw'
    have θh : HomOn (MulAction.stabilizer G X) (thG R hn X) := fun x hx y hy => thG_mul R hn hX hx hy
    have l1 := Di.law h4 (thG R hn X x) (thG R hn X w)
    have l2 := b.law C hC _ (k2 x hxE) _ (k2 w hwE)
    set E := MulAction.stabilizer G X with hE
    have p := fun k => E.pow_mem hxE k
    have q := fun k => E.inv_mem (p k)
    have xi := E.inv_mem hxE
    have wi := E.inv_mem hwE
    refine ⟨?_, ?_, ?_⟩
    · refine k3 _ (E.mul_mem (p (n / 2)) hwE) _ (E.mul_mem hwE (p (n / 2))) ?_ ?_
      · rw [θh _ (p _) _ hwE, θh _ hwE _ (p _), θh.pow hxE]; exact l1.1
      · rw [k1 _ (p _) _ hwE, k1 _ hwE _ (p _), k1.pow hxE]; exact l2.1
    · refine k3 _ (E.mul_mem (E.mul_mem (q 3) hwE) (p 3)) _
        (E.mul_mem (E.mul_mem (E.mul_mem (E.mul_mem xi hwE) hxE) wi) (E.mul_mem (E.mul_mem (q 2) hwE) (p 2))) ?_ ?_
      · rw [θh _ (E.mul_mem (q 3) hwE) _ (p 3), θh _ (q 3) _ hwE, θh.inv (p 3), θh.pow hxE,
          θh _ (E.mul_mem (E.mul_mem (E.mul_mem xi hwE) hxE) wi) _ (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)),
          θh _ (E.mul_mem (E.mul_mem xi hwE) hxE) _ wi, θh _ (E.mul_mem xi hwE) _ hxE, θh _ xi _ hwE,
          θh.inv hxE, θh.inv hwE, θh _ (E.mul_mem (q 2) hwE) _ (p 2), θh _ (q 2) _ hwE, θh.inv (p 2), θh.pow hxE]
        exact l1.2.1
      · rw [k1 _ (E.mul_mem (q 3) hwE) _ (p 3), k1 _ (q 3) _ hwE, k1.inv (p 3), k1.pow hxE,
          k1 _ (E.mul_mem (E.mul_mem (E.mul_mem xi hwE) hxE) wi) _ (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)),
          k1 _ (E.mul_mem (E.mul_mem xi hwE) hxE) _ wi, k1 _ (E.mul_mem xi hwE) _ hxE, k1 _ xi _ hwE,
          k1.inv hxE, k1.inv hwE, k1 _ (E.mul_mem (q 2) hwE) _ (p 2), k1 _ (q 2) _ hwE, k1.inv (p 2), k1.pow hxE]
        exact l2.2.1
    · refine k3 _ (E.mul_mem (E.mul_mem (q 4) hwE) (p 4)) _
        (E.mul_mem (E.mul_mem (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)) wi) (E.mul_mem (E.mul_mem (q 2) hwE) (p 2))) ?_ ?_
      · rw [θh _ (E.mul_mem (q 4) hwE) _ (p 4), θh _ (q 4) _ hwE, θh.inv (p 4), θh.pow hxE,
          θh _ (E.mul_mem (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)) wi) _ (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)),
          θh _ (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)) _ wi,
          θh.inv hwE, θh _ (E.mul_mem (q 2) hwE) _ (p 2), θh _ (q 2) _ hwE, θh.inv (p 2), θh.pow hxE]
        exact l1.2.2
      · rw [k1 _ (E.mul_mem (q 4) hwE) _ (p 4), k1 _ (q 4) _ hwE, k1.inv (p 4), k1.pow hxE,
          k1 _ (E.mul_mem (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)) wi) _ (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)),
          k1 _ (E.mul_mem (E.mul_mem (q 2) hwE) (p 2)) _ wi,
          k1.inv hwE, k1 _ (E.mul_mem (q 2) hwE) _ (p 2), k1 _ (q 2) _ hwE, k1.inv (p 2), k1.pow hxE]
        exact l2.2.2

include h4 b in
theorem expQ (x : QQ R hn) (hx : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) : x ^ n = 1 := by
  rcases lift_or R hn (zpowers_fin hx) with ⟨E, h1, h2, h3⟩ | ⟨X, hX, h, _⟩
  · obtain ⟨g, hg, rfl⟩ := h3 x (Subgroup.mem_zpowers x)
    have := b.expF h1 hg
    show ((g ^ n : G) : QQ R hn) = 1
    rw [this]; rfl
  · obtain ⟨g, hg, rfl⟩ := h x (Subgroup.mem_zpowers x)
    obtain ⟨ψ, C, hC, k1, k2, k3⟩ := rel_D R hn b (by omega) hX
    have hgE : g ∈ MulAction.stabilizer G X := hg
    have h1E := Subgroup.one_mem (MulAction.stabilizer G X)
    refine k3 (g ^ n) (Subgroup.pow_mem _ hgE n) 1 h1E ?_ ?_
    · rw [thG_pow R hn hX hg, Di.pow_n (by omega)]
      have : HomOn (MulAction.stabilizer G X) (thG R hn X) := fun x hx y hy => thG_mul R hn hX hx hy
      exact this.one.symm
    · rw [k1.pow hgE, b.expF hC (k2 g hgE), k1.one]

end EB
