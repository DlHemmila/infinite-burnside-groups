import InfiniteBurnside.Even.Result
import InfiniteBurnside.Odd.Frame.Burnside.Basis.Quotient
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation

/-!
# All exponents from 365, if all odd exponents from 93 are infinite

The even half is `EB.infinite_free_burnside` of `InfiniteBurnside/Even` (multiples of 8 from 240). The odd half is the hypothesis `OddFrom q`, in exactly the form of the odd proofs
(`Odd.burnside93`): the words `Odd.binary i` are different in the two-generator quotient. Only its definition is imported here
(`Odd/Frame/Burnside/Basis/Quotient.lean`), no part of its proof.
-/
namespace EB

/-- The free Burnside group on a set. -/
abbrev Bur (α : Type) (n : ℕ) : Type := FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}

theorem inf_of {α : Type} [Nontrivial α] {d n : ℕ} (h : d ∣ n) (hd : Infinite (Bur Bool d)) : Infinite (Bur α n) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let f : α → Bool := fun a => decide (a = x)
  have hf : Function.Surjective f := fun b => by
    cases b
    · exact ⟨y, by simp [f, hxy.symm]⟩
    · exact ⟨x, by simp [f]⟩
  let g : FreeGroup α →* Bur Bool d := (QuotientGroup.mk' _).comp (FreeGroup.map f)
  have hm : Function.Surjective (FreeGroup.map f) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨FreeGroup.of a, FreeGroup.map.of⟩
  have hg : Function.Surjective g := (QuotientGroup.mk'_surjective _).comp hm
  have hk : Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n} ≤ g.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨k, rfl⟩ := h
    show g (w ^ (d * k)) = 1
    have h1 : g (w ^ d) = 1 := by
      show ((FreeGroup.map f (w ^ d) : FreeGroup Bool) : Bur Bool d) = 1
      rw [QuotientGroup.eq_one_iff, map_pow]
      exact Subgroup.subset_normalClosure ⟨_, rfl⟩
    rw [pow_mul, map_pow, h1, one_pow]
  have hs : Function.Surjective (QuotientGroup.lift _ g hk) := fun z => by
    obtain ⟨w, hw⟩ := hg z; exact ⟨(w : Bur α n), hw⟩
  exact Infinite.of_surjective _ hs

/-- The statement of an odd theorem: all odd exponents from `q` on. -/
def OddFrom (q : ℕ) : Prop := ∀ n, q ≤ n → n % 2 = 1 → Function.Injective (fun i => Odd.classOf n (Odd.binary i))

section
variable {n : ℕ}

def revWord (w : Odd.Word) : Odd.Word := w.reverse.map Odd.opp

private theorem class_cancel (a : Odd.Letter) : Odd.classOf n [a, Odd.opp a] = Odd.classOf n [] :=
  Quotient.sound (s := Odd.burnSetoid n) ((Odd.burnCongruence n).cancel a)

theorem class_rev (w : Odd.Word) : Odd.classOf n (revWord w ++ w) = Odd.classOf n [] := by
  have mul : ∀ {u u' v v' : Odd.Word}, Odd.classOf n u = Odd.classOf n u' → Odd.classOf n v = Odd.classOf n v' → Odd.classOf n (u ++ v) = Odd.classOf n (u' ++ v') :=
    fun h k => Quotient.sound (s := Odd.burnSetoid n) ((Odd.burnCongruence n).mul (Quotient.exact (s := Odd.burnSetoid n) h) (Quotient.exact (s := Odd.burnSetoid n) k))
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : revWord (a :: w) ++ (a :: w) = revWord w ++ ([Odd.opp a, a] ++ w) := by simp [revWord]
    have c : Odd.classOf n [Odd.opp a, a] = Odd.classOf n [] := by
      have := class_cancel (n := n) (Odd.opp a)
      rwa [show Odd.opp (Odd.opp a) = a by simp [Odd.opp]] at this
    rw [e, mul rfl (mul c rfl)]
    exact ih
end

/-- The group structure of the two-generator quotient of the odd proof. -/
noncomputable abbrev obG (n : ℕ) : Group (Odd.Burnside n) :=
  letI : Inv (Odd.Burnside n) := ⟨fun x => Odd.classOf n (revWord (Quotient.out (s := Odd.burnSetoid n) x))⟩
  Group.ofLeftAxioms
    (fun a b c => Quotient.inductionOn₃ (s₁ := Odd.burnSetoid n) (s₂ := Odd.burnSetoid n) (s₃ := Odd.burnSetoid n) a b c fun u v w => by
      show Odd.classOf n ((u ++ v) ++ w) = Odd.classOf n (u ++ (v ++ w))
      rw [List.append_assoc])
    (fun a => Quotient.inductionOn (s := Odd.burnSetoid n) a fun _ => rfl)
    (fun a => by
      have e : Odd.classOf n (Quotient.out (s := Odd.burnSetoid n) a) = a := Quotient.out_eq (s := Odd.burnSetoid n) a
      conv => lhs; rhs; rw [← e]
      exact class_rev _)

/-- If the Thue-Morse words are different in the two-generator quotient of the odd proof, the free Burnside group `B(2, n)` is infinite. -/
theorem odd_inf {n : ℕ} (inj : Function.Injective (fun i => Odd.classOf n (Odd.binary i))) : Infinite (Bur Bool n) := by
  letI := obG n
  have ha : ∀ u v : Odd.Word, Odd.classOf n (u ++ v) = Odd.classOf n u * Odd.classOf n v := fun _ _ => rfl
  have h1 : Odd.classOf n [] = (1 : Odd.Burnside n) := rfl
  let φ : FreeGroup Bool →* Odd.Burnside n := FreeGroup.lift (fun i => Odd.classOf n [(i, true)])
  have inv : ∀ i, (Odd.classOf n [(i, true)])⁻¹ = Odd.classOf n [(i, false)] := fun i => by
    refine inv_eq_of_mul_eq_one_right ?_
    exact Quotient.sound (s := Odd.burnSetoid n) ((Odd.burnCongruence n).cancel (i, true))
  have hφ : ∀ u : List (Bool × Bool), φ (FreeGroup.mk u) = Odd.classOf n u := by
    intro u
    induction u with
    | nil => exact map_one φ
    | cons a u ih =>
      have e : (FreeGroup.mk (a :: u) : FreeGroup Bool) = FreeGroup.mk [a] * FreeGroup.mk u := by rw [FreeGroup.mul_mk]; rfl
      have e2 : φ (FreeGroup.mk [a]) = Odd.classOf n [a] := by
        obtain ⟨i, b⟩ := a
        cases b
        · rw [← inv i]; simp [φ, FreeGroup.lift_mk]
        · simp [φ, FreeGroup.lift_mk]
      rw [e, map_mul, e2, ih]; exact (ha [a] u).symm
  have hpow : ∀ (u : List (Bool × Bool)) (k : ℕ), (FreeGroup.mk u : FreeGroup Bool) ^ k = FreeGroup.mk (Odd.copies u k) := by
    intro u k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', ih, FreeGroup.mul_mk]; rfl
  have hk : Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n} ≤ φ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = w := ⟨w.toWord, FreeGroup.mk_toWord⟩
    show φ (FreeGroup.mk u ^ n) = 1
    rw [hpow, hφ]
    exact Quotient.sound (s := Odd.burnSetoid n) (show Odd.BurnRel n (Odd.copies u n) [] from fun _ _ e => e u)
  refine Infinite.of_injective (fun i : ℕ => ((FreeGroup.mk (Odd.binary i) : FreeGroup Bool) : Bur Bool n)) (fun i j h => ?_)
  refine inj ?_
  have h2 := congrArg (QuotientGroup.lift _ φ hk) h
  have h3 : φ (FreeGroup.mk (Odd.binary i)) = φ (FreeGroup.mk (Odd.binary j)) := h2
  rw [hφ, hφ] at h3; exact h3

theorem odd_inf_rank {q : ℕ} (hodd : OddFrom q) {α : Type} [Nontrivial α] {n d : ℕ} (h : d ∣ n) (h1 : q ≤ d) (h2 : d % 2 = 1) : Infinite (Bur α n) :=
  inf_of h (odd_inf (hodd d h1 h2))

/-- **What an odd theorem gives:** all odd exponents from the odd number `q` on give all exponents from `4 q - 7` on, as long as this is at least 233. -/
theorem burnside_of_odd {q : ℕ} (hq : q % 2 = 1) (hodd : OddFrom q) {α : Type} [Nontrivial α] {n : ℕ} (h0 : 233 ≤ n) (hn : 4 * q ≤ n + 7) : Infinite (Bur α n) := by
  have od : ∀ k, q ≤ k → k % 2 = 1 → Infinite (Bur Bool k) := fun k h1 h2 => odd_inf (hodd k h1 h2)
  rcases (by omega : n % 2 = 1 ∨ n % 4 = 2 ∨ 8 ∣ n ∨ n % 8 = 4) with h | h | h | h
  · exact inf_of (dvd_refl n) (od n (by omega) h)
  · exact inf_of (d := n / 2) ⟨2, by omega⟩ (od _ (by omega) (by omega))
  · exact inf_of (dvd_refl n) (infinite_free_burnside (by omega) h)
  · exact inf_of (d := n / 4) ⟨4, by omega⟩ (od _ (by omega) (by omega))

/-- **All exponents from 365, if all odd exponents from 93 are infinite.** -/
theorem burnside365 (odd93 : OddFrom 93) (m n : ℕ) (hm : 2 ≤ m) (hn : 365 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸ Subgroup.normalClosure {x : FreeGroup (Fin m) | ∃ w, x = w ^ n}) := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  exact burnside_of_odd (q := 93) (by decide) odd93 (α := Fin m) (by omega) (by omega)

/-- With the odd theorem from 93 all exponents from 233 on are infinite, except possibly 236, 244, ..., 364. -/
theorem burnside_mod93 (odd93 : OddFrom 93) {α : Type} [Nontrivial α] {n : ℕ} (hn : 233 ≤ n) (h : n % 8 ≠ 4 ∨ 365 ≤ n) : Infinite (Bur α n) := by
  rcases (by omega : 365 ≤ n ∨ n % 2 = 1 ∨ n % 4 = 2 ∨ 8 ∣ n) with h | h | h | h
  · exact burnside_of_odd (q := 93) (by decide) odd93 hn (by omega)
  · exact odd_inf_rank odd93 (dvd_refl n) (by omega) h
  · exact odd_inf_rank odd93 (d := n / 2) ⟨2, by omega⟩ (by omega) (by omega)
  · exact inf_of (dvd_refl n) (infinite_free_burnside (by omega) h)

end EB
