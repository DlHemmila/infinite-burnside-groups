import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Peak reduction in a graph with a height function. -/
namespace EB
open Relation

variable {V : Type}

/-- Steps that stay below height `M`. -/
def Below (A : V → V → Prop) (h : V → ℕ) (M : ℕ) (u v : V) : Prop := A u v ∧ h u < M ∧ h v < M
/-- A step of constant height between two vertices without lower neighbours. -/
def Level (A : V → V → Prop) (h : V → ℕ) (u v : V) : Prop := A u v ∧ h u = h v ∧ ∀ w, A u w → h u ≤ h w

theorem Below.symm' {A : V → V → Prop} (hA : ∀ u v, A u v → A v u) {h : V → ℕ} {M : ℕ} {u v : V}
    (H : ReflTransGen (Below A h M) u v) : ReflTransGen (Below A h M) v u := by
  induction H with
  | refl => exact .refl
  | tail _ h2 ih => exact .head ⟨hA _ _ h2.1, h2.2.2, h2.2.1⟩ ih

theorem peaks {A : V → V → Prop} (hA : ∀ u v, A u v → A v u) {h : V → ℕ}
    (P : ∀ v u u', A v u → A v u' → h u < h v → h u' < h v → ReflTransGen (Below A h (h v)) u u')
    (F : ∀ v v' u, A v v' → h v = h v' → A v u → h u < h v →
      ∃ u', A v' u' ∧ h u' < h v ∧ ReflTransGen (Below A h (h v)) u u')
    {u v : V} (hu : ∀ w, A u w → h u ≤ h w) (hv : ∀ w, A v w → h v ≤ h w)
    (H : ReflTransGen A u v) : ReflTransGen (Level A h) u v := by
  -- a common bound for the heights on the path
  have bound : ∀ {u v}, ReflTransGen A u v → ∃ M, ReflTransGen (Below A h M) u v ∧ h u < M := by
    intro u v H
    induction H with
    | refl => exact ⟨h u + 1, .refl, by omega⟩
    | @tail b c _ h2 ih =>
      obtain ⟨M, h3, h4⟩ := ih
      have mono : ReflTransGen (Below A h (M + h b + h c + 1)) u b :=
        ReflTransGen.mono (fun x y hxy => ⟨hxy.1, by have := hxy.2.1; omega, by have := hxy.2.2; omega⟩) h3
      exact ⟨M + h b + h c + 1, mono.tail ⟨h2, by omega, by omega⟩, by omega⟩
  obtain ⟨M, h1, h2⟩ := bound H
  clear H
  induction M using Nat.strong_induction_on generalizing u v with
  | _ M ih =>
  -- low x x' : x is lower than the top level, or x' is a lower neighbour
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  let low : V → V → Prop := fun x x' => (h x < m ∧ x' = x) ∨ (h x = m ∧ A x x' ∧ h x' < m)
  have step : ∀ x y, Below A h (m + 1) x y → ∀ x', low x x' →
      ∃ y', low y y' ∧ ReflTransGen (Below A h m) x' y' := by
    intro x y hxy x' hx
    obtain ⟨a1, a2, a3⟩ := hxy
    rcases hx with ⟨b1, rfl⟩ | ⟨b1, b2, b3⟩
    · by_cases c : h y < m
      · exact ⟨y, Or.inl ⟨c, rfl⟩, .single ⟨a1, b1, c⟩⟩
      · exact ⟨x', Or.inr ⟨by omega, hA _ _ a1, b1⟩, .refl⟩
    · by_cases c : h y < m
      · refine ⟨y, Or.inl ⟨c, rfl⟩, ?_⟩
        have := P x x' y b2 a1 (by omega) (by omega)
        rwa [b1] at this
      · obtain ⟨u', d1, d2, d3⟩ := F x y x' a1 (by omega) b2 (by omega)
        rw [b1] at d2 d3
        exact ⟨u', Or.inr ⟨by omega, d1, d2⟩, d3⟩
  have walk : ∀ {x y}, ReflTransGen (Below A h (m + 1)) x y → ∀ x', low x x' →
      ∃ y', low y y' ∧ ReflTransGen (Below A h m) x' y' := by
    intro x y H
    induction H with
    | refl => exact fun x' hx => ⟨x', hx, .refl⟩
    | tail _ h2 ih2 =>
      intro x' hx
      obtain ⟨y', e1, e2⟩ := ih2 x' hx
      obtain ⟨z', f1, f2⟩ := step _ _ h2 y' e1
      exact ⟨z', f1, e2.trans f2⟩
  by_cases c : h u < m
  · obtain ⟨y', e1, e2⟩ := walk h1 u (Or.inl ⟨c, rfl⟩)
    rcases e1 with ⟨g1, rfl⟩ | ⟨g1, g2, g3⟩
    · exact ih m (by omega) hu hv e2 c
    · have := hv _ g2; omega
  · -- the top level, without lower neighbours
    have hum : h u = m := by omega
    have nolow : ∀ x x', h x = m → A x x' → h x' < m →
        ∀ y, Below A h (m + 1) y x → h y = m → ∃ y', A y y' ∧ h y' < m := by
      intro x x' b1 b2 b3 y hyx b4
      obtain ⟨u', d1, d2, _⟩ := F x y x' (hA _ _ hyx.1) (by omega) b2 (by omega)
      exact ⟨u', d1, by omega⟩
    have : ∀ {y}, ReflTransGen (Below A h (m + 1)) u y →
        ReflTransGen (Level A h) u y ∧ h y = m ∧ ∀ w, A y w → m ≤ h w := by
      intro y H
      induction H with
      | refl => exact ⟨.refl, hum, fun w hw => by have := hu w hw; omega⟩
      | @tail b y _ h2 ih2 =>
        obtain ⟨e1, e2, e3⟩ := ih2
        have e4 : h y = m := by have := e3 y h2.1; have := h2.2.2; omega
        refine ⟨e1.tail ⟨h2.1, by omega, fun w hw => by have := e3 w hw; omega⟩, e4, fun w hw => ?_⟩
        by_contra hc
        obtain ⟨y', f1, f2⟩ := nolow y w e4 hw (by omega) b h2 e2
        have := e3 y' f1; omega
    exact (this h1).1

end EB
