import Burnside381.Odd.Frame.LocalPrice

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Line

/-- Distance from the reference point of a source to the target along a preferred path. -/
def lengthAt (ℓ : Line O) (i : Nat) (u : G) : Int :=
  ((ℓ.far i u).length : Int) - ℓ.W.length + ℓ.pos i

theorem Run.measure (ρ : Run ℓ n) {q : Int} {z : G} {a : Int} {T : List A}
    (r : IsRay n z a T) (v : Shows ℓ.back n q O.d z) :
    ∃ i₀, ∀ i, i₀ ≤ i → ℓ.lengthAt i z =
      ρ.at q + (wpow n.V O.d).length + (sg n.lab (q + O.d * n.p) a ++ T).length := by
  obtain ⟨ph, i₀, h⟩ := v
  refine ⟨i₀ + ρ.i₁, fun i hi => ?_⟩
  obtain ⟨P,U,f,b⟩ := h i (by omega)
  have hp := O.pref_pref ((ℓ.back i)⁻¹ * z)
  rw [f] at hp
  have tail := (r.of_mark hp ph b).2
  have src := mark_source ph f b
  have src' : n.vtx q * (S.ev P)⁻¹ = ℓ.back i := by rw [← src]; group
  obtain ⟨l,rp⟩ := ρ.mark i q P U (by omega) ph hp src'
  have len := ρ.len_to (i := i) (by omega) l
  unfold lengthAt far
  rw [f, rp, ← tail, List.length_append, List.length_append]
  omega

/-- Two sightings of the same oriented mark give an exact difference, even
when the original destinations are represented by sequences. -/
def Offset (ℓ m : Line O) (s : Nat → G) (k : Int) : Prop :=
  ∃ j₀, ∀ j, j₀ ≤ j → ∃ i₀, ∀ i, i₀ ≤ i → ℓ.lengthAt i (s j) - m.lengthAt i (s j) = k

theorem Offset.cancel {a b : Int} (h₁ : Offset ℓ m s a) (h₂ : Offset m ℓ s b) : a + b = 0 := by
  obtain ⟨j₁,h₁⟩ := h₁
  obtain ⟨j₂,h₂⟩ := h₂
  obtain ⟨i₁,f⟩ := h₁ (j₁+j₂) (by omega)
  obtain ⟨i₂,g⟩ := h₂ (j₁+j₂) (by omega)
  have := f (i₁+i₂) (by omega)
  have := g (i₁+i₂) (by omega)
  omega

theorem Run.offset (ρ : Run ℓ n) (τ : Run m n) {q : Int}
    (v : ∃ j₀, ∀ j, j₀ ≤ j → Shows ℓ.back n q O.d (s j) ∧ Shows m.back n q O.d (s j)) :
    Offset ℓ m s (ρ.at q - τ.at q) := by
  obtain ⟨j₀,v⟩ := v
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨a,T,r⟩ := n.exists_ray (s j)
  obtain ⟨i₁,f⟩ := ρ.measure r (v j hj).1
  obtain ⟨i₂,g⟩ := τ.measure r (v j hj).2
  refine ⟨i₁+i₂,fun i hi => ?_⟩
  rw [f i (by omega),g i (by omega)]
  omega

theorem Run.lastMark (ρ : Run ℓ n) (deep : Deep O.pref O.d ℓ.V)
    (ds : Dep ℓ s e) (dk : Dep ℓ t k)
    (gap : (200 * (O.e * ℓ.p) + ℓ.p) ≤ ℓ.kap 200 e - ℓ.kap 200 k)
    (off : e < ρ.at (ρ.q + O.d * n.p))
    (ag : Agree ℓ s n.rev.back (ρ.at (ρ.q + (O.d + 2 * O.e) * n.p))) :
    ∃ q, q = ρ.q + 2 * O.e * n.p ∧ ∃ j₀, ∀ j, j₀ ≤ j → Shows ℓ.back n q O.d (s j) ∧ Shows t n q O.d (s j) := by
  obtain ⟨p, hp, lo, hi⟩ := ℓ.laps_of_cost (lo := k) (hi := e) (d := 200) (k := O.e) (by omega) (by rw [Int.mul_left_comm]; omega)
  have dm := O.d_mul (ℓ.p : Int)
  have dn := O.d_mul (n.p : Int)
  have en := O.e_two n.p
  have tn : (2 * (O.e : Int)) * n.p = 2 * (O.e * n.p) := Int.mul_assoc _ _ _
  have all : ((O.d : Int) + 2 * O.e) * n.p = O.d * n.p + 2 * (O.e * n.p) := by rw [Int.add_mul, tn]
  rw [all] at ag
  let q := ρ.q + 2 * O.e * n.p
  have ph : n.Phase q := ρ.q_phase.add (2 * O.e)
  have qs : ρ.s ≤ q := by have := ρ.q_ge; unfold q; omega
  have qf : ρ.s ≤ q + O.d * n.p := by omega
  obtain ⟨j₀, f⟩ := ρ.read qf ag (by unfold q Run.at; omega)
  obtain ⟨j₁, r⟩ := ds
  refine ⟨q, rfl, j₀ + j₁, fun j hj => ?_⟩
  obtain ⟨i₀, h⟩ := f j (by omega)
  obtain ⟨D, hd⟩ := r j (by omega)
  obtain ⟨i, ih, il, iw⟩ := hd.at (i₀ + ρ.i₁)
  obtain ⟨T, ht⟩ := h i (by omega)
  have eq : (ℓ.W ++ sg ℓ.lab (ℓ.pos i) e) ++ D =
      (ρ.U i ++ sg n.lab ρ.s q) ++ (wpow n.V O.d ++ T) := by
    rw [← iw, ht, sg_split n.lab qs (by omega : q ≤ q + O.d * n.p), n.sg_phase ph O.d rfl]
    simp only [List.append_assoc]
  obtain ⟨M, _, tail⟩ := prefix_cut eq (by
    have len := ρ.len_to (i := i) (by omega) qs
    rw [List.length_append (as := ℓ.W)]
    have := length_sg ℓ.lab il
    unfold q at len ⊢; unfold Run.at at off len; omega)
  have vtx : n.vtx (q + O.d * n.p) * S.ev T = s j := by
    rw [←ρ.src_at (i := i) (by omega) qf, mul_assoc, ← S.ev_append, ← ht]
    unfold far; rw [O.ev_pref, mul_inv_left]
  constructor
  · refine ⟨ph, i₀ + ρ.i₁, fun l hl => ?_⟩
    obtain ⟨U, hu⟩ := h l (by omega)
    refine ⟨ρ.U l ++ sg n.lab ρ.s q,U,?_,?_⟩
    · change ℓ.far l (s j) = _
      rw [hu, sg_split n.lab qs (by omega : q ≤ q + O.d * n.p), n.sg_phase ph O.d rfl]
      simp only [List.append_assoc]
    · rw [←ρ.src_at (i := l) (by omega) qf, mul_assoc, ← S.ev_append, ← hu]
      unfold far; rw [O.ev_pref, mul_inv_left]
  obtain ⟨i₁, w⟩ := dk
  refine ⟨ph, i₁, fun l hl => ?_⟩
  obtain ⟨P, hP⟩ := w l hl
  obtain ⟨B, fb⟩ := hP.ahead hd deep hp lo (by omega)
  refine ⟨B ++ [ℓ.lab (-1)] ++ sg ℓ.lab (p + O.e * ℓ.p) e ++ M, T, ?_, vtx⟩
  rw [fb, tail]; simp only [List.append_assoc, List.cons_append, List.nil_append]
end Line
end Paths
