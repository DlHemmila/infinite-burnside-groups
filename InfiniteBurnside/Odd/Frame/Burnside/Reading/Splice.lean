import InfiniteBurnside.Odd.Frame.Burnside.Reading.Signals

set_option autoImplicit false

/-!
# Reading a five-lap display

A mark in lap three lies beyond both possible entries. Splicing there
determines the prefix for a fixed observer (`Late.share`) and fixes the
offset as the observer recedes (`Rd.place`).
-/

namespace Paths

open Words (Per)

variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}

/-- The paths from far back on `k` to `z` read `V⁵` from the vertex `g` on. -/
def FiveAt (k : Line O) (V : List A) (g z : G) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Q T, k.far i z = Q ++ wpow V 5 ++ T ∧ k.back i * S.ev Q = g

/-- The paths from far back on `ℓ` to `z` read `w` from `β` to `5 v`; position `0`
of `w` is at the vertex `g`. -/
def Rd (ℓ : Line O) (w : Int → A) (v : Nat) (g z : G) (β : Int) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Q T, ℓ.far i z = Q ++ sg w β (5 * v) ++ T ∧
    ℓ.back i * S.ev Q = g * S.ev (sg w 0 β)

namespace Scene

variable {R : Ranks O} {α : Type} {C : Scene R α} {X : α}

/-- A later lap that occurs, as a periodic sequence. -/
structure Late (R : Ranks O) (w : Int → A) (v : Nat) : Prop where
  v_pos : 0 < v
  per : Per w v
  lap : O.Lap (seg w 0 v)
  later : ¬ R.Cur (seg w 0 v)
  occurs : ∃ P T, O.Pref (P ++ wpow (seg w 0 v) O.d ++ T)

variable {w : Int → A} {v : Nat}

theorem Late.lap_at (L : Late R w v) (k : Int) : seg w (k * v) v = seg w 0 v := by
  have e : k * (v : Int) = 0 + k * v := by omega
  rw [e, seg_per L.per]

theorem Late.not_on (L : Late R w v) {n : Line O} (hn : R.Cur n.V) (k c : Int) :
    seg n.lab c v ≠ seg w (k * v) v := by
  obtain ⟨P, T, hp⟩ := L.occurs
  have h1 := R.later_not_on hn L.lap L.later hp rfl c
  rw [length_seg] at h1
  rw [L.lap_at]
  exact h1

/-- A current mark in a lap: its word and its place. -/
theorem Late.mark (L : Late R w v) : ∃ (U : List A) (a : Nat), R.Cur U ∧
    a + O.d * U.length ≤ v ∧ ∀ k : Int, seg w (k * v + a) (O.d * U.length) = wpow U O.d := by
  obtain ⟨P, T, hp⟩ := L.occurs
  obtain ⟨U, P₀, Q₀, hU, hUV⟩ := R.descend _ L.lap L.later _ P T hp rfl
  have hlen := congrArg List.length hUV
  rw [length_seg, List.length_append, List.length_append, length_wpow] at hlen
  refine ⟨U, P₀.length, hU, by omega, fun k => ?_⟩
  have h1 := L.lap_at k
  have e : v = P₀.length + (O.d * U.length + Q₀.length) := by omega
  rw [hUV, List.append_assoc] at h1
  have h1' : seg w (k * v) (P₀.length + (O.d * U.length + Q₀.length)) =
      P₀ ++ (wpow U O.d ++ Q₀) := by
    rw [← e]
    exact h1
  rw [seg_add, seg_add] at h1'
  have h2 := (List.append_inj h1' (length_seg _ _ _)).2
  exact (List.append_inj h2 (by rw [length_seg, length_wpow])).1

theorem Late.read_five (L : Late R w v) {ℓ : Line O} {g z : G}
    (h : FiveAt ℓ (seg w 0 v) g z) : Rd ℓ w v g z 0 := by
  have pow : wpow (seg w 0 v) 5 = sg w 0 (5 * v) := by
    rw [← seg_pow L.per, seg_eq_sg]
    congr 1
    omega
  obtain ⟨i₀, h⟩ := h
  refine ⟨i₀, fun i hi => ?_⟩
  obtain ⟨Q, T, f, e⟩ := h i hi
  exact ⟨Q, T, by rwa [← pow], by rw [sg_self]; exact e.trans (mul_one g).symm⟩

/-- Split every reading at the same mark in the third lap. -/
private theorem Late.third_lap (L : Late R w v) :
    ∃ U y m, R.Cur U ∧ 2 * (v : Int) ≤ y ∧
      ∀ {b : Int}, b ≤ 2 * v → sg w b (5 * v) =
        sg w b y ++ wpow U O.d ++ sg w (y + m) (5 * v) := by
  obtain ⟨U, a, hU, ha, hm⟩ := L.mark
  have hm := hm 2
  refine ⟨U, 2 * v + a, ((O.d * U.length : Nat) : Int), hU, by omega, ?_⟩
  intro b hb
  have start : b ≤ 2 * v + a := by omega
  have stop : 2 * v + a + ((O.d * U.length : Nat) : Int) ≤ 5 * v := by omega
  rw [sg_split w start (by omega), sg_split w (by omega) stop, sg_eq_seg, hm]
  simp only [List.append_assoc]

/-- Keep the first prefix and the second tail, even if the two entries differ. -/
theorem Late.share (L : Late R w v) {ℓ : Line O} {i : Nat} {g z z' : G}
    {β β' : Int} {Q T Q' T' : List A}
    (h0 : 0 ≤ β) (hβ : β ≤ 2 * v) (h0' : 0 ≤ β') (hβ' : β' ≤ 2 * v)
    (f : ℓ.far i z = Q ++ sg w β (5 * v) ++ T)
    (e : ℓ.back i * S.ev Q = g * S.ev (sg w 0 β))
    (f' : ℓ.far i z' = Q' ++ sg w β' (5 * v) ++ T')
    (e' : ℓ.back i * S.ev Q' = g * S.ev (sg w 0 β')) :
    ℓ.far i z' = Q ++ sg w β (5 * v) ++ T' := by
  obtain ⟨U, y, m, hU, hy, split⟩ := L.third_lap
  have hp := ℓ.far_pref i z
  have hp' := ℓ.far_pref i z'
  have g1 : ℓ.far i z = (Q ++ sg w β y) ++ wpow U O.d ++ (sg w (y + m) (5 * v) ++ T) := by
    rw [f, split hβ]
    simp only [List.append_assoc]
  have g2 : ℓ.far i z' = (Q' ++ sg w β' y) ++ wpow U O.d ++ (sg w (y + m) (5 * v) ++ T') := by
    rw [f', split hβ']
    simp only [List.append_assoc]
  rw [g1] at hp
  rw [g2] at hp'
  have hv : ∀ {b : Int} {Q₀ : List A}, 0 ≤ b → b ≤ 2 * v →
      ℓ.back i * S.ev Q₀ = g * S.ev (sg w 0 b) →
      ℓ.back i * S.ev (Q₀ ++ sg w b y) = g * S.ev (sg w 0 y) := by
    intro b Q₀ hb hb' he
    rw [S.ev_append, ← mul_assoc, he, sg_split w hb (by omega : b ≤ y), S.ev_append, mul_assoc]
  have h3 := hp.eq_before (R.cur_lap U hU) hp'
    (mul_left_cancel ((hv h0 hβ e).trans (hv h0' hβ' e').symm))
  rw [g2, ← h3, split hβ]
  simp only [List.append_assoc]

/-- The place of the display on the path does not move. -/
theorem Rd.place (L : Late R w v) {ℓ : Line O} {g z : G} {β : Int} (h : Rd ℓ w v g z β)
    (hβ : β ≤ 2 * v) : ∃ o : Int, ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ Q T,
      ℓ.far i z = Q ++ sg w β (5 * v) ++ T ∧
      (Q.length : Int) = ℓ.W.length + (o + β - ℓ.pos i) ∧
      ℓ.back i * S.ev Q = g * S.ev (sg w 0 β) := by
  obtain ⟨U, y, m, hU, _, split⟩ := L.third_lap
  obtain ⟨i₀, h⟩ := h
  obtain ⟨e, Re, hRe⟩ := ℓ.exists_ray z
  obtain ⟨i₁, hr⟩ := hRe.reads
  obtain ⟨Q₀, T₀, f₀, e₀⟩ := h (i₀ + i₁) (by omega)
  have form : ∀ {i : Nat} {Q T : List A}, ℓ.far i z = Q ++ sg w β (5 * v) ++ T →
      ℓ.far i z = (Q ++ sg w β y) ++ wpow U O.d ++ (sg w (y + m) (5 * v) ++ T) := by
    intro i Q T f
    rw [f, split hβ]
    simp only [List.append_assoc]
  have tail : ∀ {i : Nat} {Q T : List A}, ℓ.far i z = Q ++ sg w β (5 * v) ++ T →
      ℓ.back i * S.ev Q = g * S.ev (sg w 0 β) →
      S.ev T = (g * S.ev (sg w 0 β) * S.ev (sg w β (5 * v)))⁻¹ * z := by
    intro i Q T f he
    have h1 := O.ev_pref ((ℓ.back i)⁻¹ * z)
    have h2 : O.pref ((ℓ.back i)⁻¹ * z) = _ := f
    rw [h2, S.ev_append, S.ev_append] at h1
    rw [← he]
    have h3 : z = ℓ.back i * (S.ev Q * S.ev (sg w β (5 * v)) * S.ev T) := by
      rw [h1, mul_inv_left]
    conv => rhs; rw [h3]
    group
  refine ⟨e + Re.length - 5 * v - T₀.length, i₀ + i₁, fun i hi => ?_⟩
  obtain ⟨Q, T, f, he⟩ := h i (by omega)
  refine ⟨Q, T, f, ?_, he⟩
  have hp := ℓ.far_pref i z
  have hp₀ := ℓ.far_pref (i₀ + i₁) z
  rw [form f] at hp
  rw [form f₀] at hp₀
  have h3 := hp.eq_after (R.cur_lap U hU) hp₀ (by
    rw [S.ev_append, S.ev_append, tail f he, tail f₀ e₀])
  have h4 : T = T₀ := List.append_cancel_left h3
  obtain ⟨li, fi⟩ := hr i (by omega)
  have h5 := congrArg List.length (f.symm.trans fi)
  simp only [List.length_append] at h5
  have h6 := length_sg w (by omega : β ≤ 5 * (v : Int))
  have h7 := length_sg ℓ.lab li
  rw [h4] at h5
  omega

/-- The initial stretch on a current line ends before a lap of the display that is
read after its start. -/
theorem Late.before (L : Late R w v) {n : Line O} (hn : R.Cur n.V) {z : G} {e : Int} {Re Q T : List A}
    {i : Nat} {b k : Int} (hb : b ≤ k * v) (hk : k ≤ 4)
    (f : n.far i z = Q ++ sg w b (5 * v) ++ T) (_li : n.pos i ≤ e)
    (fi : n.far i z = n.W ++ sg n.lab (n.pos i) e ++ Re) (hQ : n.W.length ≤ Q.length) :
    (n.W.length : Int) + (e - n.pos i) < Q.length + ((k + 1) * v - b) := by
  apply Int.not_le.mp
  intro hle
  have hv := L.v_pos
  have h0 := Int.mul_le_mul_of_nonneg_right hk (by omega : (0 : Int) ≤ v)
  rw [Int.add_mul, Int.one_mul] at hle
  have h1 := mid (u₁ := n.pos i + (Q.length - n.W.length) + (k * v - b)) (u₂ := k * v) (k := v)
    (fi.symm.trans f) (by omega) (by omega) hb (by omega) (by omega)
  exact L.not_on hn k _ h1

end Scene

end Paths
