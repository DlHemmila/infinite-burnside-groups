import InfiniteBurnside.Odd.Frame.Burnside.Free.Reduction
import InfiniteBurnside.Odd.Frame.Burnside.Words.PowerExtension

set_option autoImplicit false

/- A circle identifies all cuts and the two orientations. We retain both
   marked orientations, but only one chosen cut. -/
namespace Paths.Free
open Odd (Word Letter)

def Bare (u : Word) : Prop :=
  ∀ X Y Y', X ≠ [] → Y ≠ [] → u = X ++ Y → u = Y' ++ X → False
def Rot (u v : Word) : Prop := ∃ x y, u = x ++ y ∧ v = y ++ x
def Same (u v : Word) : Prop := Rot u v ∨ Rot (rev u) v

variable {u v w : Word}

theorem rev_len (u : Word) : (rev u).length = u.length := by simp [rev]

theorem Bare.inv (h : Bare u) : Bare (rev u) := by
  intro x y z hx hy d e
  have a := congrArg List.length (d.symm.trans e)
  simp only [List.length_append] at a
  have j := congrArg rev e
  have k := congrArg rev d
  rw [rev_rev, rev_add] at j k
  apply h _ _ _ _ _ j k
  · exact List.length_pos_iff.mp (by rw [rev_len]; exact List.length_pos_iff.mpr hx)
  · exact List.length_pos_iff.mp (by rw [rev_len]; have := List.length_pos_iff.mpr hy; omega)

theorem Rot.refl (u : Word) : Rot u u := ⟨[], u, rfl, (List.append_nil _).symm⟩
theorem Rot.symm (h : Rot u v) : Rot v u := by
  obtain ⟨x, y, h, k⟩ := h
  exact ⟨y, x, k, h⟩
theorem Rot.inv (h : Rot u v) : Rot (rev u) (rev v) := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  exact ⟨rev y, rev x, rev_add .., rev_add ..⟩
theorem Rot.len (h : Rot u v) : u.length = v.length := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  simp [Nat.add_comm]

theorem Rot.trans (h : Rot u v) (k : Rot v w) : Rot u w := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  obtain ⟨p, q, e, rfl⟩ := k
  by_cases a : y.length ≤ p.length
  · obtain ⟨m, rfl, rfl⟩ := prefix_cut e a
    exact ⟨m, q ++ y, List.append_assoc .., (List.append_assoc ..).symm⟩
  obtain ⟨m, rfl, rfl⟩ := prefix_cut e.symm (by omega)
  exact ⟨x ++ p, m, (List.append_assoc ..).symm, List.append_assoc ..⟩

theorem Same.refl (u : Word) : Same u u := Or.inl (Rot.refl u)
theorem Same.inv (u : Word) : Same u (rev u) := Or.inr (Rot.refl _)
theorem Same.symm (h : Same u v) : Same v u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa only [rev_rev] using h.symm.inv)
theorem Same.len (h : Same u v) : u.length = v.length := by
  rcases h with h | h
  · exact h.len
  simpa only [rev_len] using h.len
theorem Same.trans (h : Same u v) (k : Same v w) : Same u w := by
  rcases h with a | a <;> rcases k with b | b
  · exact Or.inl (a.trans b)
  · exact Or.inr (a.inv.trans b)
  · exact Or.inr (a.trans b)
  · exact Or.inl (by simpa only [rev_rev] using a.inv.trans b)
theorem Same.eq (h : Same u v) : Same u = Same v :=
  funext fun _ => propext ⟨h.symm.trans, h.trans⟩

def Domain (u : Word) : Prop :=
  ∀ v, Same u v → v ≠ [] ∧ ¬ Rot v (rev v) ∧
    ∀ x k, v = wpow x k → v.length ≤ x.length

theorem Domain.move (d : Domain u) (h : Same u v) : Domain v :=
  fun w hw => d w (h.trans hw)
theorem Domain.ne (d : Domain u) : u ≠ [] := (d u (.refl _)).1
theorem Domain.pos (d : Domain u) : 0 < u.length := List.length_pos_iff.mpr d.ne
theorem Domain.directed (d : Domain u) : ¬ Rot u (rev u) := (d u (.refl _)).2.1

end Paths.Free

/- Read the unbordered extension theorem on the actual four-letter alphabet. -/
namespace Paths.Free
open Odd (Word Letter)
open Words (Per PerOn Least Border Unbordered)

def code (a : Letter) : Nat := (if a.1 then 2 else 0) + (if a.2 then 1 else 0)
theorem code_inj : Function.Injective code := by
  intro ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {s : Int → Letter} {a : Int} {u v : Word}

theorem enc_per {m : Int} : Per (code ∘ s) m ↔ Per s m :=
  ⟨fun h i => code_inj (h i), fun h i => congrArg code (h i)⟩

theorem least_circle (d : Domain v) (h : Per s v.length) (sv : seg s 0 v.length = v) :
    Least (code ∘ s) v.length := by
  have pos := d.pos
  obtain ⟨m, m0, mn, pm, sm⟩ := Words.exists_least (Per s) (lo := 1) (by omega) h
  have eq : (v.length : Int) % m = 0 := by
    have lo := Int.emod_nonneg (v.length : Int) (show m ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos (v.length : Int) (show 0 < m by omega)
    apply Classical.byContradiction
    intro ne
    apply sm (↑v.length % m) (by omega) hi
    intro i
    have x := pm.add_mul (i + (v.length : Int) % m) ((v.length : Int) / m)
    have j := Int.emod_add_mul_ediv (v.length : Int) m
    rw [Int.mul_comm ((v.length : Int) / m) m] at x
    rw [show i + (v.length : Int) % m + m * ((v.length : Int) / m) = i + v.length by omega] at x
    exact x.symm.trans (h i)
  let q := ((v.length : Int) / m).toNat
  have me : (m.toNat : Int) = m := by omega
  have qe : (q : Int) = (v.length : Int) / m :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have len : q * m.toNat = v.length := by
    have j := Int.emod_add_mul_ediv (v.length : Int) m
    have f : ((q * m.toNat : Nat) : Int) = v.length := by
      rw [Int.natCast_mul, qe, me, Int.mul_comm]; omega
    omega
  have c := seg_pow (p := m.toNat) (s := s) (by rw [me]; exact pm) 0 q
  rw [len, sv] at c
  have t := (d _ (Same.refl v)).2.2 _ _ c
  rw [length_seg] at t
  exact ⟨enc_per.mpr h, by omega, fun k i j p => sm k (by omega) (by omega) (enc_per.mp p)⟩

theorem rotate_seg (d : Domain v) (h : Per s v.length) (sv : seg s 0 v.length = v)
    (c : Int) : Rot v (seg s c v.length) := by
  have pos := d.pos
  let j := (c % v.length).toNat
  have lo := Int.emod_nonneg c (show (v.length : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos c (show (0 : Int) < v.length by omega)
  have b : (j : Int) = c % v.length := Int.toNat_of_nonneg lo
  have r := seg_per h j (c / v.length) v.length
  have z := Int.emod_add_mul_ediv c v.length
  rw [Int.mul_comm (c / v.length), show (j : Int) + v.length * (c / v.length) = c by omega] at r
  refine ⟨seg s 0 j, seg s j (v.length - j), ?_, ?_⟩
  · have a := seg_add s 0 j (v.length - j)
    rw [show j + (v.length - j) = v.length by omega, sv, Int.zero_add] at a
    exact a
  have a := seg_add s j (v.length - j) j
  have f := seg_per h 0 1 j
  rw [Int.one_mul, Int.zero_add] at f
  rw [show v.length - j + j = v.length by omega,
    show (j : Int) + ((v.length - j : Nat) : Int) = v.length by omega, f] at a
  exact r.trans a

theorem seg_head {x y : Word} {n : Nat} (e : seg s a n = x ++ y) : seg s a x.length = x := by
  have l := congrArg List.length e
  rw [length_seg, List.length_append] at l
  rw [l, seg_add] at e
  exact (List.append_inj e (length_seg ..)).1

theorem seg_tail {x y : Word} {n : Nat} (e : seg s a n = x ++ y) :
    seg s (a + x.length) y.length = y := by
  have l := congrArg List.length e
  rw [length_seg, List.length_append] at l
  rw [l, seg_add] at e
  exact (List.append_inj e (length_seg ..)).2

theorem bare_seg {n : Nat} :
    Bare (seg s a n) ↔ Unbordered (code ∘ s) a n := by
  constructor
  · intro h j hj hn b
    have d : seg s a j.toNat = seg s (a + n - j) j.toNat :=
      seg_congr (fun i hi => code_inj (b i (by omega) (by omega)))
    have p := seg_add s a j.toNat (n - j.toNat)
    have q := seg_add s a (n - j.toNat) j.toNat
    rw [show j.toNat + (n - j.toNat) = n by omega] at p
    rw [show n - j.toNat + j.toNat = n by omega,
      show a + ((n - j.toNat : Nat) : Int) = a + n - j by omega, ← d] at q
    apply h _ _ _ _ _ p q <;> apply List.length_pos_iff.mp <;> rw [length_seg] <;> omega
  intro h x y z hx hy p q
  have l := congrArg List.length p
  have t := congrArg List.length q
  rw [length_seg, List.length_append] at l t
  have := List.length_pos_iff.mpr hy
  apply h x.length (by have := List.length_pos_iff.mpr hx; omega) (by omega)
  intro i hi it
  have r := seg_inj ((seg_head p).trans (seg_tail q).symm) i.toNat (by omega)
  rw [Int.toNat_of_nonneg hi, show a + z.length = a + n - x.length by omega] at r
  exact congrArg code r

theorem inside_seg {m n : Nat} {b : Int} (ab : a ≤ b) (f : b + m ≤ a + n) :
    ∃ x y, seg s a n = x ++ seg s b m ++ y := by
  let k := (b - a).toNat
  have j : a + k = b := by unfold k; omega
  have d : k + (m + (n - k - m)) = n := by omega
  have e := seg_add s a k (m + (n - k - m))
  rw [d, j, seg_add s b] at e
  exact ⟨_, _, e.trans (List.append_assoc ..).symm⟩

end Paths.Free

/- Enclosing a marked power even if it crosses the initially given cut. -/
namespace Paths.Free
open Odd (Word Letter)
open Words (Least PerOn Unbordered)

variable {s : Int → Letter} {a : Int} {u v : Word}

private theorem span_power {m : Nat} (e : seg s a ((m + 1) * u.length) = wpow u (m + 1)) :
    seg s a u.length = u ∧
    PerOn (code ∘ s) u.length a (a + ↑((m + 1) * u.length)) := by
  have p := e
  rw [wpow_succ] at p
  rw [wpow_succ'] at e
  refine ⟨seg_head p, ?_⟩
  have d := (seg_head e).trans (seg_tail p).symm
  rw [length_wpow] at d
  intro i lo hi
  rw [Nat.succ_mul, Int.natCast_add] at hi
  have f := seg_inj d (i - a).toNat (by omega)
  rw [show a + ((i - a).toNat : Int) = i by omega,
      show a + u.length + ((i - a).toNat : Int) = i + u.length by omega] at f
  exact congrArg code f

/-- A local power with an unbordered base cannot cross more than one
    whole turn. A short excess is a border. A long one gives a period. -/
private theorem fits {z : Int → Nat} {n p l : Int} (per : Least z n)
    (hp : 0 < p) (shape : ∃ k, l = k * p)
    (ub : Unbordered z a p) (loc : PerOn z p a (a + l)) (strict : l ≤ n ∨ p < n) :
    l ≤ n := by
  by_cases h : l ≤ n
  · exact h
  have n0 := per.2.1
  by_cases hi : n + p ≤ l
  · exact False.elim (per.2.2 p hp (by omega) (per.1.of_perOn n0 loc (by omega)))
  obtain ⟨k, r⟩ := shape
  have f := Words.border_power hp r ub (Words.agree_rep_of_perOn hp loc)
    (e := l - n) (by omega) (by omega) (by
      intro i _ _
      have t := per.1 (a + i)
      rw [show a + l - (l - n) + i = a + i + n by omega]
      exact t.symm)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at f
  omega

theorem wrap (d : Domain v) (m : Nat) (sm : u.length < v.length ∨ (u.length = v.length ∧ m = 0))
    (ne : u ≠ []) (b : Bare u)
    {j : Nat} {x y : Word} (h : wpow v j = x ++ wpow u (m + 1) ++ y) :
    ∃ w, Rot v w ∧ Bare w ∧ ∃ p q, w = p ++ wpow u (m + 1) ++ q := by
  obtain ⟨s, per, sv⟩ := exists_seq d.ne
  have cl := least_circle d per sv
  have t := seg_pow per 0 j
  rw [sv, h, List.append_assoc] at t
  have g := seg_head (seg_tail t)
  rw [length_wpow, Int.zero_add] at g
  obtain ⟨base, loc⟩ := span_power g
  have ub := bare_seg.mp (show Bare (seg s x.length u.length) from base.symm ▸ b)
  have hp := List.length_pos_iff.mpr ne
  have l0 : 0 < (↑((m + 1) * u.length) : Int) := by
    rw [Nat.succ_mul]; omega
  have le := fits cl (a := ↑x.length) (l := ↑((m + 1) * u.length)) (p := ↑u.length)
    (by omega) ⟨↑(m + 1), Int.natCast_mul ..⟩ ub loc (by
      rcases sm with h | ⟨q, rfl⟩
      · exact .inr (by omega)
      · exact .inl (by rw [Nat.one_mul, q]; omega))
  obtain ⟨c, g1, g2, hb⟩ := Words.power_extension cl (by omega : 0 < (↑u.length : Int))
    (Int.natCast_mul (m + 1) u.length) l0 le ub (Words.agree_rep_of_perOn (by omega) loc)
  obtain ⟨p, q, f⟩ := inside_seg (s := s) (m := (m + 1) * u.length) (n := v.length) g1 g2
  rw [g] at f
  exact ⟨_, rotate_seg d per sv c, bare_seg.mpr hb, p, q, f⟩

theorem some_bare (d : Domain v) : ∃ w, Rot v w ∧ Bare w := by
  cases v with
  | nil => exact False.elim (d.ne rfl)
  | cons a v =>
    have b : Bare [a] := by
      intro x y _ nx ny e _
      have t := congrArg List.length e
      rw [List.length_append, List.length_cons, List.length_nil] at t
      have := List.length_pos_iff.mpr nx
      have := List.length_pos_iff.mpr ny
      omega
    obtain ⟨w, t, h, _⟩ := wrap (u := [a]) d 0
        (by change 1 < v.length + 1 ∨ 1 = v.length + 1 ∧ (0 : Nat) = 0; omega)
        (by simp) b (j := 1) (x := []) (y := v) (by simp [wpow])
    exact ⟨w, t, h⟩

end Paths.Free
