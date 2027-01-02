import InfiniteBurnside.Even.JKey
import InfiniteBurnside.Even.Chain

/-! The new edges and vertices, and the joint path of two objects. -/
namespace EB
variable {G : Type} [Group G]

/-- Edges of the new graph, before dividing by the kernel. -/
inductive NE (S : PathSys G)
  | old (e : S.E)
  | ent (X : Ln S) (A : Set (OO S)) (e : S.E)
  | lea (X : Ln S) (A : Set (OO S)) (e : S.E)
  | crs (X : Ln S) (A B : Set (OO S))
  | cor (u v : OO S) (A B : Set (OO S))

inductive NV (S : PathSys G)
  | old (v : S.V)
  | circ (X : Ln S) (A : Set (OO S))

variable {S : PathSys G} {n : ℕ}

def sA (g : G) (A : Set (OO S)) : Set (OO S) := (fun z => g • z) '' A
theorem sA_one (A : Set (OO S)) : sA 1 A = A := by unfold sA; simp
theorem sA_mul (g h : G) (A : Set (OO S)) : sA (g * h) A = sA g (sA h A) := by
  unfold sA; rw [Set.image_image]; simp only [mul_smul]

instance : MulAction G (NE S) where
  smul g e := match e with
    | .old e => .old (g • e)
    | .ent X A e => .ent (g • X) (sA g A) (g • e)
    | .lea X A e => .lea (g • X) (sA g A) (g • e)
    | .crs X A B => .crs (g • X) (sA g A) (sA g B)
    | .cor u v A B => .cor (g • u) (g • v) (sA g A) (sA g B)
  one_smul e := by
    cases e with
    | old e => exact congrArg NE.old (one_smul G e)
    | ent X A e => exact congr (congr (congrArg NE.ent (one_smul G X)) (sA_one A)) (one_smul G e)
    | lea X A e => exact congr (congr (congrArg NE.lea (one_smul G X)) (sA_one A)) (one_smul G e)
    | crs X A B => exact congr (congr (congrArg NE.crs (one_smul G X)) (sA_one A)) (sA_one B)
    | cor u v A B => exact congr (congr (congr (congrArg NE.cor (one_smul G u)) (one_smul G v)) (sA_one A)) (sA_one B)
  mul_smul g h e := by
    cases e with
    | old e => exact congrArg NE.old (mul_smul g h e)
    | ent X A e =>
      show NE.ent ((g * h) • X) (sA (g * h) A) ((g * h) • e) = NE.ent (g • h • X) (sA g (sA h A)) (g • h • e)
      rw [mul_smul, mul_smul, sA_mul]
    | lea X A e =>
      show NE.lea ((g * h) • X) (sA (g * h) A) ((g * h) • e) = NE.lea (g • h • X) (sA g (sA h A)) (g • h • e)
      rw [mul_smul, mul_smul, sA_mul]
    | crs X A B =>
      show NE.crs ((g * h) • X) (sA (g * h) A) (sA (g * h) B) = NE.crs (g • h • X) (sA g (sA h A)) (sA g (sA h B))
      rw [mul_smul, sA_mul, sA_mul]
    | cor u v A B =>
      show NE.cor ((g * h) • u) ((g * h) • v) (sA (g * h) A) (sA (g * h) B) = NE.cor (g • h • u) (g • h • v) (sA g (sA h A)) (sA g (sA h B))
      rw [mul_smul, mul_smul, sA_mul, sA_mul]

instance : MulAction G (NV S) where
  smul g v := match v with
    | .old v => .old (g • v)
    | .circ X A => .circ (g • X) (sA g A)
  one_smul v := by
    cases v with
    | old v => exact congrArg NV.old (one_smul G v)
    | circ X A => exact congr (congrArg NV.circ (one_smul G X)) (sA_one A)
  mul_smul g h v := by
    cases v with
    | old v => exact congrArg NV.old (mul_smul g h v)
    | circ X A =>
      show NV.circ ((g * h) • X) (sA (g * h) A) = NV.circ (g • h • X) (sA g (sA h A))
      rw [mul_smul, sA_mul]

theorem sm_old (g : G) (e : S.E) : g • NE.old e = NE.old (g • e) := rfl
theorem sm_ent (g : G) (X : Ln S) (A : Set (OO S)) (e : S.E) : g • NE.ent X A e = NE.ent (g • X) (sA g A) (g • e) := rfl
theorem sm_lea (g : G) (X : Ln S) (A : Set (OO S)) (e : S.E) : g • NE.lea X A e = NE.lea (g • X) (sA g A) (g • e) := rfl
theorem sm_crs (g : G) (X : Ln S) (A B : Set (OO S)) : g • NE.crs X A B = NE.crs (g • X) (sA g A) (sA g B) := rfl
theorem sm_cor (g : G) (u v : OO S) (A B : Set (OO S)) : g • NE.cor u v A B = NE.cor (g • u) (g • v) (sA g A) (sA g B) := rfl
theorem sm_vold (g : G) (v : S.V) : g • NV.old v = NV.old (g • v) := rfl

def NE.inv : NE S → NE S
  | .old e => .old (S.inv e)
  | .ent X A e => .lea X A (S.inv e)
  | .lea X A e => .ent X A (S.inv e)
  | .crs X A B => .crs X B A
  | .cor u v A B => .cor v u B A

theorem NE.inv_inv (e : NE S) : e.inv.inv = e := by cases e <;> simp [NE.inv, S.inv_inv]
theorem NE.smul_inv (g : G) (e : NE S) : g • e.inv = (g • e).inv := by
  cases e <;> simp [NE.inv, sm_old, sm_ent, sm_lea, sm_crs, sm_cor, S.smul_inv]

/-- The vertex of an object. -/
def vt : OO S → Set (OO S) → NV S
  | .inl a, _ => .old (S.pt a)
  | .inr X, A => .circ X A

theorem vt_smul (g : G) (u : OO S) (A : Set (OO S)) : g • vt u A = vt (g • u) (sA g A) := by
  cases u with
  | inl a => exact congrArg NV.old (S.smul_pt g a)
  | inr X => rfl

def NE.src : NE S → NV S
  | .old e => .old (S.src e)
  | .ent _ _ e => .old (S.src (S.inv e))
  | .lea X A _ => .circ X A
  | .crs X A _ => .circ X A
  | .cor u _ A _ => vt u A

theorem NE.smul_src (g : G) (e : NE S) : (g • e).src = g • e.src := by
  cases e with
  | old e => exact congrArg NV.old (S.smul_src g e)
  | ent X A e =>
    show NV.old (S.src (S.inv (g • e))) = NV.old (g • S.src (S.inv e))
    rw [← S.smul_inv, S.smul_src]
  | lea X A e => rfl
  | crs X A B => rfl
  | cor u v A B => exact (vt_smul g u A).symm

/-- Crossing a line, for all objects. -/
def crO : OO S → Set (OO S) → Set (OO S) → NE S
  | .inl a, _, _ => .cor (.inl a) (.inl a) ∅ ∅
  | .inr X, A, B => .crs X A B

def lft (u : OO S) (A : Set (OO S)) (l : List S.E) : List (NE S) :=
  match u with
  | .inl _ => []
  | .inr X => l.head?.toList.map (NE.lea X A)
def rgt (u : OO S) (A : Set (OO S)) (l : List S.E) : List (NE S) :=
  match u with
  | .inl _ => []
  | .inr X => l.getLast?.toList.map (NE.ent X A)

/-- The list for a common part. -/
def mid (u v : OO S) (A B : Set (OO S)) (l : List S.E) : List (NE S) := lft u A l ++ l.map NE.old ++ rgt v B l

variable {N : ℕ} (Rt : Rot G (OO S) N)

open Classical in
/-- The joint path of two objects. -/
noncomputable def jt (u v : OO S) : List (NE S) :=
  if u = v then [] else if h : ∃ l, Mx u v l then mid u v (Rt.cp u v) (Rt.cp v u) h.choose else [.cor u v (Rt.cp u v) (Rt.cp v u)]

theorem jt_self (u : OO S) : jt Rt u u = [] := by unfold jt; rw [if_pos rfl]

theorem jt_mx (R : Rules S n) {u v : OO S} (huv : u ≠ v) {l : List S.E} (h : Mx u v l) :
    jt Rt u v = mid u v (Rt.cp u v) (Rt.cp v u) l := by
  have ex : ∃ l, Mx u v l := ⟨l, h⟩
  unfold jt; rw [if_neg huv, dif_pos ex, ex.choose_spec.uniq R huv h]

theorem jt_cor {u v : OO S} (huv : u ≠ v) (h : ¬ ∃ l, Mx u v l) : jt Rt u v = [.cor u v (Rt.cp u v) (Rt.cp v u)] := by
  unfold jt; rw [if_neg huv, dif_neg h]

theorem Mx.ne {u v : OO S} {l : List S.E} (h : Mx u v l) : l ≠ [] := by
  obtain ⟨B, h1, h2⟩ := h.1.2
  rintro rfl
  have := h1.len; have := h2.length_le; rw [List.length_nil] at this; omega

theorem lft_smul (g : G) (u : OO S) (A : Set (OO S)) (l : List S.E) :
    lft (g • u) (sA g A) (l.map (fun e => g • e)) = (lft u A l).map (fun e => g • e) := by
  cases u with
  | inl a => rfl
  | inr X =>
    show ((l.map _).head?.toList.map _) = _
    unfold lft; rw [List.head?_map]; cases l.head? <;> rfl

theorem rgt_smul (g : G) (u : OO S) (A : Set (OO S)) (l : List S.E) :
    rgt (g • u) (sA g A) (l.map (fun e => g • e)) = (rgt u A l).map (fun e => g • e) := by
  cases u with
  | inl a => rfl
  | inr X =>
    show ((l.map _).getLast?.toList.map _) = _
    unfold rgt; rw [List.getLast?_map]; cases l.getLast? <;> rfl

theorem mid_smul (g : G) (u v : OO S) (A B : Set (OO S)) (l : List S.E) :
    mid (g • u) (g • v) (sA g A) (sA g B) (l.map (fun e => g • e)) = (mid u v A B l).map (fun e => g • e) := by
  unfold mid; rw [lft_smul, rgt_smul, List.map_append, List.map_append, List.map_map, List.map_map]; rfl

theorem jt_smul (R : Rules S n) (g : G) (u v : OO S) : jt Rt (g • u) (g • v) = (jt Rt u v).map (fun e => g • e) := by
  by_cases huv : u = v
  · subst huv; rw [jt_self, jt_self]; rfl
  have huv' := ne_smul_iff huv g
  have c1 : Rt.cp (g • u) (g • v) = sA g (Rt.cp u v) := (Rt.cp_smul g (Ne.symm huv)).symm
  have c2 : Rt.cp (g • v) (g • u) = sA g (Rt.cp v u) := (Rt.cp_smul g huv).symm
  by_cases h : ∃ l, Mx u v l
  · obtain ⟨l, h⟩ := h
    rw [jt_mx Rt R huv h, jt_mx Rt R huv' (h.smul R huv g), c1, c2, mid_smul]
  · rw [jt_cor Rt huv h, jt_cor Rt huv', c1, c2]
    · rfl
    · rintro ⟨l, hl⟩
      have := hl.smul R huv' g⁻¹
      rw [inv_smul_smul, inv_smul_smul] at this; exact h ⟨_, this⟩

theorem lft_rl (u : OO S) (A : Set (OO S)) (l : List S.E) : ((rgt u A l).map NE.inv).reverse = lft u A (rl l) := by
  cases u with
  | inl a => rfl
  | inr X =>
    unfold rgt lft rl
    rw [List.head?_reverse, List.getLast?_map]; cases l.getLast? <;> rfl
theorem rgt_rl (u : OO S) (A : Set (OO S)) (l : List S.E) : ((lft u A l).map NE.inv).reverse = rgt u A (rl l) := by
  cases u with
  | inl a => rfl
  | inr X =>
    unfold rgt lft rl
    rw [List.getLast?_reverse, List.head?_map]; cases l.head? <;> rfl

theorem jt_rev (R : Rules S n) (u v : OO S) : jt Rt v u = ((jt Rt u v).map NE.inv).reverse := by
  by_cases huv : u = v
  · subst huv; rw [jt_self]; rfl
  by_cases h : ∃ l, Mx u v l
  · obtain ⟨l, h⟩ := h
    rw [jt_mx Rt R huv h, jt_mx Rt R (Ne.symm huv) (h.rl R huv)]
    unfold mid
    rw [List.map_append, List.map_append, List.reverse_append, List.reverse_append, lft_rl, rgt_rl, List.append_assoc]
    congr 2
    unfold rl; rw [List.map_reverse, List.map_map, List.map_map]; rfl
  · rw [jt_cor Rt huv h, jt_cor Rt (Ne.symm huv)]
    · rfl
    · rintro ⟨l, hl⟩; exact h ⟨_, hl.rl R (Ne.symm huv)⟩

theorem crO_smul (g : G) (X u v : OO S) (hu : u ≠ X) (hv : v ≠ X) :
    g • crO X (Rt.cp X u) (Rt.cp X v) = crO (g • X) (Rt.cp (g • X) (g • u)) (Rt.cp (g • X) (g • v)) := by
  cases X with
  | inl a => show NE.cor _ _ _ _ = NE.cor _ _ _ _; unfold sA; simp
  | inr X =>
    have c1 := Rt.cp_smul g hu
    have c2 := Rt.cp_smul g hv
    rw [← c1, ← c2]; rfl

theorem crO_inv (X : OO S) (A B : Set (OO S)) : (crO X A B).inv = crO X B A := by cases X <;> rfl

/-! Walks -/
theorem Walk.app {E V : Type} {src : E → V} {inv : E → E} {u v w : V} {l l' : List E} (h : Walk src inv u l v) (h' : Walk src inv v l' w) :
    Walk src inv u (l ++ l') w := by
  induction l generalizing u with
  | nil => cases (h : u = v); exact h'
  | cons e l ih => exact ⟨h.1, ih h.2⟩

/-- A common part that starts at a point starts there. -/
theorem Mx.start_pt (R : Rules S n) {a : G} {v : OO S} (_hv : (Sum.inl a : OO S) ≠ v) {l : List S.E} (h : Mx (.inl a) v l) (η : Bool) :
    Pl (T (.pt a) (en v η)) l 0 := by
  obtain ⟨c, hc⟩ := h.1.1 true true
  have hl : 0 < l.length := List.length_pos_iff.mpr h.ne
  obtain ⟨e, he⟩ := hc.val (q := c) le_rfl (by omega)
  have ad : ∀ η, Adm (S := S) (.pt a) (en v η) := fun η => trivial
  obtain ⟨B, hB, U, V, rfl⟩ := h.1.2
  have pos : ∀ q, 0 ≤ q → q ≤ c → ∃ e, T (.pt a) (en v true) q = some e := by
    intro q h1 h2
    obtain ⟨K, hK⟩ := T_apx R (u := .pt a) trivial (en_ok v true) (ad true) 0 c
    have hK := hK K le_rfl K le_rfl
    have h0 : 0 ≤ c := by
      by_contra h0
      have h4 : (none : Option S.E) = some e := (T_pt_neg R a (en_ok v true) (by omega)).symm.trans he
      cases h4
    have he : T (.pt a) (en v true) c = some e := he
    rw [← hK c h0 le_rfl] at he
    have b := gz_lt _ he
    rw [← hK q h1 h2]; simp only [off, add_zero] at b ⊢; exact gz_isSome _ h1 (by omega)
  -- the same place on both paths
  have same : ∀ η, Pl (T (.pt a) (en v η)) (U ++ B ++ V) c ∧ ∀ q < c + 1, T (.pt a) (en v η) q = T (.pt a) (en v true) q := by
    intro η
    obtain ⟨d, hd⟩ := h.1.1 true η
    have s := blk_start R (u := .pt a) trivial (en_ok v true) (en_ok v η) (ad _) (ad _) hB (Pl.app.mp (Pl.app.mp hc).1).2 (Pl.app.mp (Pl.app.mp hd).1).2
    have : d = c := by omega
    subst this
    have := hB.len
    exact ⟨hd, fun q hq => s.2 q (by omega)⟩
  have h0 : c = 0 := by
    by_contra hne
    have hc0 : 0 ≤ c := by
      by_contra h0
      have h4 : (none : Option S.E) = some e := (T_pt_neg R a (en_ok v true) (by omega)).symm.trans he
      cases h4
    obtain ⟨e', he'⟩ := pos (c - 1) (by omega) (by omega)
    refine h.2.1 e' ⟨fun ε η => ⟨c - 1, Pl.cons.mpr ⟨?_, ?_⟩⟩, h.1.2.mono (List.suffix_cons _ _).isInfix⟩
    · exact ((same η).2 _ (by omega)).trans he'
    · rw [sub_add_cancel]; exact (same η).1
  subst h0
  exact (same η).1

theorem first_src (R : Rules S n) {a : G} {v : Obj S} (hv : v.ok) {e : S.E} (h : T (.pt a) v 0 = some e) : S.src e = S.pt a := by
  obtain ⟨K, hK⟩ := T_apx R (u := .pt a) trivial hv trivial 0 0
  rw [← hK K le_rfl K le_rfl 0 le_rfl le_rfl] at h
  change gz (S.path a (ap v K)) (0 + 0) = some e at h
  rw [add_zero, gz_nn _ le_rfl] at h
  have w := S.walk a (ap v K)
  cases hl : S.path a (ap v K) with
  | nil => rw [hl] at h; simp at h
  | cons e' l =>
    rw [hl] at h w
    simp only [Int.toNat_zero, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact w.1

/-- A list on a path is a walk. -/
theorem walk_of (R : Rules S n) {u v : Obj S} (hu : u.ok) (hv : v.ok) (a : Adm u v) : ∀ (l : List S.E) (e : S.E) (c : ℤ), Pl (T u v) (e :: l) c →
    ∃ e', (e :: l).getLast? = some e' ∧ Walk S.src S.inv (S.src e) (e :: l) (S.src (S.inv e')) := by
  intro l
  induction l with
  | nil => exact fun e c _ => ⟨e, rfl, rfl, rfl⟩
  | cons e₁ l ih =>
    intro e c h
    obtain ⟨h1, h2⟩ := Pl.cons.mp h
    obtain ⟨e', h3, h4⟩ := ih e₁ (c + 1) h2
    refine ⟨e', by rw [List.getLast?_cons_cons]; exact h3, rfl, ?_⟩
    rw [← T_step R hu hv a h1 (Pl.cons.mp h2).1]; exact h4

theorem walk_old {u v : S.V} {l : List S.E} (h : Walk S.src S.inv u l v) : Walk NE.src NE.inv (.old u) (l.map NE.old) (.old v) := by
  induction l generalizing u with
  | nil => exact congrArg _ h
  | cons e l ih => exact ⟨congrArg _ h.1, ih h.2⟩

theorem jt_walk (R : Rules S n) {u v : OO S} (huv : u ≠ v) :
    Walk NE.src NE.inv (vt u (Rt.cp u v)) (jt Rt u v) (vt v (Rt.cp v u)) := by
  by_cases h : ∃ l, Mx u v l
  · obtain ⟨l, h⟩ := h
    rw [jt_mx Rt R huv h]
    obtain ⟨c, hc⟩ := h.1.1 true true
    cases hl : l with
    | nil => exact absurd hl h.ne
    | cons e l' =>
      rw [hl] at hc
      obtain ⟨e', h1, h2⟩ := walk_of R (en_ok u true) (en_ok v true) (adm_en huv _ _) l' e c hc
      have w1 : Walk NE.src NE.inv (vt u (Rt.cp u v)) (lft u (Rt.cp u v) (e :: l')) (.old (S.src e)) := by
        cases u with
        | inl a =>
          have := h.start_pt R huv true
          rw [hl] at this
          exact congrArg NV.old (first_src R (en_ok v true) (Pl.cons.mp this).1).symm
        | inr X => exact ⟨rfl, by show NV.old _ = NV.old _; rw [S.inv_inv]⟩
      have w2 : Walk NE.src NE.inv (.old (S.src (S.inv e'))) (rgt v (Rt.cp v u) (e :: l')) (vt v (Rt.cp v u)) := by
        cases v with
        | inl b =>
          have h3 := (h.rl R huv).start_pt R (Ne.symm huv) true
          rw [hl] at h3
          have h4 : (rl (e :: l')).head? = some (S.inv e') := by
            unfold rl; rw [List.head?_reverse, List.getLast?_map, h1]; rfl
          cases h5 : rl (e :: l') with
          | nil => rw [h5] at h4; cases h4
          | cons e₁ l₁ =>
            rw [h5] at h3 h4
            simp only [List.head?_cons, Option.some.injEq] at h4
            subst h4
            exact congrArg NV.old (first_src R (en_ok u true) (Pl.cons.mp h3).1)
        | inr X =>
          show Walk _ _ _ ((e :: l').getLast?.toList.map _) _
          rw [h1]; exact ⟨rfl, rfl⟩
      exact (w1.app (walk_old h2)).app w2
  · rw [jt_cor Rt huv h]; exact ⟨rfl, rfl⟩

end EB
