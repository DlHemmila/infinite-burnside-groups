import InfiniteBurnside.Even.Seg
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Action.Pi

/-! Path systems, lines, and the two rules. -/
namespace EB

/-- An edge path from `u` to `v`. -/
def Walk {E V : Type} (src : E → V) (inv : E → E) : V → List E → V → Prop
  | u, [], v => u = v
  | u, e :: l, v => src e = u ∧ Walk src inv (src (inv e)) l v

structure PathSys (G : Type) [Group G] where
  E : Type
  V : Type
  aE : MulAction G E
  aV : MulAction G V
  inv : E → E
  inv_inv : ∀ e, inv (inv e) = e
  smul_inv : ∀ (g : G) (e : E), g • inv e = inv (g • e)
  src : E → V
  smul_src : ∀ (g : G) (e : E), src (g • e) = g • src e
  pt : G → V
  smul_pt : ∀ g a : G, g • pt a = pt (g * a)
  path : G → G → List E
  walk : ∀ a b, Walk src inv (pt a) (path a b) (pt b)
  smul_path : ∀ g a b : G, path (g * a) (g * b) = (path a b).map (fun e => g • e)
  rev_path : ∀ a b, path b a = ((path a b).map inv).reverse
  path_self : ∀ a, path a a = []
  path_ne : ∀ a b, path a b = [] → a = b
  stab : ∀ v : V, Finite (MulAction.stabilizer G v)

attribute [instance] PathSys.aE PathSys.aV

variable {G : Type} [Group G] {S : PathSys G}

/-- A line: a two-sided path, periodic under some group element, whose finite pieces occur on paths. -/
structure Lin (S : PathSys G) (f : ℤ → S.E) : Prop where
  shift : ∃ s : ℕ, 0 < s ∧ ∃ g : G, ∀ i, g • f i = f (i + s)
  occ : ∀ (c : ℤ) (m : ℕ), ∃ a b, seg f c m <:+: S.path a b

/-- Length of a lap. -/
noncomputable def per (f : ℤ → S.E) : ℕ := sInf {s : ℕ | 0 < s ∧ ∃ g : G, ∀ i, g • f i = f (i + s)}

open Classical in
/-- An element that shifts the line by one lap. -/
noncomputable def sh (f : ℤ → S.E) : G :=
  if h : ∃ g : G, ∀ i, g • f i = f (i + (per f : ℕ)) then h.choose else 1

theorem Lin.per_mem {f : ℤ → S.E} (h : Lin S f) : 0 < per f ∧ ∃ g : G, ∀ i, g • f i = f (i + (per f : ℕ)) :=
  Nat.sInf_mem (s := {s : ℕ | 0 < s ∧ ∃ g : G, ∀ i, g • f i = f (i + s)}) h.shift

theorem Lin.pos {f : ℤ → S.E} (h : Lin S f) : 0 < per f := h.per_mem.1

theorem Lin.sh_spec {f : ℤ → S.E} (h : Lin S f) (i : ℤ) : sh f • f i = f (i + (per f : ℕ)) := by
  unfold sh; rw [dif_pos h.per_mem.2]; exact h.per_mem.2.choose_spec i

theorem per_le {f : ℤ → S.E} {s : ℕ} (hs : 0 < s) {g : G} (hg : ∀ i, g • f i = f (i + s)) : per f ≤ s :=
  Nat.sInf_le ⟨hs, g, hg⟩

theorem shift_pow {f : ℤ → S.E} {g : G} {s : ℤ} (hg : ∀ i, g • f i = f (i + s)) (k : ℕ) (i : ℤ) :
    g ^ k • f i = f (i + k * s) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, hg, ih]; congr 1; push_cast; ring

theorem shift_inv {f : ℤ → S.E} {g : G} {s : ℤ} (hg : ∀ i, g • f i = f (i + s)) (i : ℤ) :
    g⁻¹ • f i = f (i - s) := by
  rw [inv_smul_eq_iff, hg]; congr 1; ring

theorem shift_zpow {f : ℤ → S.E} {g : G} {s : ℤ} (hg : ∀ i, g • f i = f (i + s)) (k : ℤ) (i : ℤ) :
    g ^ k • f i = f (i + k * s) := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using shift_pow hg n i
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    have := shift_pow (f := f) (g := g⁻¹) (s := -s) (fun i => by rw [shift_inv hg]; congr 1) n i
    rw [this]; congr 1; ring

theorem Lin.sh_zpow {f : ℤ → S.E} (h : Lin S f) (k i : ℤ) : sh f ^ k • f i = f (i + k * (per f : ℕ)) :=
  shift_zpow h.sh_spec k i

/-! Changing the parametrization. -/
def shf (f : ℤ → S.E) (c : ℤ) : ℤ → S.E := fun i => f (i + c)
def rvl (f : ℤ → S.E) : ℤ → S.E := fun i => S.inv (f (-1 - i))

@[simp] theorem shf_apply (f : ℤ → S.E) (c i : ℤ) : shf f c i = f (i + c) := rfl
@[simp] theorem rvl_apply (f : ℤ → S.E) (i : ℤ) : rvl f i = S.inv (f (-1 - i)) := rfl
@[simp] theorem rvl_rvl (f : ℤ → S.E) : rvl (rvl f) = f := by
  funext i; simp only [rvl_apply, S.inv_inv]; congr 1; ring

theorem per_shf (f : ℤ → S.E) (c : ℤ) : per (shf f c) = per f := by
  unfold per; congr 1; ext s; constructor
  · rintro ⟨hs, g, hg⟩
    refine ⟨hs, g, fun i => ?_⟩
    have := hg (i - c); simp only [shf_apply] at this
    rw [show i - c + c = i by ring] at this; rw [this]; congr 1; ring
  · rintro ⟨hs, g, hg⟩
    refine ⟨hs, g, fun i => ?_⟩
    simp only [shf_apply]; rw [hg]; congr 1; ring

theorem per_rvl (f : ℤ → S.E) : per (rvl f) = per f := by
  unfold per; congr 1; ext s; constructor
  · rintro ⟨hs, g, hg⟩
    refine ⟨hs, g⁻¹, fun i => ?_⟩
    have := hg (-1 - i - s); simp only [rvl_apply, S.smul_inv] at this
    have h2 := congrArg S.inv this; rw [S.inv_inv, S.inv_inv] at h2
    rw [inv_smul_eq_iff]
    rw [show -1 - (-1 - i - (s : ℤ)) = i + s by ring, show -1 - (-1 - i - (s : ℤ) + s) = i by ring] at h2
    exact h2.symm
  · rintro ⟨hs, g, hg⟩
    refine ⟨hs, g⁻¹, fun i => ?_⟩
    simp only [rvl_apply, S.smul_inv]; congr 1
    rw [inv_smul_eq_iff, hg]; congr 1; ring

theorem per_smul (g : G) (f : ℤ → S.E) : per (g • f) = per f := by
  unfold per; congr 1; ext s; constructor
  · rintro ⟨hs, u, hu⟩
    refine ⟨hs, g⁻¹ * u * g, fun i => ?_⟩
    have := hu i; simp only [Pi.smul_apply] at this
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  · rintro ⟨hs, u, hu⟩
    refine ⟨hs, g * u * g⁻¹, fun i => ?_⟩
    simp only [Pi.smul_apply]; rw [mul_smul, mul_smul, inv_smul_smul, hu]

theorem Lin.shf {f : ℤ → S.E} (h : Lin S f) (c : ℤ) : Lin S (shf f c) where
  shift := by
    obtain ⟨s, hs, g, hg⟩ := h.shift
    exact ⟨s, hs, g, fun i => by simp only [shf_apply]; rw [hg]; congr 1; ring⟩
  occ := fun d m => by
    obtain ⟨a, b, hab⟩ := h.occ (d + c) m
    refine ⟨a, b, ?_⟩
    have : seg (EB.shf f c) d m = seg f (d + c) m := by
      unfold seg; apply List.map_congr_left; intro k _; simp only [shf_apply]; congr 1; ring
    rwa [this]

theorem seg_rvl (f : ℤ → S.E) (c : ℤ) (m : ℕ) :
    seg (rvl f) c m = ((seg f (-c - m) m).map S.inv).reverse := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < m
  · rw [seg_get _ _ _ _ hk, List.getElem?_reverse (by simpa using hk)]
    simp only [List.length_map, length_seg, List.getElem?_map]
    rw [seg_get _ _ _ _ (by omega)]
    simp only [rvl_apply, Option.map_some, Option.some.injEq]; congr 2
    push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + k ≤ m by omega)]; ring
  · rw [seg_get_none _ _ _ _ (by omega), List.getElem?_eq_none (by simp; omega)]

theorem Lin.rvl {f : ℤ → S.E} (h : Lin S f) : Lin S (rvl f) where
  shift := ⟨per f, h.pos, by
    have h2 : per (EB.rvl f) = per f := per_rvl f
    refine ⟨(sh f)⁻¹, fun i => ?_⟩
    simp only [rvl_apply, S.smul_inv]; congr 1
    rw [inv_smul_eq_iff, h.sh_spec]; congr 1; ring⟩
  occ := fun c m => by
    obtain ⟨a, b, U, V, hab⟩ := h.occ (-c - m) m
    refine ⟨b, a, ((V.map S.inv).reverse), ((U.map S.inv).reverse), ?_⟩
    rw [S.rev_path a b, ← hab, seg_rvl]; simp

theorem Lin.smul {f : ℤ → S.E} (h : Lin S f) (g : G) : Lin S (g • f) where
  shift := by
    obtain ⟨s, hs, u, hu⟩ := h.shift
    exact ⟨s, hs, g * u * g⁻¹, fun i => by
      simp only [Pi.smul_apply]; rw [mul_smul, mul_smul, inv_smul_smul, hu]⟩
  occ := fun c m => by
    obtain ⟨a, b, U, V, hab⟩ := h.occ c m
    refine ⟨g * a, g * b, U.map (fun e => g • e), V.map (fun e => g • e), ?_⟩
    rw [S.smul_path, ← hab]; simp [seg]

/-- An arc: at least 7 laps of a line. Two paths can be spliced along an arc. -/
def Blk (S : PathSys G) (B : List S.E) : Prop :=
  ∃ (f : ℤ → S.E) (c : ℤ) (m : ℕ), Lin S f ∧ B = seg f c m ∧ 7 * per f ≤ m

/-- The rules. `six` and `pow` are the two facts about stabilizers of lines. -/
structure Rules (S : PathSys G) (n : ℕ) : Prop where
  exch : ∀ {a b a' b' : G} {U V U' V' B : List S.E}, Blk S B → S.path a b = U ++ B ++ V →
    S.path a' b' = U' ++ B ++ V' → S.path a b' = U ++ B ++ V'
  /-- The fork rule along 15 laps. The gap is `[i+j, i+l)`. It has at least 4 laps, and at least 8 together with what lies
  before it, and with what lies behind it, in the block. -/
  cut : ∀ {a b : G} (z : G) {f : ℤ → S.E}, Lin S f → ∀ {c : ℤ} {m i j l : ℕ},
    15 * per f ≤ m → At (S.path a b) i f c m → (j + 4 * per f ≤ l ∧ 8 * per f ≤ l ∧ j + 8 * per f ≤ m ∧ l ≤ m) →
    (S.path a b).take (i+j) <+: S.path a z ∨
    (S.path a b).drop (i+l) <:+ S.path z b
  six : ∀ {f : ℤ → S.E}, Lin S f → ∀ (w : G) (c : ℤ),
    (∀ i, c ≤ i → i < c + 6 * per f → w • f i = f i) → ∀ i, w • f i = f i
  pow : ∀ {f : ℤ → S.E}, Lin S f → ∀ (u : G) (j : ℤ), (∀ i, u • f i = f (i + j * per f)) →
    u ^ n = sh f ^ (j * n)

end EB
