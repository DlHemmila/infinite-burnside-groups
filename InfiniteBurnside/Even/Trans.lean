import InfiniteBurnside.Even.Window

/-! Readings are natural: they move with the group and with the origin of the line. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}

/-- Move a line by `g` and its origin by `c`. -/
def mv (g : G) (c : ℤ) (f : ℤ → S.E) : ℤ → S.E := g • shf f c
/-- The same for a path. -/
def mt (g : G) (c : ℤ) (t : ℤ → Option S.E) : ℤ → Option S.E := fun q => (t (q + c)).map (fun e => g • e)

theorem mv_apply (g : G) (c : ℤ) (f : ℤ → S.E) (q : ℤ) : mv g c f q = g • f (q + c) := rfl
theorem mv_inv (g : G) (c : ℤ) (f : ℤ → S.E) : mv g⁻¹ (-c) (mv g c f) = f := by
  funext q; simp only [mv_apply, inv_smul_smul]; congr 1; ring
theorem mt_some (g : G) (c : ℤ) (t : ℤ → Option S.E) (f : ℤ → S.E) (q : ℤ) :
    mt g c t q = some (mv g c f q) ↔ t (q + c) = some (f (q + c)) := by
  simp only [mt, mv_apply]
  constructor
  · intro h
    cases h1 : t (q + c) with
    | none => rw [h1] at h; cases h
    | some e => rw [h1, Option.map_some] at h; rw [smul_left_cancel g (Option.some.inj h)]
  · intro h; rw [h]; rfl

theorem per_mv (g : G) (c : ℤ) (f : ℤ → S.E) : per (mv g c f) = per f := by unfold mv; rw [per_smul, per_shf]
theorem Cur.mv {f : ℤ → S.E} (h : Cur S f) (g : G) (c : ℤ) : Cur S (mv g c f) := (h.shf c).smul g
theorem rvl_mv (g : G) (c : ℤ) (f : ℤ → S.E) : rvl (mv g c f) = mv g (-c) (rvl f) := by
  unfold mv; rw [rvl_smul, rvl_shf]

theorem pth_mv (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Cur S X) (hz : z.ok) (o : Off X z) (g : G) (c : ℤ) :
    pth (mv g c X) (sm g z) = mt g c (pth X z) := by
  funext q
  unfold pth; rw [rvl_mv]
  have a2 : Adm (.nd (shf (rvl X) (-c))) z := by
    cases z with
    | pt a => trivial
    | nd f =>
      rintro ⟨k, hk⟩
      refine o.2 ⟨k + c, fun q => ?_⟩
      have := hk (q + c); simp only [shf_apply] at this
      rw [show q + c + -c = q by ring] at this; rw [this]; congr 1; ring
  have := T_smul R (u := .nd (shf (rvl X) (-c))) (v := z) (hX.1.rvl.shf _) hz a2 g q
  rw [T_shL R hX.1.rvl hz o.2] at this
  simp only [mt]; rw [show q + c = q - -c by ring]; exact this

theorem Lvs_mv (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Cur S X) (hz : z.ok) (o : Off X z) (g : G) (c : ℤ) {L : ℤ}
    (h : Lvs X z L) : Lvs (mv g c X) (sm g z) (L - c) := by
  unfold Lvs; rw [pth_mv R hX hz o g c]
  refine ⟨fun q hq => (mt_some g c _ X q).mpr (h.1 _ (by omega)), fun hc => h.2 ?_⟩
  have := (mt_some g c _ X _).mp hc
  rwa [sub_add_cancel] at this

theorem Lv_mv (R : Rules S n) {X : ℤ → S.E} {z : Obj S} (hX : Cur S X) (hz : z.ok) (o : Off X z) (g : G) (c : ℤ) :
    Lv (mv g c X) (sm g z) = Lv X z - c := (Lvs_mv R hX hz o g c (Lv_spec R hX.1 hz o)).eq

theorem adm_shf {u : Obj S} {f : ℤ → S.E} (h : Adm u (.nd f)) (c : ℤ) : Adm u (.nd (shf f c)) := by
  cases u with
  | pt a => trivial
  | nd g =>
    rintro ⟨k, hk⟩
    exact h ⟨k + c, fun q => by rw [hk]; simp only [shf_apply]; congr 1; ring⟩

open Classical in
/-- The place where the paths to the two ends of `U` separate. -/
noncomputable def bf (u : Obj S) (U : ℤ → S.E) : ℤ :=
  if h : ∃ b, Dif (T u (.nd U)) (T u (.nd (rvl U))) b then h.choose else 0

theorem bf_spec (R : Rules S n) {u : Obj S} {U : ℤ → S.E} (hu : u.ok) (hU : Lin S U) (o : Off U u) :
    Dif (T u (.nd U)) (T u (.nd (rvl U))) (bf u U) := by
  have := bf_exists R hu hU o
  unfold bf; rw [dif_pos this]; exact this.choose_spec

theorem bf_rvl (R : Rules S n) {u : Obj S} {U : ℤ → S.E} (hu : u.ok) (hU : Lin S U) (o : Off U u) :
    bf u (rvl U) = bf u U := by
  have h1 := bf_spec R hu hU o
  have h2 := bf_spec R hu hU.rvl o.rvl
  rw [rvl_rvl] at h2; exact h2.uniq h1.symm

end EB
