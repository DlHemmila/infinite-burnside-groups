import InfiniteBurnside.Even.Anchor
/-! A long visible run gives a large rotation distance, independent of
the choice of representative, orientation and origins. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

theorem wide {X : Ln S} {a b : OO S} {u v : Obj S} {f : ℤ → S.E}
    (hf : Cur S f) (link : SL (rp X) f)
    (ku : u.ck) (kv : v.ck) (adm : Adm u v)
    (ou : Off (rp X) u) (ov : Off (rp X) v)
    (eu : vv (rp X) u = vv (rp X) (toO a)) (ev : vv (rp X) v = vv (rp X) (toO b))
    {x : ℤ} (h : On (T u v) f x (x + 129 * per f)) :
    154 < (rot R hn).d (.inr X) a b := by
  have hu := ku.ok
  have hv := kv.ok
  have tr {z : Obj S} (off : Off (rp X) z) : Off f z := by
    obtain ⟨k,rfl|rfl⟩ := link
    · exact off.shf k
    · exact off.rvl.shf k
  have lu := tr ou
  have lv := tr ov
  have sep : 384 * (per f : ℤ) ≤ vv f v - vv f u := by
    have p := hf.1.pos
    have x1 := vv_near R hf ku lu
    have x2 := vv_near R hf kv lv
    have a1 := LR R hf.1 hu lu
    have a2 := LR R hf.1 hv lv
    have z := run_sub R hf.1 hu hv adm lu lv (x := x) (y := x+129*per f) (c := 0)
      (by omega) (fun q l r => by rw [add_zero]; exact h q l r)
    omega
  by_contra bad
  let k := (origins S).choose X
  change ¬ 154 < (rd (vv (rp X) (toO a) - k) (per (rp X)) -
    rd (vv (rp X) (toO b) - k) (per (rp X))).natAbs at bad
  rw [← eu,← ev] at bad
  have hX := rp_cur X
  have r := hX.1.pos
  have lo := rd_far (a := vv (rp X) u - k) (b := vv (rp X) v - k) (k := -154) r (by omega)
  have hi := rd_far (a := vv (rp X) v - k) (b := vv (rp X) u - k) (k := -154) r (by omega)
  obtain ⟨m,e|e⟩ := link
  · rw [e,per_shf,vv_shf R hX kv ov,vv_shf R hX ku ou] at sep
    omega
  · rw [e,per_shf,per_rvl,vv_shf R hX.rvl kv ov.rvl,vv_shf R hX.rvl ku ou.rvl,
        vv_rvl R hX kv ov,vv_rvl R hX ku ou] at sep
    omega

/-- A positive translation cannot preserve a current line, even by
reflection, if its power survives. -/
theorem no_fixed_current {g : G} (live : (g : QQ R hn)^n ≠ 1)
    {Y : ℤ → S.E} (hY : Lin S Y) {s : ℤ} (pos : 0 < s)
    (move : ∀ i, g • Y i = Y (i+s)) (X : Ln S) : g • X ≠ X := by
  intro eq
  have e := rp_smul g X
  rw [eq] at e
  obtain ⟨k,h|h⟩ := e
  · apply live
    apply current_killed R hn (rp_cur X) (s := -k)
    intro i
    have a := congrFun h (i + -k)
    simp only [shf_apply,Pi.smul_apply,neg_add_cancel_right] at a
    exact a.symm
  · have turn (i : ℤ) : g • rp X i = S.inv (rp X (-1 - (i+k))) := by
      have a := congrFun h (-1 - (i+k))
      simp only [shf_apply,rvl_apply,Pi.smul_apply] at a
      rw [show -1 - (-1 - (i+k) + k) = i by omega] at a
      rw [a,S.inv_inv]
    have pow : (g^2)^n = 1 := by
      rw [R.pow (rp_cur X).1 _ 0,zero_mul,zpow_zero]
      intro i
      rw [pow_two,mul_smul,turn,S.smul_inv,turn,S.inv_inv]
      congr 1; ring
    have e0 := R.noshift hY (x := 0) (c := (n:ℤ) * (↑(2:ℕ) * s)) (by
      intro q _ _
      rw [← shift_pow (shift_pow move 2) n,pow,one_smul])
    have hpos : 0 < (n:ℤ) * (↑(2:ℕ) * s) := by
      have : 0 < n := by omega
      positivity
    omega
end EB
