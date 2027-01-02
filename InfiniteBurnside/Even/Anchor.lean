import InfiniteBurnside.Even.Recur
/-! One common ordinary interval in all the paths through a pivot.
The origin of the interval depends on the lower rounded reading only. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {a b g : G} {X : Ln S}

noncomputable def peg (X : Ln S) (z : ℤ) : ℤ :=
  ((origins S).choose X + per (rp X) * z + 80 * per (rp X)) / 4

theorem aligned (X : Ln S) {z t : ℤ} (gap : 239 < t-z)
    (ea : (rot R hn).p (.inr X) (.inl a) = z)
    (eb : (rot R hn).p (.inr X) (.inl b) = t) :
    seg (rp X) (peg X z) (15*per (rp X)) <:+: S.path a b := by
  have hf := rp_cur X
  have hp := hf.1.pos
  have oa : Off (rp X) (.pt a) := ⟨trivial,trivial⟩
  have ob : Off (rp X) (.pt b) := ⟨trivial,trivial⟩
  have v1 := vv_near R hf (z := .pt a) trivial oa
  have v2 := vv_near R hf (z := .pt b) trivial ob
  have l1 := LR R hf.1 (z := .pt a) trivial oa
  have l2 := LR R hf.1 (z := .pt b) trivial ob
  have r1 := rn_near (2 * (vv (rp X) (.pt a) - (origins S).choose X)) hp
  have r2 := rn_near (2 * (vv (rp X) (.pt b) - (origins S).choose X)) hp
  change rq (vv (rp X) (.pt a) - (origins S).choose X) (per (rp X)) = z at ea
  change rq (vv (rp X) (.pt b) - (origins S).choose X) (per (rp X)) = t at eb
  change (2 * (_ * rq _ _) - _).natAbs ≤ _ at r1 r2
  rw [ea] at r1
  rw [eb] at r2
  have sep := mul_le_mul_of_nonneg_left (by omega : (240 : ℤ) ≤ t-z) (by omega : (0 : ℤ) ≤ per (rp X))
  rw [mul_sub,mul_comm _ (240 : ℤ)] at sep
  have left : Rv (rp X) (.pt a) ≤ peg X z := by unfold peg; omega
  have right : peg X z + 15*per (rp X) ≤ Lv (rp X) (.pt b) := by unfold peg; omega
  obtain ⟨c,onF,_⟩ := run_of R (u := .pt a) (v := .pt b) hf.1 trivial trivial trivial oa ob (by omega)
  apply pl_infix (c := peg X z - c)
  · intro e; have := congrArg List.length e; rw [length_seg,List.length_nil] at this; omega
  intro i hi
  rw [length_seg] at hi
  rw [seg_get _ _ _ _ hi, onF _ (by omega) (by omega)]
  congr 2; omega

theorem anchor_moves (R : Rules S n) (ne : g • (Sum.inr X : OO S) ≠ Sum.inr X) (c : ℤ) :
    seg (rp X) c (15*per (rp X)) ≠ (seg (rp X) c (15*per (rp X))).map (fun e => g • e) := by
  intro h
  have hf := rp_cur X
  have e : rp X = g • rp X := by
    apply cur_eq R hf (hf.smul g) (a := c) (b := c + 15 * per (rp X)) _ (.inl le_rfl)
    intro q q1 q2
    have w := congrArg (fun l => l[(q-c).toNat]?) h
    dsimp only at w
    rw [List.getElem?_map,seg_get _ _ _ _ (by omega),show c+↑(q-c).toNat = q by omega] at w
    exact Option.some.inj w
  have k : g • X = X := by
    rw [← mkL_rp X,smul_mkL]
    apply (mkL_eq _ _).mpr
    rw [← e]
    exact SL.refl _
  exact ne (congrArg Sum.inr k)

/-- Project the literal repetitions. -/
theorem direct_cycle {D B : List S.E} (len : 0 < D.length) (hB : Blk S B)
    (cc : ∀ i : ℕ, (rot R hn).Cln (.inl a) (.inl (g^i*b)))
    (hit : ∀ i : ℕ, B <:+: S.path a (g^i*b))
    (cy : ∀ i : ℕ, Tiling.laps g D i <:+: S.path a (g^i*b)) :
    Translates (newS R hn) (g : QQ R hn) := by
  let mapE := fun e : S.E => Orb.mk (KD R hn) (NE.old e)
  have rep (k : ℕ) : Tiling.laps (S := newS R hn) (g : QQ R hn) (D.map mapE) k =
      (Tiling.laps g D k).map mapE := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Tiling.laps,ih,Tiling.laps,List.map_append,List.map_map,List.map_map]
      rfl
  apply Tiling.from_laps (l := D.map mapE) (by simpa using len)
  intro i
  refine ⟨a,(g^i*b : G),?_⟩
  rw [rep,clear_map R hn (cc i) hB (hit i),List.map_map]
  exact (cy i).map mapE

theorem forward_axis (red : (rot R hn).Strict g) (X : Ln S)
    (gap : 239 < (rot R hn).p (.inr X) (g • Sum.inr X) - (rot R hn).p (.inr X) (g⁻¹ • Sum.inr X)) :
    Translates (newS R hn) (g : QQ R hn) := by
  have hx : (rot R hn).L (.inr X) := ⟨X,rfl⟩
  have big : 239 < (rot R hn).turn g (.inr X) := by unfold Rot.turn Rot.d; omega
  have ne := (rot R hn).forward_ne big
  have back : 239 < (rot R hn).turn g⁻¹ (.inr X) := by rw [Rot.turn_inv]; exact big
  obtain ⟨a,ta,pa⟩ := clear_front R hn (red.inv _) hx back
  obtain ⟨b,tb,pb⟩ := clear_front R hn red hx big
  have pb' (i : ℕ) : (rot R hn).Ahead g (.inr X) (.inl (g^i*b)) ∧
      (rot R hn).Cln (.inr X) (.inl (g^i*b)) := by
    induction i with
    | zero => rw [pow_zero,one_mul]; exact ⟨pb,tb⟩
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (rot R hn).push_clear red hx big ih.1 ih.2
  have cc (i : ℕ) : (rot R hn).Cln (.inl a) (.inl (g^i*b)) := by
    obtain ⟨p,t⟩ := pb' i
    have e : (rot R hn).d (.inr X) (.inl a) (.inl (g^i*b)) = (rot R hn).turn g (.inr X) := by
      unfold Rot.d; rw [pa.2,p.2]; rfl
    exact (rot R hn).join_clear hx pa.1 p.1 (by rwa [e]) (by rw [e];exact red _ hx ne) (ta.rev _) t
  have past := ((rot R hn).push_clear (red.inv _) hx back pa ta).1
  have prev := aligned R hn (a := g⁻¹*a) (b := b) X gap past.2 pb.2
  have hit := fun i => aligned R hn (a := a) (b := g^i*b) X gap pa.2 (pb' i).1.2
  have mark := seg_blk (rp_cur X).1 (peg X ((rot R hn).p (.inr X) (g⁻¹ • Sum.inr X))) (show 7 * per (rp X) ≤ 15 * per (rp X) by omega)
  obtain ⟨D,len,cy⟩ := anchor_recur R mark (anchor_moves R ne _) prev hit
  exact direct_cycle R hn len mark cc hit cy

end EB
