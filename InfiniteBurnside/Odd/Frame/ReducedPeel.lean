import InfiniteBurnside.Odd.Frame.TwoLaws.Unique

set_option autoImplicit false
namespace Sharp.Rot
variable {α : Type} {P : Proj α} {R : Rot P} {a b u v z X Y : α} {k : Int}

/-- Transport shortness by a turn, even when the target is a line. -/
theorem tight_transport (R : Rot P) (l : P.line X) (nu : ¬ P.line u)
    (s : P.Tight u z) (k : Int) : P.Tight (R.rot X k u) (R.rot X k z) := by
  intro Y y ne
  let Z := R.rot X (-k) Y
  have e : R.rot X k Z = Y := R.back l Y
  have v : P.line Z := (R.line_iff _ _ _ l).mpr y
  have nz : Z ≠ z := fun f => ne (e.symm.trans (congrArg (R.rot X k) f))
  rw [← e, R.d_equi l v (P.line_ne nu v) nz.symm]
  exact s Z v nz

/-- Peel off the letters of a reduced word from the left. The terminal
point is short from b. Each new pivot is short from the point it turns. -/
inductive Peeling (R : Rot P) (b : α) : α → α → Prop where
  | done {u} : ¬ P.line u → P.Tight u b → Peeling R b u u
  | turn {u z} (X : α) (k : Int) : ¬ P.line u → P.line X → P.Tight u X →
      P.H < P.d X u b → P.d X (R.rot X k u) b < P.H →
      Peeling R b (R.rot X k u) z → Peeling R b u z

theorem Peeling.rotate (p : R.Peeling b u z) (nb : ¬ P.line b)
    (l : P.line Y) (j : Int) :
    R.Peeling (R.rot Y j b) (R.rot Y j u) (R.rot Y j z) := by
  induction p with
  | done nu s =>
    exact .done (fun q => nu ((R.line_iff _ _ _ l).mp q)) (R.tight_transport l nu s j)
  | @turn u z X k nu w s hi lo _ ih =>
    have nz := P.line_ne nu w
    have nb' := P.line_ne nb w
    refine .turn (R.rot Y j X) k (fun q => nu ((R.line_iff _ _ _ l).mp q))
      ((R.line_iff _ _ _ l).mpr w) (R.tight_transport l nu s j) ?_ ?_ ?_
    · rwa [R.d_equi l w nz nb']
    · rwa [R.conj _ _ _ _ _ l w, R.d_equi l w (R.rot_ne w nz) nb']
    · rwa [R.conj _ _ _ _ _ l w]

theorem Reduced.path {f : α → α} {h : Option α} (r : R.Reduced u h f)
    (nu : ¬ P.line u) (nb : ¬ P.line b) (t : P.Tight u b) :
    ¬ P.line (f b) ∧ R.Peeling (f b) u (f u) := by
  induction r with
  | nil => exact ⟨nb, .done nu t⟩
  | @cons h f X k w s k0 sep r ih =>
    have nx := P.line_ne ih.1 w
    have low : P.d X u (f b) < P.H := by
      rcases R.ping nu nb t r with ⟨_,e⟩ | ⟨Y,e,tY,vY⟩
      · rw [e]
        exact t X w (P.line_ne nb w).symm
      · have ne : X ≠ Y := fun q => sep (by rw [e,q])
        have nt := R.no_tie w (P.line_ne nu w) nx
        apply Classical.byContradiction
        intro big
        exact apart nu s tY ne ⟨w,nx.symm,by omega⟩ vY
    refine ⟨fun v => ih.1 ((R.line_iff _ _ _ w).mp v),
      .turn X k nu w s (R.crosses w nx k0 low).2.2 ?_ (ih.2.rotate ih.1 w k)⟩
    have h := R.d_equi (k := k) w w (P.line_ne nu w) nx
    rw [R.fix X k w] at h
    rwa [h]

theorem Peeling.end_short (p : R.Peeling b u z) : P.Tight z b := by
  induction p with
  | done _ t => exact t
  | turn _ _ _ _ _ _ _ _ ih => exact ih

theorem Peeling.orbit (p : R.Peeling b u z) : R.Orbit u z := by
  induction p with
  | done => exact .refl _
  | turn X k _ l _ _ _ _ ih => exact .step X k l ih

/-- The ordinary normal form theorem already gives the whole forward
chain. No auxiliary decrease condition or size of a shadow is needed. -/
theorem peel_to (p : R.Orbit u z) (nu : ¬ P.line u) (nb : ¬ P.line b)
    (tz : P.Tight b z) : R.Peeling b u z := by
  obtain ⟨f,w,t⟩ := R.good nu b
  obtain ⟨g,v,back,_⟩ := w.inv R
  obtain ⟨h,r⟩ := v.reduce R
  have a := (r.path nu (fun v => nb ((w.line R b).mp v)) t).2
  rw [back] at a
  have s : P.Tight b (g u) := by
    intro Y y _
    have sh := a.end_short Y y (P.line_ne nb y).symm
    arith
  obtain ⟨t',_,_,uniq⟩ := R.representative nb nu
  have e := (uniq _ a.orbit s).trans (uniq _ p tz).symm
  rwa [e] at a

end Sharp.Rot
