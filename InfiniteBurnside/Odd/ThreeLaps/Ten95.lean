import InfiniteBurnside.Odd.ThreeLaps.Cross95

/-! The ten counted laps in the case of equality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Paths.Scene.Measure
open Clock LapD
variable [ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b c : Point C}
    {K : Policy C} {h : Int} {X Y Z : Observer C}
    {f g : Mounted C (C.pt a.1) (C.pt b.1)}

theorem read_ten95 {n : C.Dir Z.1} {s : Nat → G}
    (ag : Line.Agree (C.ln Z.1) s n.e.1 ((tree Z.2).cut n 10)) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i →
      ∃ P T, (C.ln Z.1).far i (s j) = P ++ wpow n.1.V 10 ++ T ∧
      (C.ln Z.1).back i * S.ev P = n.1.vtx (n.run Z.2).q ∧ (C.ln Z.1).W.length ≤ P.length := by
  let ρ := n.run Z.2
  have q0 := ρ.q_ge
  have top : ρ.at (ρ.q + 10 * n.1.p) ≤ (tree Z.2).cut n 10 := by
    show _ ≤ ρ.at ρ.q + 10 * (n.1.p : Int)
    unfold Line.Run.at; omega
  obtain ⟨j₀, r⟩ := ρ.read (by omega : ρ.s ≤ ρ.q + 10 * n.1.p) ag top
  refine ⟨j₀,fun j hj => ?_⟩
  obtain ⟨i₀, r⟩ := r j hj
  refine ⟨i₀ + ρ.i₁ + (-(ρ.at ρ.q)).toNat, fun i hi => ?_⟩
  obtain ⟨T, word⟩ := r i (by omega)
  rw [sg_split n.1.lab q0 (by omega : ρ.q ≤ ρ.q + 10 * n.1.p), n.1.sg_phase ρ.q_phase 10 (by omega)] at word
  refine ⟨ρ.U i ++ sg n.1.lab ρ.s ρ.q, T, ?_, ρ.src_at (by omega) q0, ?_⟩
  · simpa only [List.append_assoc] using word
  · have := ρ.len_to (i := i) (by omega) q0
    have := (C.ln Z.1).pos_le i
    omega

/-- The path to the back of the root keeps the first counted lap.
Otherwise width three puts the opposite entrance by the fourth cut.
The last six laps would then lie between the two ends of the root. -/
theorem back_lap95 [Narrow O] {n r : C.Dir Z.1} (d : O.d = 6)
    (diff : n.1.Differ r.1)
    (ag : Line.Agree (C.ln Z.1) r.e.1 n.e.1 ((tree Z.2).cut n 10)) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ e V, n.1.IsRay (r.1.back j) e V ∧ (n.run Z.2).q + n.1.p ≤ e := by
  let N := n.1
  let q := (n.run Z.2).q
  have ph : N.Phase q := (n.run Z.2).q_phase
  obtain ⟨e,_,j₀,_,re⟩ := diff.ray_end
  obtain ⟨f,_,j₁,_,rf⟩ := diff.rev_right.ray_end
  obtain ⟨u,_,j₂,_,ru⟩ := diff.rev_left.ray_end
  have de : Dep N r.1.back e := ⟨j₀,fun j h => ⟨_,re j h⟩⟩
  have df : Dep N r.1.rev.back f := ⟨j₁,fun j h => ⟨_,rf j h⟩⟩
  have du : Dep N.rev r.1.back u := ⟨j₂,fun j h => ⟨_,ru j h⟩⟩
  obtain ⟨j₃, read⟩ := read_ten95 (Z:=Z) (n:=n) ag
  obtain ⟨i,rd⟩ := read (j₁ + j₃) (by omega)
  obtain ⟨P,T,h,ad,_⟩ := rd i (Nat.le_refl _)
  let τ : Tile O ((C.ln Z.1).back i) (r.1.rev.back (j₁+j₃)) :=
    ⟨N,q,10,P,T,ph,by rw [← List.append_assoc]; exact h,ad.symm⟩
  have far : q + (10 : Int) * N.p ≤ f :=
    τ.front_bound τ.front_base (by show O.d ≤ 10; omega) (rf _ (by omega))
  refine ⟨j₀,fun j hj => ⟨_,_,re j hj,?_⟩⟩
  apply Int.le_of_not_gt
  intro bad
  have raw : N.up e ≤ N.up q + 1 := by
    rw [Line.up_iff,Int.add_mul,Line.up_phase N ph,Int.one_mul]; exact Int.le_of_lt bad
  have width := Narrow.three _ _ _ _ de du
  unfold Line.width at width
  have low := Line.up_iff.mp (show N.up (-u) ≤ N.up q + 4 by omega)
  rw [Int.add_mul, Line.up_phase N ph] at low
  have cap := Line.no_bracket diff
    (fun _ pq _ hit => R.no_mark_on n.cur r.cur diff.1 pq hit.symm) du df (ph.add 4) low
  rw [d] at cap
  change f < q + 4 * (N.p : Int) + (6 : Nat) * (N.p : Int) at cap
  omega

variable [Ungapped O] [Narrow O]

theorem root95 (H : Range97 K h) (high : raw Z c < K.lap Z.1 c.1) :
    ∃ r : C.Dir Z.1, Follows Z c r 11 ∧ K.lap Z.1 c.1 = exit Z r.rev := by
  have d := H.six
  have de : O.d = O.e+1 := rfl
  have low := K.low_ge
  have co := K.good Z.2
  rcases co.trace (address Z c) with eq | ⟨r,root,ag,_,eq⟩
  · rw [address.cost,eq,lap_kap,address.dep] at high
    exact False.elim (Int.lt_irrefl _ high)
  have on : Follows Z c r K.low := ag
  have e := (on.mono (show (O.d : Int) ≤ K.low by omega)).raw_eq
  have cost : K.lap Z.1 c.1 = max (exit Z r) (exit Z r.rev) := by
    rw [address.cost,eq,co.root _ root,lap_max]; rfl
  exact ⟨r,on.mono (by omega),by omega⟩

/-- Ten laps force the raising root to follow the same ten when
eleven laps of a third line are excluded. -/
theorem root_ten95 (H : Range97 K h) (face : Faced g) (_ne : f.X ≠ g.X)
    (fk : 11 ≤ f.B.k) (gk : 6 ≤ g.B.k) (order : f.B.en ≤ g.B.en)
    (only : ∀ t : Mounted C (C.pt a.1) (C.pt b.1), t.B.k = 11 → f.B.st ≤ t.B.st → t.B.en ≤ g.B.en → t.X = f.X ∨ t.X = g.X)
    (n r : C.Dir g.X.1) (hn : n.1 = f.B.L.rev) (wr : ¬ C.Way f.X.1 r.1)
    (on : Follows g.X c n 10) (ag : Follows g.X c r 11) :
    Line.Agree (C.ln g.X.1) r.e.1 n.e.1 ((tree g.X.2).cut n 10) := by
  let T := tree g.X.2
  rcases Int.le_total (T.cut n 10) (T.cut r 11) with le|le
  · exact T.trans _ _ _ _ (T.symm _ _ _ (T.mono _ _ _ _ ag le)) on
  have both := T.trans _ _ _ _ (T.symm _ _ _ (T.mono _ _ _ _ on le)) ag
  obtain ⟨t,tk,tw,lo,hi⟩ := tree_laps H.six face gk order n r hn both
    (Int.le_trans le (T.cut_mono n (by decide : (10 : Int) ≤ 11))) fk
  rcases only t tk lo hi with eq|eq
  · exact False.elim (wr (by rw [←eq]; exact tw))
  · obtain ⟨Y, hY, nY, wY⟩ := r.2
    have h : t.X = ⟨Y, hY⟩ := by
      apply Classical.byContradiction
      intro nz
      exact (ways_diff tw wY t.X.2 hY (fun x => nz (Subtype.ext x))).1 0
        ⟨fun x => by rw [Int.add_zero], fun x => by rw [Int.add_zero]⟩
    exact False.elim (nY (congrArg Subtype.val (h.symm.trans eq)))

/-- The upper bound 39 on the sight is enough.
The first counted lap may start before the displayed one. -/
theorem ten95 (H : Range97 K h) (cover : NoReturn.Covered O) (pair : Pair 43 f g)
    (only : ∀ t : Mounted C (C.pt a.1) (C.pt b.1), t.B.k = 11 → f.B.st ≤ t.B.st → t.B.en ≤ g.B.en → t.X = f.X ∨ t.X = g.X)
    (rear : f.B.rear 10 (C.pt c.1)) (sight39 : sight g.X f.X ≤ g.zero + 39)
    (price : g.zero + 44 ≤ K.lap g.X.1 a.1) (high : K.lap g.X.1 a.1 < K.lap g.X.1 c.1) : False := by
  have d := H.six
  have fk := pair.first
  have gk := pair.second
  have ne := pair.apart
  have F := pair.faceF
  have Z := pair.faceG
  let L := C.ln g.X.1
  let n := dirUp ne
  have n1 : n.1 = f.B.L.rev := F.symm
  have full := pair.before.front (Z.home (by omega))
  have follows : ∀ {t : Point C}, f.B.rear 10 (C.pt t.1) → Follows g.X t n 10 := by
    intro t op
    have sh := f.B.flip.through (m := 10) ((f.B.closes_flip _).mpr full) (f.B.flip_front.mpr op)
      (by show 10 ≤ f.B.k; omega) (Nat.le_refl _) (by show f.B.k + 10 ≤ 10 + f.B.k; omega) (by omega)
    have eq : f.B.flip.L = n.1 := n1.symm
    rw [eq] at sh
    exact Policy.shown_cut g.X.2 n (by omega : O.d ≤ 10) ⟨0,fun _ _ => sh⟩
  have ca := follows (t:=a) (f.B.lessR (by omega) f.B.rear_base)
  have cc := follows (t:=c) rear
  have cash := pair.price_back H
  have cost := exit_le K ne (n:=n) (.inl rfl)
  have rawc := (cc.mono (show (O.d : Int) ≤ 10 by omega)).raw_eq
  obtain ⟨r,ag,eq⟩ := root95 H (Z:=g.X) (c:=c) (by omega)
  have wr : ¬ C.Way f.X.1 r.1 := by
    intro w
    have := exit_le K ne (n:=r.rev) w.rev
    omega
  have diff : n.1.Differ r.1 := by
    obtain ⟨Y, hy, _, wy⟩ := r.2
    exact ways_diff (.inl rfl : C.Way f.X.1 n.1) wy f.X.2 hy (fun e => wr (e.symm ▸ wy))
  have order : f.B.en ≤ g.B.en := by
    have := pair.before.order97
    unfold Tile.st Tile.en at *
    omega
  have ten := root_ten95 H Z ne (by omega) (by omega) order only n r n1 wr cc ag
  obtain ⟨j₀,back⟩ := back_lap95 (Z:=g.X) (n:=n) (r:=r) d diff ten
  let e := atPoint g.X a
  let er := (tree g.X.2).D r.rev.e
  have dr : Dep L r.1.back er := by rw [← r.e_rev]; exact (r.rev.e.dep g.X.2).choose_spec
  obtain ⟨j₁,dr⟩ := dr
  let j := j₀+j₁
  obtain ⟨T,rb⟩ := dr j (by omega)
  obtain ⟨V,ra⟩ := Z.ray_a
  rw [Z.line] at ra
  let w := g.B.flip.q + 43 * (L.p : Int)
  have phase : L.Phase w := by
    have ph := g.B.flip.phase
    rw [Z.line] at ph
    exact ph.add 43
  have lo : w ≤ e := by
    have ray := g.B.flip.front_bound g.B.flip.front_base (by show O.d ≤ g.B.k;omega)
      (by rw [Z.line];exact ra : g.B.flip.L.IsRay (C.pt a.1) (atPoint g.X a) V)
    rw [Z.line,show g.B.flip.k = 43 from gk] at ray
    exact ray
  have z0 : g.zero * L.p = g.B.flip.q := Z.zero_mul
  have early : atLine g.X f.X ≤ w - 4 * L.p := by
    have le := Line.up_iff.mp sight39
    change _ ≤ _ * (L.p : Int) at le
    rw [Int.add_mul,z0] at le
    unfold w; omega
  have hi : w + L.p ≤ er := by
    have bound : ¬ L.up er ≤ g.zero + 44 := by
      change ¬ exit g.X r.rev ≤ _
      omega
    rw [Line.up_iff,Int.add_mul,z0] at bound
    unfold w; omega
  have lt : e < er := by
    have cost := (point_cost10 K g.X a).1
    exact up_lt (show raw g.X a < exit g.X r.rev by omega)
  have per : L.p = n.1.p := by rw [n1,Line.rev_p,pair.per,Z.p_eq]
  refine cross95 H.fr d cover (C.cur _ g.X.2) n.cur (n.differ g.X.2) per phase
    (n.run g.X.2).q_phase ra rb (line_dep ne.symm) lo lt hi early ?_ (back j (by omega))
  obtain ⟨k₀,showA⟩ := read_ten95 (Z:=g.X) (n:=n) (s:=fun _ => C.pt a.1) ca
  obtain ⟨i₀,read⟩ := showA k₀ (Nat.le_refl _)
  refine ⟨i₀,fun i ih => ?_⟩
  obtain ⟨P,D,path,addr,len⟩ := read i ih
  rw [wpow_succ] at path
  exact ⟨P,wpow n.1.V 9 ++ D,by simpa only [List.append_assoc] using path,addr,len⟩

end Paths.Scene.Measure
