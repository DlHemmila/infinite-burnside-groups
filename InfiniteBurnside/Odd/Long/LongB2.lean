import InfiniteBurnside.Odd.Long.LongSplit
import InfiniteBurnside.Odd.Step.ReduceReal

/-! B2. Whole-lap cuts, the two ends of a line and the sharp loss of nine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Paths.Scene.Measure
open Pin
open Tight (dst)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {a b x y : G} {i j k m : Nat}
  {L N : Line O} {P T U V D : List A} {p q : Int} {f g : Mounted C a b}

namespace Tile
variable (B : Tile O a b)

/-- For two positive retained counts use the three untouched laps directly.
The arguments i and j are the first counts which would exceed the proposed caps. -/
theorem split3 (loss : Lost3 O) (left : B.front 1 x) (right : B.rear 1 x)
    (space : i+j+3 ≤ B.k) : B.front i x ∨ B.rear j x := by
  let r := B.k - i - 3
  have eq : B.k = i + 3 + r := by unfold r; omega
  have test := loss B.L.V B.L.lapV ⟨_,_,B.L.crossV⟩ (a⁻¹*x) (x⁻¹*b) B.P B.T B.k
    (by rw [show (a⁻¹*x)*(x⁻¹*b) = a⁻¹*b by group, B.word, List.append_assoc])
    (by simpa [front,wpow] using left) (by simpa [rear,wpow] using right) i r eq
  rcases test with ⟨z,E,F,_,h⟩ | ⟨E,z,F,_,h⟩
  · exact .inl ⟨z::F,h.symm⟩
  · exact .inr (B.lessR (show j ≤ r by omega)
      ⟨F ++ [z],by rw [h,List.append_assoc,List.singleton_append]⟩)

/-- Two or more requested laps at either end. Zero retained on a side is
handled separately by Framed. -/
theorem split9 (fr : Framed O) (loss : Lost3 O) (d : O.d = 6)
    (li : 2 ≤ i) (rj : 2 ≤ j) (space : i+j+3 ≤ B.k) (t : G) :
    B.front i t ∨ B.rear j t := by
  have de : O.d = O.e+1 := rfl
  rcases B.split fr (i:=1) (j:=j) (by omega) (by omega) (by omega) t with l|u
  · rcases B.split fr (i:=i) (j:=1) (by omega) (by omega) (by omega) t with v|r
    · exact .inl v
    · exact B.split3 loss l r space
  · exact .inr u

theorem ends9 (fr : Framed O) (loss : Lost3 O) (d : O.d = 6)
    (li : 2 ≤ i) (rj : 2 ≤ j) (space : i+j+3 ≤ B.k) (n : Line O) :
    B.opens n.back i ∨ B.closes n.back j := by
  obtain ⟨m,h⟩ := stable_tail n b (wpow B.L.V j ++ B.T)
  have test (t : Nat) (ge : m ≤ t) : B.rear j (n.back t) ↔ B.rear j (n.back m) := h t ge
  by_cases yes : B.rear j (n.back m)
  · exact .inr ⟨m,fun t ge => (test t ge).mpr yes⟩
  · exact .inl ⟨m,fun t ge => (B.split9 fr loss d li rj space _).resolve_right
        (fun e => yes ((test t ge).mp e))⟩

theorem flip_st : B.flip.st = B.T.length := S.length_winv _
theorem flip_en : B.flip.en + B.st = (O.pref (a⁻¹*b)).length := by
  rw [B.total]
  change (S.winv B.T).length + B.k * B.L.rev.V.length + B.P.length = _
  rw [S.length_winv, Line.rev_V, S.length_winv]
  unfold en; omega
end Tile

/-- The vertex and the phase of a fixed strip inside a second strip. -/
theorem run_inside {Q : List A} (l : Str O a b L p i P) (r : Str O a b N q k Q)
    (lo : Q.length ≤ P.length) (hi : P.length + i*L.p ≤ Q.length + k*N.p) :
    ∃ c, L.Runs N p c (i*L.p) := by
  obtain ⟨T,t⟩ := r.word
  obtain ⟨D,u⟩ := l.word
  obtain ⟨m,y⟩ : ∃ m, P.length = Q.length + m := ⟨P.length-Q.length,by omega⟩
  obtain ⟨j,e⟩ : ∃ j, k*N.p = m + (i*L.p+j) := ⟨k*N.p-m-i*L.p,by omega⟩
  rw [Str.interval r.phase,e,seg_add,seg_add, List.append_assoc,
    ← List.append_assoc Q] at t
  rw [Str.interval l.phase] at u
  have z := List.append_inj (u.symm.trans t) (by rw [List.length_append,length_seg,y])
  have g := (List.append_inj (z.2.trans (List.append_assoc _ _ _)) (by rw [length_seg,length_seg])).1
  exact ⟨q+m,by rw [N.vtx_seg,l.src,r.src,z.1,S.ev_append,mul_assoc],g⟩

/-- One whole lap can only lie on a *strictly* longer different line.
Equality uses two copies with the same letters, by periodicity. -/
theorem longer_of_lap {t : Int} (cur : R.Cur L.V) (ne : L.Differ N)
    (ph : L.Phase p) (onL : L.Runs N p t L.p) : L.p < N.p := by
  apply Nat.lt_of_not_ge
  intro le
  have h : seg N.lab t L.V.length = L.V := by
    rw [L.length_V,←onL.2]
    have e := Str.interval ph 1
    simpa [wpow] using e.symm
  have e : N.p = L.p := (lap_eq cur (by rwa [L.length_V]) h).trans L.length_V
  apply ne.1 (p-t)
  apply Line.Runs.shift
  refine ⟨onL.1, ?_⟩
  rw [e,seg_add,seg_add,onL.2]
  have l := seg_per L.per p 1 L.p
  have r := seg_per N.per t 1 L.p
  rw [Int.one_mul] at l
  rw [Int.one_mul,e] at r
  rw [l,r,onL.2]

/-- If the remote positive ray of g reads i laps of f, starting
on or beyond the first marked phase of g, those laps lie on g. -/
theorem Mounted.ray_run (gk : O.d ≤ g.B.k) (lo : g.B.st ≤ f.B.st)
    (op : f.B.opens g.B.L.rev.back i) : ∃ t, f.B.L.Runs g.B.L f.B.q t (i*f.B.L.p) := by
  obtain ⟨_,w⟩ := (g.B.str.mono gk).word
  obtain ⟨n,h⟩ := Line.to_end g.B.phase w g.B.src (f.B.P.length + i*f.B.L.p)
  obtain ⟨l,r⟩ := op
  obtain ⟨m,big,_,_,eq⟩ := h (n+l) (by omega)
  obtain ⟨D,ee⟩ := r (n+l) (by omega)
  have sf : Str O a (g.B.L.rev.back (n+l)) f.B.L f.B.q i f.B.P :=
    ⟨f.B.phase, ⟨D,by rw [←ee,List.append_assoc]⟩, f.B.src⟩
  have sg : Str O a (g.B.L.rev.back (n+l)) g.B.L g.B.q m g.B.P :=
    ⟨g.B.phase, ⟨_,eq⟩, g.B.src⟩
  exact run_inside sf sg lo (by have := Nat.le_mul_of_pos_right m g.B.L.p_pos; omega)

namespace Mounted
theorem no_open_mark (ne : f.X ≠ g.X) (gk : O.d ≤ g.B.k)
    (lo : g.B.st ≤ f.B.st) (op : f.B.opens g.B.L.rev.back O.d) : False := by
  obtain ⟨_,v⟩ := ray_run gk lo op
  exact R.no_mark_on (f.way.cur f.X.2) (g.way.cur g.X.2)
    (ways_diff f.way g.way f.X.2 g.X.2 (distinct ne)).1 f.B.phase v

theorem no_open_lap (ne : f.X ≠ g.X) (gk : O.d ≤ g.B.k)
    (lo : g.B.st ≤ f.B.st) (le : g.B.L.p ≤ f.B.L.p) (op : f.B.opens g.B.L.rev.back 1) : False := by
  obtain ⟨_,v⟩ := ray_run gk lo op
  rw [Nat.one_mul] at v
  exact Nat.not_lt_of_ge le (longer_of_lap (f.way.cur f.X.2)
    (ways_diff f.way g.way f.X.2 g.X.2 (distinct ne)) f.B.phase v)

/-- Starts and finishes are strictly ordered together. -/
theorem ordered (d : O.d = 6) (ne : f.X ≠ g.X) (fk : 6 ≤ f.B.k)
    (gk : 6 ≤ g.B.k) (le : f.B.st ≤ g.B.st) : f.B.st < g.B.st ∧ f.B.en < g.B.en := by
  have o := overlap d ne fk gk le
  have f1 := Nat.mul_le_mul_right f.B.L.V.length fk
  have g1 := Nat.mul_le_mul_right g.B.L.V.length gk
  unfold Tile.st Tile.en at *
  omega

theorem sees_all (fk : O.d ≤ f.B.k) (le : f.B.st ≤ g.B.st) :
    g.B.closes f.B.L.back g.B.k := by
  refine Tile.closes_of (Nat.le_refl _) (Nat.le_refl _) (f.B.homeR fk) ?_
  unfold Tile.en Tile.st at *; omega

/-- B2. With eleven laps the requested suffix is two and the excluded
prefix is six, with no slack. -/
theorem sees_after (fr : Framed O) (loss : Lost3 O) (d : O.d = 6)
    (ne : f.X ≠ g.X) (fk : 6 ≤ f.B.k) (gk : 11 ≤ g.B.k)
    (le : f.B.st ≤ g.B.st) (way : C.Way f.X.1 L) : g.B.closes L.back (g.B.k - 9) := by
  rcases ways way f.way with e|e
  · rw [e]; exact (sees_all (by omega : O.d ≤ f.B.k) le).down (by omega)
  · rw [e]
    exact (g.B.ends9 fr loss d (i:=O.d) (by omega) (by omega) (by omega) _).resolve_left
      (no_open_mark ne.symm (by omega) le)

/-- A period comparison saves four more laps and needs only the frame. -/
theorem sees_after5 (fr : Framed O) (d : O.d = 6)
    (ne : f.X ≠ g.X) (fk : 6 ≤ f.B.k) (gk : 6 ≤ g.B.k)
    (le : f.B.st ≤ g.B.st) (per : f.B.L.p ≤ g.B.L.p) (way : C.Way f.X.1 L) :
    g.B.closes L.back (g.B.k - 5) := by
  have de : O.d = O.e+1 := rfl
  rcases ways way f.way with e|e
  · rw [e]; exact (sees_all (by omega : O.d ≤ f.B.k) le).down (by omega)
  · rw [e]
    exact (g.B.splitEnd fr (i:=1) (by decide) (by omega) (by omega) _).resolve_left
      (no_open_lap ne.symm (by omega) le per)

theorem flip_order (le : f.B.en ≤ g.B.en) : g.flip.B.st ≤ f.flip.B.st := by
  change g.B.flip.st ≤ f.B.flip.st
  rw [Tile.flip_st,Tile.flip_st]
  have := f.B.total
  have := g.B.total
  omega

theorem sees_before (fr : Framed O) (loss : Lost3 O) (d : O.d = 6)
    (ne : f.X ≠ g.X) (fk : 11 ≤ f.B.k) (gk : 6 ≤ g.B.k)
    (le : f.B.en ≤ g.B.en) (way : C.Way g.X.1 L) : f.B.opens L.back (f.B.k - 9) :=
  (f.B.closes_flip _).mp (sees_after (f:=g.flip) (g:=f.flip) fr loss d ne.symm gk fk (flip_order le) way)

theorem sees_before5 (fr : Framed O) (d : O.d = 6)
    (ne : f.X ≠ g.X) (fk : 6 ≤ f.B.k) (gk : 6 ≤ g.B.k)
    (le : f.B.en ≤ g.B.en) (per : g.B.L.p ≤ f.B.L.p) (way : C.Way g.X.1 L) :
    f.B.opens L.back (f.B.k - 5) :=
  (f.B.closes_flip _).mp (sees_after5 (f:=g.flip) (g:=f.flip) fr d ne.symm gk fk
    (flip_order le) (by change g.B.L.rev.p ≤ f.B.L.rev.p; rwa [Line.rev_p,Line.rev_p]) way)

/-- A third line of fifteen laps leaves exactly a full mark at the boundary. -/
theorem intervenes {t : Mounted C a b} (fr : Framed O) (loss : Lost3 O) (d : O.d = 6)
    (ft : f.X ≠ t.X) (tg : t.X ≠ g.X) (fk : 6 ≤ f.B.k) (tk : 15 ≤ t.B.k) (gk : 6 ≤ g.B.k)
    (le : f.B.st ≤ t.B.st) (le' : t.B.st ≤ g.B.st) (way : C.Way f.X.1 L) :
    g.B.closes L.back g.B.k := by
  have h := sees_after fr loss d ft fk (by omega) le way
  have o := (overlap d tg (by omega) gk le').1
  have big := Nat.mul_le_mul_right t.B.L.V.length (show 6 ≤ t.B.k-9 by omega)
  refine Tile.closes_of (by omega) (Nat.le_refl _) h ?_
  unfold Tile.en Tile.st at *; omega

theorem intervenes' {t : Mounted C a b} (fr : Framed O) (loss : Lost3 O) (d : O.d = 6)
    (ft : f.X ≠ t.X) (tg : t.X ≠ g.X) (fk : 6 ≤ f.B.k) (tk : 15 ≤ t.B.k) (gk : 6 ≤ g.B.k)
    (le : f.B.en ≤ t.B.en) (le' : t.B.en ≤ g.B.en) (way : C.Way g.X.1 L) :
    f.B.opens L.back f.B.k :=
  (f.B.closes_flip _).mp (intervenes (f:=g.flip) (t:=t.flip) (g:=f.flip)
    fr loss d tg.symm ft.symm gk tk fk (flip_order le') (flip_order le) way)
end Mounted

section
variable {X Y : Observer C} {u v z : Point C}

/-- The departure at either end is fixed when a mark survives the splice.
This argument uses a single direction of X. -/
theorem Tile.paused (B : Tile O (C.pt u.1) (C.pt v.1)) (dir : C.Way Y.1 B.L) (way : C.Way X.1 L)
    (ne : Y ≠ X) (cl : B.closes L.back j) (op : B.front i (C.pt z.1))
    (hi : i ≤ B.k) (hj : j ≤ B.k) (span : B.k + O.d ≤ i+j) : Paused X z v := by
  have diff := ways_diff dir way Y.2 X.2 (distinct ne)
  obtain ⟨e, _, m, _, far⟩ := diff.symm.rev_right.ray_end
  have go (t : Point C) (atT : B.front i (C.pt t.1)) : Dep L (fun _ => C.pt t.1) e := by
    have sh := B.through cl atT hi hj span (Nat.le_refl _)
    obtain ⟨r,D,h⟩ := L.exists_ray (C.pt t.1)
    let w := m + (B.offset j + O.d*(B.L.p:Int)).toNat
    have eq := sh.redirect (Nat.le_refl _) (fun _ p => R.no_mark_on (dir.cur Y.2) (way.cur X.2) diff.1 sh.1 p.symm)
        h (j:=w) (by have := B.L.pos_le w; unfold w at *; omega) (far w (by unfold w; omega))
    exact ⟨0,fun _ _ => ⟨D,by rw [←eq];exact h⟩⟩
  exact ⟨L,way,e,go z op,go v (B.less hi B.front_base)⟩

theorem Tile.price_near [Ungapped O] [Narrow O] (B : Tile O (C.pt u.1) (C.pt v.1)) (K : Policy C)
    (dir : C.Way Y.1 B.L) (way : C.Way X.1 L) (ne : Y ≠ X)
    (cl : B.closes L.back j) (op : B.front i (C.pt z.1))
    (hi : i ≤ B.k) (hj : j ≤ B.k) (span : B.k + O.d ≤ i+j) :
    dst (K.lap X.1 z.1) (K.lap X.1 v.1) ≤ O.d + 3 := by
  obtain ⟨l,s,t⟩ := (B.paused dir way ne cl op hi hj span).pin3
  have := s.cost K
  have := t.cost K
  unfold dst; omega
end

section
variable {A₀ B₀ : Point C} {X : Observer C}

theorem Run.tile (r : Run k A₀ B₀ X) :
    ∃ f : Mounted C (C.pt A₀.1) (C.pt B₀.1), f.X = X ∧ f.B.k = k := by
  obtain ⟨n,q,H,w,st⟩ := r
  exact ⟨⟨tileOf st,X,w⟩,rfl,rfl⟩
/-- All laps of a line on the base lie in its maximal run. -/
theorem Mounted.most (d : O.d = 6) (f g : Mounted C (C.pt A₀.1) (C.pt B₀.1)) (same : f.X = g.X) (fk : 7 ≤ f.B.k) (gk : 7 ≤ g.B.k)
    (cap : f.B.bounded (f.B.k + 1)) :
    g.B.L = f.B.L ∧ ∃ l, g.B.P.length = f.B.P.length + l * f.B.L.V.length ∧ l + g.B.k ≤ f.B.k := by
  have way : C.Way f.X.1 g.B.L := by rw [same]; exact g.way
  have dir : g.B.L = f.B.L := by
    rcases ways way f.way with e | e
    · exact e
    exfalso
    have s1 := Paths.Scene.Measure.ordered (X := f.X) (by omega) f.B.str
    have s2 := Paths.Scene.Measure.ordered (X := f.X) (by omega) g.B.str
    rcases f.way with h | h
    · have h1 := s1.1 h
      have h2 := s2.2 (by rw [e, h])
      omega
    · have h1 := s1.2 h
      have h2 := s2.1 (by rw [e, h, Line.rev_rev])
      omega
  refine ⟨dir, ?_⟩
  have p0 := f.B.L.p_pos
  obtain ⟨e, E, ray⟩ := f.B.L.exists_ray (C.pt B₀.1)
  obtain ⟨e', E', ray'⟩ := f.B.L.rev.exists_ray (C.pt A₀.1)
  have ray2 : g.B.L.IsRay (C.pt B₀.1) e E := by rw [dir]; exact ray
  have ray2' : g.B.L.rev.IsRay (C.pt A₀.1) e' E' := by rw [dir]; exact ray'
  have h1 := g.B.front_bound g.B.front_base (by omega) ray2
  have h2 := g.B.rear_bound g.B.rear_base (by omega) ray2'
  have a1 := f.B.address (by omega) ray
  have a2 := g.B.address (by omega) ray2
  have right : e < f.B.q + f.B.k * f.B.L.p + 1 * f.B.L.p := by
    apply Int.lt_of_not_ge
    intro le
    exact cap 0 1 (by omega) ⟨f.B.P, by simp [wpow]⟩ (f.B.extend (i := 1) (by omega) ray le)
  have left : f.B.q < -e' + 1 * f.B.L.p := by
    apply Int.lt_of_not_ge
    intro le
    exact cap 1 0 (by omega) (f.B.extendL (i := 1) (by omega) ray' le) ⟨f.B.T, by simp [wpow]⟩
  obtain ⟨y, hy⟩ := f.B.phase
  obtain ⟨x, hx⟩ := g.B.phase
  rw [dir] at hx h1 h2
  have pp : (0 : Int) < f.B.L.p := by omega
  rw [Int.sub_self, Int.zero_mul, Int.add_zero] at h2
  have xy : y ≤ x := by
    apply Int.le_of_not_gt
    intro lt
    have := Int.mul_le_mul_of_nonneg_right (show x + 1 ≤ y by omega) (Int.le_of_lt pp)
    rw [Int.add_mul] at this
    omega
  have kk : x + g.B.k ≤ y + f.B.k := by
    apply Int.le_of_not_gt
    intro lt
    have := Int.mul_le_mul_of_nonneg_right (show y + f.B.k + 1 ≤ x + g.B.k by omega) (Int.le_of_lt pp)
    rw [Int.add_mul, Int.add_mul, Int.add_mul] at this
    omega
  refine ⟨(x - y).toNat, ?_, by omega⟩
  have e1 : (((x - y).toNat * f.B.L.V.length : Nat) : Int) = (x - y) * f.B.L.p := by
    rw [Int.natCast_mul, f.B.L.length_V]; congr 1; omega
  rw [Int.sub_mul] at e1
  omega

end

end Paths.Scene.Measure
