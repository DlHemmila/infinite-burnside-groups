import InfiniteBurnside.Odd.Long.LongB1

/-! Long runs, B2: paths to the ends of a line, and runs on different lines. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {x y a b c t v z : G} {L N : Line O}
    {k m n p j i : Nat} {r q : Int} {U V J T P F H D : List A}

/-- Fixed suffix tests stabilize on every preferred ray. -/
theorem stable_tail (L : Line O) (a : G) (T : List A) :
    ∃ i, ∀ j, i ≤ j → (T <:+ L.far j a ↔ T <:+ L.far i a) := by
  obtain ⟨e,R,h⟩ := L.exists_ray a
  obtain ⟨i,g⟩ := h.reads
  let l := i + T.length + (-e).toNat + 1
  obtain ⟨lo,a₁⟩ := g l (by unfold l;omega)
  have large : T.length < (sg L.lab (L.pos l) e ++ R).length := by
    have := length_sg L.lab lo
    have := L.pos_le l
    rw [List.length_append]
    unfold l at *
    omega
  have cut (J : List A) :
      T <:+ J ++ (sg L.lab (L.pos l) e ++ R) ↔ T <:+ sg L.lab (L.pos l) e ++ R := by
    refine ⟨fun t => ?_,fun t => t.trans (List.suffix_append _ _)⟩
    rcases List.suffix_or_suffix_of_suffix t (List.suffix_append _ _) with v | v
    · exact v
    · have := v.length_le;omega
  refine ⟨l,fun j hj => ?_⟩
  obtain ⟨_,a₂⟩ := g j (by unfold l at *;omega)
  have order : L.pos j ≤ L.pos l := by
    have := Int.mul_le_mul_of_nonneg_right (show (l:Int) ≤ j by omega)
      (show (0:Int) ≤ L.p by omega)
    unfold Line.pos
    omega
  rw [a₁,a₂,sg_split _ order lo,←List.append_assoc L.W,
    List.append_assoc _ _ R,cut,List.append_assoc,cut]

namespace Tile
variable (f : Tile O a b) {s : Nat → G}

theorem splitEnd (h : Framed O) (a1 : 1 ≤ i) (a2 : 1 ≤ j)
    (space : i+j+O.e ≤ f.k+1) (L : Line O) :
    f.opens L.back i ∨ f.closes L.back j := by
  obtain ⟨n,g⟩ := stable_tail L b (wpow f.L.V j ++ f.T)
  have test (t : Nat) (ge : n ≤ t) : f.rear j (L.back t) ↔ f.rear j (L.back n) := g t ge
  by_cases ok : f.rear j (L.back n)
  · exact .inr ⟨n,fun t ge => (test t ge).mpr ok⟩
  · exact .inl ⟨n,fun t ge => (f.split h a1 a2 space _).resolve_right
      (fun p => ok ((test t ge).mp p))⟩

theorem home (h : O.d ≤ f.k) : f.opens f.L.rev.back f.k := by
  obtain ⟨_,w⟩ := (f.str.mono h).word
  obtain ⟨n,g⟩ := Line.to_end f.phase w f.src f.k
  refine ⟨n,fun j hj => ?_⟩
  obtain ⟨m,h₁,_,_,e⟩ := g j hj
  exact f.less h₁ ⟨f.L.Z,by rw [List.append_assoc,e]⟩

theorem homeR (h : O.d ≤ f.k) : f.closes f.L.back f.k := by
  have p := f.flip.home h
  change f.flip.opens f.L.rev.rev.back f.k at p
  rw [Line.rev_rev] at p
  exact (f.opens_flip _).mp p

variable {f} {g : Tile O a b}
theorem Before.front (pre : f.Before g) (p : g.opens s i) : f.opens s f.k := by
  obtain ⟨n,r⟩ := p
  exact ⟨n,fun j h => pre.fwd (r j h)⟩

theorem Before.rear (pre : f.Before g) (p : f.closes s i) : g.closes s g.k := by
  obtain ⟨n,r⟩ := p
  exact ⟨n,fun j h => pre.bwd (r j h)⟩

theorem opens.down (s' : f.opens s j) (le : i ≤ j) : f.opens s i := by
  obtain ⟨n,r⟩ := s'
  exact ⟨n,fun t h => f.less le (r t h)⟩

theorem closes.down (s' : f.closes s j) (le : i ≤ j) : f.closes s i := by
  obtain ⟨n,r⟩ := s'
  exact ⟨n,fun t h => f.lessR le (r t h)⟩

end Tile

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {x y a b c t v z : G} {L N : Line O}
    {k m n p j i : Nat} {r q : Int} {U V J T P F H D : List A}

/-- The departure toward a point on the positive ray goes to infinity. -/
theorem depAhead (t : L.IsRay (L.rev.back j) r V) : -L.pos j ≤ r := by
  have far := O.pref_pref ((L.back O.d)⁻¹ * L.rev.back j)
  change O.Pref (L.far O.d (L.rev.back j)) at far
  rw [L.far_cross (by omega), Nat.add_comm O.d j, wpow_add, ←List.append_assoc] at far
  have p : -L.pos j = L.pos O.d + (j:Int)*L.p + (O.d:Int)*L.p := by
    rw [L.pos_neg_add O.d j,Int.natCast_add,Int.add_mul]
    omega
  rw [p]
  exact (t.of_mark far ((L.phase_pos O.d).add j) (by rw [←p,L.rev_back])).1

namespace Tile

variable {f : Tile O a b} {X Y : Observer C}

theorem redirectEnd {s : Nat → G} (way : C.Way X.1 f.L) (ne : X ≠ Y)
    (dep : Dep (C.ln Y.1) s r)
    (cl : f.closes (C.ln Y.1).back j) (op : f.opens s i)
    (hi : i ≤ f.k) (hj : j ≤ f.k) (span : f.k + O.d ≤ i+j) :
    Dep (C.ln Y.1) f.L.rev.back r := by
  obtain ⟨e',m,g⟩ := C.dep_exists Y.2 (distinct ne) (way.at_end C X.2)
  obtain ⟨n,k⟩ := dep
  obtain ⟨l,hl⟩ := op
  obtain ⟨_,hx⟩ := k (l+n) (by omega)
  have show' := f.through cl (hl (l+n) (by omega)) hi hj span (Nat.le_refl _)
  let w := m+(f.offset j+O.d*(f.L.p:Int)).toNat
  obtain ⟨_,hw⟩ := g w (by unfold w;omega)
  have := show'.redirect (Nat.le_refl _) (way.not_on C Y.2 X.2 (distinct ne.symm) show'.1)
    hx (j:=w) (by have := f.L.pos_le w;unfold w at *;omega) hw
  rw [this]
  exact ⟨m,g⟩

end Tile

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Tight (dst)
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X Y : Observer C} {a b u z c : Point C}
    {L N : Line O} {e f g : Int} {s : Nat → G} {k : Nat}

variable {K : Policy C} {h : Int}
    {t v w m y : Point C} {W M Z : Observer C} {i j : Nat}

variable {a' b' : Point C} {p q : Int} {D E : List A} {n : Nat}

namespace Tile
variable (B : Tile O (C.pt a.1) (C.pt b.1))

theorem depLock (dir : C.Way Y.1 B.L) (ne : Y ≠ X)
    (cl : B.closes (C.ln X.1).back j) (op : B.front i (C.pt u.1))
    (hi : i ≤ B.k) (hj : j ≤ B.k) (span : B.k + O.d ≤ i+j) :
    atPoint X u = atPoint X b := by
  exact Dep.unique (B.redirectEnd dir ne (point_dep X u) cl ⟨0,fun _ _ => op⟩ hi hj span)
    (B.redirectEnd dir ne (point_dep X b) cl ⟨0,fun _ _ => B.front_base⟩ (Nat.le_refl _) hj
      (by omega))

theorem sightLock (dir : C.Way Y.1 B.L) (ne : Y ≠ X) (xz : X ≠ Z)
    (cl : B.closes (C.ln X.1).back j) (op : B.opens (C.ln Z.1).back i)
    (hi : i ≤ B.k) (hj : j ≤ B.k) (span : B.k + O.d ≤ i+j) :
    sight X Z = raw X b := by
  unfold sight raw
  exact congrArg _ (Dep.unique (B.redirectEnd dir ne (line_dep xz) cl op hi hj span)
    (B.redirectEnd dir ne (point_dep X b) cl ⟨0,fun _ _ => B.front_base⟩ (Nat.le_refl _) hj
      (by omega)))

theorem charge (K : Policy C) (top : O.d ≤ K.top) (dir : C.Way Y.1 B.L) (ne : Y ≠ X)
    (cl : B.closes (C.ln X.1).back j) (op : B.front i (C.pt u.1))
    (hi : i ≤ B.k) (hj : j ≤ B.k) (span : B.k + K.top ≤ i+j) :
    K.lap X.1 Y.1 = K.lap X.1 u.1 := by
  have eq := K.freeze X.2 Y.2 (distinct ne.symm) (point_ne u X) (.inl ⟨u.2,rfl⟩)
    ⟨_,_,dir,0,fun _ _ => B.through cl op hi hj span (by omega)⟩
  unfold Policy.lap
  rw [eq]

theorem lock (K : Policy C) (top : O.d ≤ K.top) (dir : C.Way Y.1 B.L) (ne : Y ≠ X)
    (cl : B.closes (C.ln X.1).back j) (op : B.front i (C.pt u.1))
    (hi : i ≤ B.k) (hj : j ≤ B.k) (span : B.k + K.top ≤ i+j) :
    K.lap X.1 b.1 = K.lap X.1 u.1 :=
  (B.charge K top dir ne cl B.front_base (Nat.le_refl _) hj (by omega)).symm.trans
    (B.charge K top dir ne cl op hi hj span)

end Tile

end Paths.Scene.Measure

namespace Paths.Scene.Measure
open Tight (dst)
variable [model121 : Paths.Scene.ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α}
    {a b u z c t : Point C} {X Y Z : Observer C} {i j l : Nat} {x y p : G}

/-- Place and end of a tile on its path. -/
def Tile.st (f : Tile O x y) : Nat := f.P.length
def Tile.en (f : Tile O x y) : Nat := f.P.length + f.k * f.L.V.length

theorem Tile.total (f : Tile O x y) : (O.pref (x⁻¹ * y)).length = f.en + f.T.length := by
  rw [f.word]; unfold Tile.en; simp only [List.length_append, length_wpow]; omega

theorem Tile.rear_of {f g : Tile O x y} (fj : j ≤ f.k) (gl : l ≤ g.k) (h : f.rear j p)
    (le : f.en - j * f.L.V.length ≤ g.en - l * g.L.V.length) : g.rear l p := by
  refine (after_take (g.lessR gl g.rear_base) (f.lessR fj f.rear_base) ?_).trans h
  have t1 := f.total
  have t2 := g.total
  have h1 := Nat.mul_le_mul_right f.L.V.length fj
  have h2 := Nat.mul_le_mul_right g.L.V.length gl
  unfold Tile.en at *
  simp only [List.length_append, length_wpow]; omega

theorem Tile.closes_of {f g : Tile O x y} {σ : Nat → G} (fj : j ≤ f.k) (gl : l ≤ g.k) (h : f.closes σ j)
    (le : f.en - j * f.L.V.length ≤ g.en - l * g.L.V.length) : g.closes σ l := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun m hm => Tile.rear_of fj gl (h m hm) le⟩

theorem Tile.V_pos (f : Tile O x y) : 0 < f.L.V.length := by rw [f.L.length_V]; exact f.L.p_pos

/-- Six laps of one line do not lie on another one. -/
theorem Mounted.not_inside {f g : Mounted C x y} (d : O.d = 6) (ne : f.X ≠ g.X) {i : Nat} (fi : i + 6 ≤ f.B.k) (_gk : 6 ≤ g.B.k)
    (lo : g.B.st ≤ f.B.st + i * f.B.L.V.length) (hi : f.B.st + (i + 6) * f.B.L.V.length ≤ g.B.en) : False := by
  have df := ways_diff f.way g.way f.X.2 g.X.2 (distinct ne)
  have e : f.B.k = i + (6 + (f.B.k - i - 6)) := by omega
  have st : Str O x y f.B.L (f.B.q + i * f.B.L.p) O.d (f.B.P ++ wpow f.B.L.V i) := by
    refine ⟨f.B.phase.add i, ⟨wpow f.B.L.V (f.B.k - i - 6) ++ f.B.T, ?_⟩, ?_⟩
    · rw [f.B.word, d]
      conv => lhs; rw [e]
      rw [wpow_add, wpow_add]; simp only [List.append_assoc]
    · have hk : (0 : Int) ≤ (i : Int) * f.B.L.p := Int.mul_nonneg (by omega) (by omega)
      have h1 := f.B.L.vtx_sg (by omega : f.B.q ≤ f.B.q + (i : Int) * f.B.L.p)
      rw [f.B.L.sg_phase f.B.phase i rfl] at h1
      rw [S.ev_append, ← mul_assoc, ← f.B.src, h1]
  have pf := f.B.L.length_V
  have pg := g.B.L.length_V
  refine st.uncovered df (f.way.cur f.X.2) (g.way.cur g.X.2) g.B.str ?_ ?_
  · rw [List.length_append, length_wpow]; exact lo
  · rw [List.length_append, length_wpow, d, ← pf, ← pg]
    unfold Tile.st Tile.en at hi
    rw [Nat.add_mul] at hi; omega

/-- Two runs on different lines overlap by less than six laps of either. -/
theorem Mounted.overlap {f g : Mounted C x y} (d : O.d = 6) (ne : f.X ≠ g.X) (fk : 6 ≤ f.B.k) (gk : 6 ≤ g.B.k) (le : f.B.st ≤ g.B.st) :
    f.B.en < g.B.st + 6 * f.B.L.V.length ∧ f.B.en < g.B.st + 6 * g.B.L.V.length := by
  have second : f.B.en < g.B.st + 6 * g.B.L.V.length := by
    apply Nat.lt_of_not_ge
    intro bad
    exact Mounted.not_inside (f := g) (g := f) d ne.symm (i := 0) (by omega) fk (by omega) (by rw [Nat.zero_add]; exact bad)
  refine ⟨?_, second⟩
  apply Nat.lt_of_not_ge
  intro bad
  have e : f.B.k * f.B.L.V.length = (f.B.k - 6) * f.B.L.V.length + 6 * f.B.L.V.length := by rw [← Nat.add_mul]; congr 1; omega
  have big := Nat.mul_le_mul_right g.B.L.V.length gk
  refine Mounted.not_inside (f := f) (g := g) d ne (i := f.B.k - 6) (by omega) gk ?_ ?_
  · unfold Tile.en Tile.st at *; omega
  · rw [show f.B.k - 6 + 6 = f.B.k by omega]
    unfold Tile.en Tile.st at *; omega

end Paths.Scene.Measure
