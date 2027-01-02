import InfiniteBurnside.Even.Clearance
/-! Project lines directly in the absence of long current runs. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

theorem noLong_seg {Y : ℤ → S.E} (h : ¬Has Y 129) (c : ℤ) (m : ℕ) :
    NoLong S (seg Y c m) := by
  intro f hf d p
  obtain ⟨i,onF⟩ := infix_at p
  have hl := onF.len (by have := hf.1.pos; omega)
  rw [length_seg] at hl
  let Z := shf f (d-(c+i))
  have eq : per Z = per f := per_shf _ _
  apply h
  refine ⟨Z,c+i,hf.shf _,?_⟩
  intro q q1 q2
  rw [eq] at q2
  norm_num at q2
  have e := onF (q-(c+i)).toNat (by omega)
  rw [seg_get _ _ _ _ (by omega)] at e
  unfold Z
  rw [shf_apply, show q+(d-(c+↑i)) = d+↑(q-(c+i)).toNat by omega,
      ← Option.some.inj e]
  congr 1; omega

noncomputable def project (Y : ℤ → S.E) : ℤ → (newS R hn).E :=
  fun i => Orb.mk (KD R hn) (NE.old (Y i))

theorem project_segment (Y : ℤ → S.E) (c : ℤ) (m : ℕ) :
    seg (project R hn Y) c m = ((seg Y c m).map NE.old).map (Orb.mk (KD R hn)) := by
  simp [seg,project,Function.comp_def]

theorem project_shift {Y : ℤ → S.E} {g : G} {s : ℤ}
    (h : ∀ i, g • Y i = Y (i+s)) (i : ℤ) :
    (g : QQ R hn) • project R hn Y i = project R hn Y (i+s) := by
  unfold project
  rw [← h]
  rfl

/-- A sufficiently long segment with no 129-lap current subsegment
occurs with unchanged edge sequence in the new system. -/
theorem project_piece {Y : ℤ → S.E} (hY : Lin S Y) (c : ℤ) {m : ℕ}
    (long : 15 * per Y ≤ m) (small : NoLong S (seg Y c m)) :
    ∃ u v : QQ R hn, seg (project R hn Y) c m <:+: (newS R hn).path u v := by
  obtain ⟨a,b,h⟩ := hY.occ c m
  obtain ⟨u,v,p,low⟩ := clearance R hn small h
  have ne : (Sum.inl u : OO S) ≠ .inl v := by
    intro e
    have eu := Sum.inl.inj e
    have q := p.length_le
    rw [eu,S.path_self,length_seg,List.length_nil] at q
    have := hY.pos
    omega
  have ht : (rot R hn).Tight (.inl u) (.inl v) := by
    rintro _ ⟨X,rfl⟩ _ _
    exact (low X).le
  have no : ∀ Z, ¬ (rot R hn).Tie (.inl u) (.inl v) Z := by
    rintro _ ⟨⟨X,rfl⟩,_,_,e⟩
    exact (low X).ne e
  have gd : Gd (Sum.inl u : OO S) (.inl v) (seg Y c m) := by
    refine ⟨?_,_,seg_blk hY c (show 7 * per Y ≤ m by omega),List.infix_rfl⟩
    obtain ⟨j,e⟩ := infix_at p
    intro ε η
    refine ⟨j,?_⟩
    intro i hi
    rw [length_seg] at hi
    change T (S := S) (.pt u) (.pt v) (↑j+↑i) = _
    rw [T_pt,gz_nn _ (by omega),← Int.natCast_add,Int.toNat_natCast,
        e i hi,seg_get _ _ _ _ hi]
  obtain ⟨l,mx,U,V,e⟩ := Mx.exists R ne gd
  refine ⟨u,v,?_⟩
  change _ <:+: qpath R hn u v
  rw [qpath_eq R hn ht,RR_none R hn no,jt_mx _ R ne mx,← e,project_segment]
  refine ⟨(U.map NE.old).map (Orb.mk _),(V.map NE.old).map (Orb.mk _),?_⟩
  simp only [mid,lft,rgt,List.nil_append,List.append_nil,List.map_append]

theorem project_line {Y : ℤ → S.E} (hY : Lin S Y) (small : ¬ Has Y 129) :
    Lin (newS R hn) (project R hn Y) where
  shift := by
    obtain ⟨s,hs,g,move⟩ := hY.shift
    exact ⟨s,hs,g,project_shift R hn move⟩
  occ := by
    intro c m
    obtain ⟨u,v,h⟩ := project_piece R hn hY c (m := m+15*per Y) (by omega) (noLong_seg small _ _)
    rw [seg_add] at h
    exact ⟨u,v,(List.prefix_append _ _).isInfix.trans h⟩

def Translates (S : PathSys G) (g : G) : Prop :=
  ∃ f : ℤ → S.E, Lin S f ∧ ∃ s : ℤ, 0 < s ∧ ∀ i, g • f i = f (i+s)

/-- If a power survives but no axis does, *every* old axis of
*every* representative contains a current run of at least 129 laps. -/
theorem bad_lifts {q : QQ R hn} (bad : ¬ Translates (newS R hn) q)
    {g : G} (lift : (g : QQ R hn) = q) {Y : ℤ → S.E} (hY : Lin S Y) {s : ℤ}
    (p : 0 < s) (shift : ∀ i, g • Y i = Y (i+s)) : Has Y 129 := by
  by_contra no
  subst q
  exact bad ⟨_,project_line R hn hY no,s,p,project_shift R hn shift⟩
end EB
