import InfiniteBurnside.Even.Fork6
import InfiniteBurnside.Even.Ranks

/-! What a quotient does to a path too short to contain a triple block.
This argument uses only the OLD rules, even for the assertion about new lines. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {a b : G}

def Quiet (S : PathSys G) (a b : G) := ∀ r, ¬ContainsLaps S (S.path a b) 45 r

/-- A quiet path stays below half a turn: half a turn gives a run of 96 laps. -/
theorem quiet_dist (hab : a ≠ b) (h : Quiet S a b) (X : Ln S) :
    (rot R hn).d (.inr X) (.inl a) (.inl b) < 2 * n := by
  by_contra! bad
  obtain ⟨f,hf,_,span,c,onF⟩ := runs_half R hn (u := .inl a) (v := .inl b) (X := X) (by simp) (by simp) (by simpa) bad true true
  change 96 * (per f : ℤ) ≤ Lv f (.pt b) - Rv f (.pt a) at span
  change ∀ q, Rv f (.pt a) ≤ q+c → q+c < Lv f (.pt b) →
    T (S := S) (.pt a) (.pt b) q = some (f (q+c)) at onF
  have hp := hf.1.pos
  refine h _ ⟨f,Rv f (.pt a),hf.1,rfl,pl_infix (c := Rv f (.pt a)-c) ?_ ?_⟩
  · intro e
    have l := congrArg List.length e
    rw [length_seg,List.length_nil] at l
    omega
  intro i hi
  rw [length_seg] at hi
  rw [seg_get _ _ _ _ hi, onF _ (by omega) (by omega)]
  congr 2
  omega

theorem quiet_tight (hab : a ≠ b) (h : Quiet S a b) :
    (rot R hn).Tight (.inl a) (.inl b) ∧
    RR R hn (.inl a) (.inl b) = jt (rot R hn) (.inl a) (.inl b) := by
  constructor
  · intro X l _ _
    obtain ⟨Y,rfl⟩ := rot_L R hn l
    exact (quiet_dist R hn hab h Y).le
  apply RR_none
  rintro X ⟨l,_,_,eq⟩
  obtain ⟨Y,rfl⟩ := rot_L R hn l
  have := quiet_dist R hn hab h Y
  omega

theorem quiet_shrink (h : Quiet S a b) :
    ((newS R hn).path a b).length ≤ (S.path a b).length := by
  by_cases hab : a = b
  · subst b; rw [(newS R hn).path_self]; simp
  obtain ⟨ht,eq⟩ := quiet_tight R hn hab h
  have ne : (Sum.inl a : OO S) ≠ .inl b := by simpa
  change (qpath R hn a b).length ≤ _
  rw [qpath_eq R hn ht,List.length_map,eq]
  by_cases w : ∃ l, Mx (Sum.inl a : OO S) (.inl b) l
  · obtain ⟨l,hl⟩ := w
    obtain ⟨c,hc⟩ := hl.1.1 true true
    have i := pl_infix (a := a) (b := b) hl.ne hc
    rw [jt_mx _ R ne hl]
    simpa [mid,lft,rgt] using i.length_le
  rw [jt_cor _ ne w,List.length_singleton]
  exact List.length_pos_iff.mpr (fun e => hab (S.path_ne _ _ e))

theorem quiet_separate (h : Quiet S a b) (hab : a ≠ b) :
    (a : QQ R hn) ≠ b := by
  intro e
  have ht := (quiet_tight R hn hab h).1
  have h0 : qpath R hn a b = [] := by
    change (newS R hn).path _ _ = []
    rw [e, (newS R hn).path_self]
  rw [qpath_eq R hn ht,List.map_eq_nil_iff] at h0
  exact RR_ne R hn ht (by simpa) h0

include R in
/-- A full new block made of old edges contains a much shorter old block. -/
theorem inside_later {Y : ℤ → S.E} (hY : Ltr Y) (c : ℤ) :
    ∃ t, ContainsLaps S (seg Y c (15*per Y)) 15 t ∧ 8*t < per Y := by
  obtain ⟨Z,e,hz⟩ := hY.has R
  obtain ⟨Z',e',_,mk₀,lo,hi⟩ := sta_at R hY hz c
  have mk := mk₀.1
  have b := mk.bound R hY
  norm_num at b
  refine ⟨per Z',⟨Z',e',mk.1.1,rfl,?_⟩,by omega⟩
  apply List.infix_iff_getElem?.mpr
  simp only [length_seg]
  refine ⟨(e'-c).toNat,by omega,?_⟩
  intro i hi'
  rw [seg_get _ _ _ _ (by omega),show c + ↑(i+(e'-c).toNat) = e'+↑i by omega,
      mk.2 _ (by omega) (by norm_num; omega)]
  exact (seg_get _ _ _ _ hi').symm.trans (List.getElem?_eq_getElem (by simpa using hi'))

theorem quiet_lower (h : Quiet S a b) {r : ℕ}
    (blk : ContainsLaps (newS R hn) ((newS R hn).path a b) 15 r) :
    ∃ t, ContainsLaps S (S.path a b) 15 t ∧ 8*t < r := by
  have hab : a ≠ b := by
    intro e; subst b
    have := blk.fit
    rw [(newS R hn).path_self,List.length_nil] at this
    omega
  obtain ⟨ht,eq⟩ := quiet_tight R hn hab h
  obtain ⟨F,c,hF,rfl,U,V,eh⟩ := blk
  have hp := hF.pos
  have path : qpath R hn a b = U ++ seg F c (15*per F) ++ V := eh.symm
  rw [qpath_eq R hn ht] at path
  have old := all_old R hn hF (c := c) (m := 15*per F) (by omega) ht path (by
    intro i h1 h2
    have mem : F i ∈ seg F c (15*per F) := by
      apply List.mem_iff_getElem?.mpr
      refine ⟨(i-c).toNat,?_⟩
      rw [seg_get _ _ _ _ (by omega),show c+↑(i-c).toNat = i by omega]
    have m : F i ∈ (RR R hn (.inl a) (.inl b)).map (Orb.mk _) := by simp [path,mem]
    rw [eq] at m
    obtain ⟨x,mx,ex⟩ := List.mem_map.mp m
    rw [← ex, kq_mk]
    exact jt_nocrs _ _ _ _ mx)
  obtain ⟨A,B,W,_,_,_,e4,e5,_,M,g1,g2⟩ := piece_lift R hn old (by omega) ht path
  obtain ⟨Y,hY,pY,_,rfl⟩ := newline R hn hF old (by omega) e4 e5
  have gW := g1.sub g2 ⟨_,seg_blk hY.1 c (by rw [pY]; omega),List.infix_rfl⟩
  obtain ⟨w,hw⟩ := gW.1 true true
  have inf := pl_infix (a := a) (b := b) (c := w) (l := seg Y c (15*per F)) (by
    intro e; have := congrArg List.length e; rw [length_seg,List.length_nil] at this; omega) hw
  obtain ⟨t,⟨Z,e,hz,pt,i⟩,bnd⟩ := inside_later R hY c
  rw [pY] at i bnd
  exact ⟨t,⟨Z,e,hz,pt,i.trans inf⟩,bnd⟩

end EB
