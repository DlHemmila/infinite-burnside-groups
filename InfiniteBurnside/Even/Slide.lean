import InfiniteBurnside.Even.Survival

/-! Removing a single lap, with a choice of which end to protect.
An alternative to tracking all the early and late lines during pruning. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 311 < n)

theorem infix_three {E : Type} {A B C W : List E} (e : W <:+: A ++ B ++ C) :
    W <:+: A ++ B ∨ W <:+: B ++ C ∨ B <:+: W := by
  obtain ⟨i,l,ag⟩ := List.infix_iff_getElem?.mp e
  simp only [List.length_append] at l
  by_cases left : W.length+i ≤ A.length+B.length
  · left
    refine List.infix_iff_getElem?.mpr ⟨i,by simp; omega,?_⟩
    intro j hj
    have g := ag j hj
    rw [List.getElem?_append_left (by simp; omega)] at g
    exact g
  right
  by_cases right : A.length ≤ i
  · left
    refine List.infix_iff_getElem?.mpr ⟨i-A.length,by simp; omega,?_⟩
    intro j hj
    have g := ag j hj
    rw [List.append_assoc,List.getElem?_append_right (by omega),
        show j+i-A.length = j+(i-A.length) by omega] at g
    exact g
  right
  refine List.infix_iff_getElem?.mpr ⟨A.length-i,by omega,?_⟩
  intro j hj
  have lw : j+(A.length-i) < W.length := by omega
  have g := ag _ lw
  rw [show j+(A.length-i)+i = j + A.length by omega, List.append_assoc,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel,
      List.getElem?_append_left hj] at g
  rw [List.getElem?_eq_getElem hj] at g
  rw [List.getElem?_eq_getElem lw,g]

def NoLong (S : PathSys G) (w : List S.E) :=
  ∀ (f : ℤ → S.E), Cur S f → ∀ c, ¬seg f c (129 * per f) <:+: w

theorem infix_rl {l m : List S.E} (h : l <:+: m) : rl l <:+: rl m := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨rl b,rl a,by rw [rl_app,rl_app,List.append_assoc]⟩

theorem NoLong.rev {w : List S.E} (h : NoLong S w) : NoLong S (rl w) := by
  intro f hf c e
  have p := infix_rl e
  rw [rl_rl,rl_seg] at p
  apply h _ hf.rvl (-c - ↑(129*per f))
  rwa [per_rvl]

theorem slide (R : Rules S n) {a b : G} {w : List S.E}
    (small : NoLong S w) (mem : w <:+: S.path a b)
    {f : ℤ → S.E} (hf : Cur S f) {c : ℤ}
    (piece : seg f c (131 * per f) <:+: S.path a b) :
    w <:+: S.path (sh f * a) b ∨ w <:+: S.path a ((sh f)⁻¹ * b) := by
  obtain ⟨U,V,h⟩ := piece
  let r := per f
  let L := seg f c r
  let M := seg f (c+r) (129*r)
  let C := seg f (c+r+↑(129*r)) r
  have raw : S.path a b = U ++ (L ++ M ++ C) ++ V := by
    rw [← h, show 131*per f = r + 129*r + r by unfold r; omega,seg_add,seg_add,Nat.cast_add,
        ← add_assoc]
  have act : (seg f c (131*r)).map (fun e => sh f • e) = seg f (c+r) (131*r) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map]
    by_cases hi : i < 131*r
    · rw [seg_get _ _ _ _ hi,seg_get _ _ _ _ hi,Option.map_some,hf.1.sh_spec]
      unfold r; congr 2; omega
    · rw [seg_get_none _ _ _ _ (by omega),seg_get_none _ _ _ _ (by omega)]; rfl
  let U' := U.map (fun e => sh f • e)
  let V' := V.map (fun e => sh f • e)
  let D := seg f (c+r+↑(130*r)) r
  have new : S.path (sh f*a) (sh f*b) = U' ++ (M ++ C) ++ (D ++ V') := by
    rw [S.smul_path,← h,List.map_append,List.map_append,act,show 131*r = 130*r + r by omega,
        seg_add]
    have z : seg f (c+r) (130*r) = M ++ C := by
      rw [show 130*r = 129*r+r by omega,seg_add]
    rw [z]; simp only [List.append_assoc]; rfl
  have bl : Blk S (M ++ C) := by
    unfold M C
    rw [← seg_add]
    exact seg_blk hf.1 _ (by unfold r; omega)
  have raw' : S.path a b = U ++ L ++ (M ++ C) ++ V := by rw [raw]; simp only [List.append_assoc]
  have one := R.exch bl new raw'
  have two' := congrArg (List.map (fun e => (sh f)⁻¹ • e)) one
  rw [← S.smul_path,inv_mul_cancel_left] at two'
  have e : w <:+: (U ++ L) ++ M ++ (C ++ V) := by
    rw [raw] at mem; simpa only [List.append_assoc] using mem
  rcases infix_three e with t|t|t
  · right
    have s : (U' ++ (M ++ C)).map (fun e => (sh f)⁻¹ • e) = U ++ (L ++ M) := by
      have eq : (L ++ M).map (fun e => sh f • e) = M ++ C := by
        have e1 : L ++ M = seg f c (130*r) := by
          rw [show 130*r = r+129*r by omega,seg_add]
        have e2 : M ++ C = seg f (c+r) (130*r) := by
          rw [show 130*r = 129*r+r by omega,seg_add]
        rw [e1,e2]
        simp only [seg,List.map_map,Function.comp_def,hf.1.sh_spec]
        congr 1; funext i; unfold r; congr 1; omega
      unfold U'
      rw [← eq,← List.map_append]
      simp [Function.comp_def]
    rw [two', List.map_append, s,← List.append_assoc]
    exact t.trans (List.prefix_append _ _).isInfix
  · left
    rw [one]
    exact t.trans ⟨U',[],by simp [List.append_assoc]⟩
  · exact (small _ hf _ t).elim

end EB
