import InfiniteBurnside.Even.Strict

/-! A repeated marked block with a moving translate gives a
nonempty fundamental interval. No order of the two marks is assumed. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {g : G} {a b : G} {B : List S.E}

theorem recurrence {A L : List S.E} (W : ℕ → List S.E)
    (diff : B ≠ B.map (fun e => g • e))
    (eq : ∀ i, A ++ (B ++ W (i+1)) = L ++ (B ++ W i).map (fun e => g • e)) :
    ∃ D : List S.E, 0 < D.length ∧ ∀ i, Tiling.laps g D i <+: B ++ W i := by
  have law (i : ℕ) : A.length + (W (i+1)).length = L.length + (W i).length := by
    have t := congrArg List.length (eq i)
    simp only [List.length_append,List.length_map] at t
    omega
  have order : A.length ≤ L.length := by
    by_contra! bad
    have drop (k : ℕ) : (W k).length+k ≤ (W 0).length := by
      induction k with
      | zero => simp
      | succ k ih => have := law k; omega
    have := drop ((W 0).length+1)
    omega
  have sub : A <+: L ++ (B ++ W 0).map (fun e => g • e) := ⟨_,eq 0⟩
  obtain ⟨D,rfl⟩ := List.prefix_of_prefix_length_le sub (List.prefix_append _ _) order
  have cut (k : ℕ) : B ++ W (k+1) = D ++ (B ++ W k).map (fun e => g • e) := by
    have e := eq k
    rw [List.append_assoc] at e
    exact List.append_cancel_left e
  refine ⟨D,?_,?_⟩
  · apply List.length_pos_iff.mpr
    intro h
    have t := cut 0
    rw [h,List.nil_append,List.map_append] at t
    have e := congrArg (List.take B.length) t
    apply diff
    simpa [List.take_append_of_le_length] using e
  intro i
  induction i with
  | zero => simp [Tiling.laps]
  | succ k ih =>
    obtain ⟨U,u⟩ := ih
    rw [cut,Tiling.laps,← u,List.map_append]
    exact ⟨_,List.append_assoc _ _ _⟩

theorem anchor_recur (R : Rules S n) (block : Blk S B)
    (diff : B ≠ B.map (fun e => g • e)) (prev : B <:+: S.path (g⁻¹*a) b)
    (hit : ∀ k : ℕ, B <:+: S.path a (g^k*b)) :
    ∃ D : List S.E, 0 < D.length ∧ ∀ k, Tiling.laps g D k <:+: S.path a (g^k*b) := by
  obtain ⟨A,V,h⟩ := hit 0
  have common (i : ℕ) : ∃ w, S.path a (g^i*b) = A ++ B ++ w := by
    obtain ⟨u,v,e⟩ := hit i
    exact ⟨v,R.exch block h.symm e.symm⟩
  choose W hw using common
  obtain ⟨U,J,p⟩ := prev
  let L := U.map (fun e => g • e)
  let C := B.map (fun e => g • e)
  have hc : Blk S C := by
    obtain ⟨f,c,m,hf,rfl,l⟩ := block
    refine ⟨g • f,c,m,hf.smul _,?_,by rwa [per_smul]⟩
    simp [C,seg,Function.comp_def]
  have h1 : S.path a (g*b) = L ++ C ++ J.map (fun e => g • e) := by
    have h1 := S.smul_path g (g⁻¹*a) b
    rw [mul_inv_cancel_left,← p,List.map_append,List.map_append] at h1
    exact h1
  have eq (i : ℕ) : A ++ (B ++ W (i+1)) = L ++ (B ++ W i).map (fun e => g • e) := by
    have h2 := S.smul_path g a (g^i*b)
    rw [hw,List.map_append,List.map_append] at h2
    have e := R.exch hc h1 h2
    rw [← mul_assoc,← pow_succ',hw,List.append_assoc,List.append_assoc] at e
    rw [List.map_append]
    exact e
  obtain ⟨D,len,cycle⟩ := recurrence W diff eq
  refine ⟨D,len,fun i => ?_⟩
  rw [hw,List.append_assoc]
  apply (cycle i).isInfix.trans
  exact ⟨A,[],by simp⟩

theorem clear_map (h : (rot R hn).Cln (.inl a) (.inl b)) (bl : Blk S B) (p : B <:+: S.path a b) :
    (newS R hn).path a b = ((S.path a b).map NE.old).map (Orb.mk _) := by
  have hb : HB S (S.path a b) := ⟨B,bl,p⟩
  have gd : Gd (Sum.inl a : OO S) (.inl b) (S.path a b) := by
    refine ⟨?_,hb⟩
    intro ε η
    refine ⟨0,?_⟩
    intro i _
    change T (S := S) (.pt a) (.pt b) _ = _
    rw [T_pt,zero_add,gz_nn _ (by omega),Int.toNat_natCast]
  have pos : B ≠ [] := by
    obtain ⟨f,c,m,hf,rfl,l⟩ := bl
    intro e
    have := congrArg List.length e
    rw [length_seg,List.length_nil] at this
    have := hf.pos; omega
  have ne : (Sum.inl a : OO S) ≠ .inl b := by
    intro e
    have := p.length_le
    rw [Sum.inl.inj e,S.path_self,List.length_nil] at this
    exact (Nat.not_le.mpr (List.length_pos_iff.mpr pos)) this
  have mx : Mx (Sum.inl a : OO S) (.inl b) (S.path a b) := by
    refine ⟨gd,?_,?_⟩
    · intro e t
      obtain ⟨c,k⟩ := t.1 true true
      have := (pl_infix (a := a) (b := b) (List.cons_ne_nil _ _) k).length_le
      simp at this
    intro e t
    obtain ⟨c,k⟩ := t.1 true true
    have := (pl_infix (a := a) (b := b) (l := S.path a b ++ [e]) (by simp) k).length_le
    simp at this
  have no : ∀ Z, ¬ (rot R hn).Tie (.inl a) (.inl b) Z := by
    rintro Z ⟨z,l,r,e⟩
    exact (h Z z l r).ne e
  change qpath R hn a b = _
  rw [qpath_eq R hn (h.tight _),RR_none R hn no,jt_mx _ R ne mx]
  simp only [mid,lft,rgt,List.nil_append,List.append_nil]
end EB
