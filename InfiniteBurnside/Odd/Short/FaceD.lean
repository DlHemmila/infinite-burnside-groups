import InfiniteBurnside.Odd.Short.BackD

/-! Deciding end against an actual left line. We use only the order of
the prices already in Faces and the first lap of the third mark. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
namespace Paths.Scene.Measure
open Pin SixWindow
attribute [local instance] LapD.leastModel
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b c : G} {w : Int → A} {s e r o t : Int} {v : Nat}
    {U J P D : List A} {z u : C.Dest X}
namespace ShortD
variable {B X₀ Q F H : List A} {q E : Int}
local notation "M" => wpow U O.d

/-- A front observer sees the same initial block on the two paths. -/
theorem front_both (cur : R.Cur ℓ.V) (st : Str O a b ℓ q O.d H)
    (read : O.pref (a⁻¹*b) = P ++ B ++ D)
    (le : H.length ≤ P.length) (ban : ¬OnLine R B)
    (seen : O.pref (a⁻¹*c) = P ++ B ++ F) :
    Str O a c ℓ q O.d H := by
  obtain ⟨W,e'⟩ := st.word
  rw [←List.append_assoc] at e'
  have lt : (H ++ wpow ℓ.V O.d).length < (P++B).length := by
    apply Nat.lt_of_not_ge
    intro bad
    have hi : q ≤ q+(O.d:Int)*ℓ.p := by
      have := Int.mul_nonneg (Int.natCast_nonneg O.d) (Int.natCast_nonneg ℓ.p)
      omega
    rw [← ℓ.sg_mark st.phase] at e' bad
    rw [List.length_append,List.length_append] at bad
    exact ban (fragment cur le (read.symm.trans e') bad hi)
  obtain ⟨V,m,_⟩ := prefix_cut (e'.symm.trans read) (Nat.le_of_lt lt)
  refine ⟨st.phase,⟨V++F,?_⟩,st.src⟩
  simp only [seen,m,List.append_assoc]

/-- The reverse observer keeps the last lap of the second block. -/
theorem reverse_tail (f : Slot R w v s e U J) (fr : Framed O)
    (cur : R.Cur ℓ.V) (st : Str O a b ℓ.rev q O.d H) (le : H.length ≤ P.length)
    (read : O.pref (a⁻¹*c) = P ++ M ++ J ++ M ++ F) :
    TailAt ℓ c (U ++ F) := by
  obtain ⟨k,ban⟩ := behind_misses (ℓ:=ℓ.rev) (by rw [Line.rev_V];exact R.cur_inv _ cur)
    st le f.right_barrier
  rw [Line.rev_rev] at ban
  refine ⟨k,fun i hi => ?_⟩
  have h : Flank U (P ++ M ++ J) F (O.pref (a⁻¹*ℓ.back i)) (ℓ.far i c) := by
    apply fr _ (R.cur_lap _ f.cur)
    rw [show a⁻¹ * ℓ.back i * ((ℓ.back i)⁻¹ * c) = a⁻¹*c by group]
    exact read
  rcases h with ⟨x,B,W,_,p⟩|⟨B,y,W,_,p⟩
  · exact False.elim (ban i hi ⟨x::W,by simp only [p,List.append_assoc]⟩)
  · exact ⟨W++[y],by rw [p];simp⟩

/-- Record exactly the contact used by both variants of (5.1). -/
structure Ready (hX : C.line X) (a b c : G) (z u : C.Dest X)
    (o s e : Int) (v : Nat) (U J P B : List A) : Prop where
  side : Facing hX a b c z u (o+s) (o+(s+2*v))
  diff : Gates.value (tree hX) (LapD.gatesAt O.e 15).law ((C.ln X).kap 200) z ≠
    Gates.value (tree hX) (LapD.gatesAt O.e 15).law ((C.ln X).kap 200) u
  left : (tree hX).D z < o+e+v
  tail : TailAt (C.ln X) b (wpow U O.d ++ B)
  other : ∀ F, O.pref (a⁻¹*c) = P ++ wpow U O.d ++ J ++ wpow U O.d ++ J ++ wpow U O.d ++ F →
    TailAt (C.ln X) c (wpow U O.d ++ F)

variable {Y : Observer C} {A₀ B₀ C₀ : Point C} [Ungapped O]
local notation "p₀" => C.pt A₀.val
local notation "p₁" => C.pt B₀.val
local notation "p₂" => C.pt C₀.val
local notation "l₀" => C.ln Y.val

/-- The full third mark and the first lap use the same orientation
test. In the reverse case (O) gives strict departure before M₂ ends. -/
theorem ready (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O)
    (face : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Y A₀ B₀ C₀ P)
    (base : O.pref ((p₀)⁻¹*(p₁)) = P ++ M ++ J ++ M ++ J ++ M ++ B)
    (seen : O.pref ((p₀)⁻¹*(p₂)) = P ++ M ++ J ++ M ++ J ++ U ++ F)
    (len : Ends (l₀) (p₁) (o+e+2*v+B.length)) :
    Ready Y.2 (p₀) (p₁) (p₂) (address Y B₀) (address Y C₀) o s e v U J P B := by
  have lap := R.cur_lap _ f.cur
  have cu := C.cur Y.1 Y.2
  have le := f.len
  have se := f.stop
  have le6 := le
  rw [d] at le6
  have wg : M = U ++ wpow U O.e := rfl
  have low : 2 * O.d + 3 = 15 := by omega
  let K := Policy.safePolicy C (by omega : 6 ≤ O.d)
  have kv (x : Point C) : K.val Y.property (address Y x) =
      Gates.value (tree Y.2) (LapD.gatesAt O.e 15).law ((l₀).kap 200) (address Y x) := by
    change Gates.value _ (LapD.gatesAt O.e (2 * O.d + 3)).law _ _ = _
    rw [low]
  obtain ⟨q,H,loc,⟨st,ne⟩ | ⟨st,ord,lt⟩⟩ := face
  · have head := front_both cu st (P:=P) (D:=wpow U O.e ++ J ++ M ++ B)
      (by simpa only [wg,List.append_assoc] using base) loc f.right_barrier
      (F:=wpow U O.e ++ J ++ U ++ F)
      (c:=p₂) (by simpa only [wg,List.append_assoc] using seen)
    have tb : TailAt (l₀) (p₁) (M ++ J ++ M ++ J ++ M ++ B) := by
      have h := forward cu st (D:=M ++ J ++ U) (V:=wpow U O.e ++ J ++ M ++ B)
        (by simpa only [wg,List.append_assoc] using base) loc f.right_barrier
        (Z:=p₁) (Y₀:=wpow U O.e ++ J ++ M ++ B)
        (by simpa only [wg,List.append_assoc] using base)
      simpa only [wg,List.append_assoc] using h
    have co := tb.common len (A₀:=p₀) ⟨P,by simp only [base,List.append_assoc]⟩
    rw [show o+e+2*v+B.length - ((M ++ J ++ M ++ J ++ M ++ B).length:Int) = o+s by
      simp only [List.length_append,length_wpow];omega] at co
    refine ⟨.inl ⟨co,_,_,head⟩,?_,?_,tb.thin ⟨M++J++M++J,by simp only [List.append_assoc]⟩,?_⟩
    · rw [←kv,←kv]
      exact addr_ne _ ne
    · let Z := sg w s (s+2*v)
      have ze : Z = M++J++M++J := by
        unfold Z
        have p := f.turns 2
        simpa only [wpow,List.append_nil,List.append_assoc] using p
      have ln : Ends (l₀) (p₁) (o+(s+2*v)+((M++B).length:Int)) := by
        rw [List.length_append,length_wpow]
        rwa [show o+(s+2*v)+↑(O.d*U.length+B.length) = o+e+2*v+B.length by omega]
      have rd := co.strip ln (P:=P) (w:=w) (l:=s)
        (by change _ = P ++ Z ++ _;simp only [ze,base,List.append_assoc])
        (Int.le_refl _) (by omega) (Int.le_refl _)
      have p := f.depart Y.2 (z:=address Y B₀) rd (Int.le_refl _) (by omega)
      rw [d] at se; omega
    · intro F₀ seen'
      have h := forward cu st (D:=M ++ J ++ U) (V:=wpow U O.e ++ J ++ M ++ B)
        (by simpa only [wg,List.append_assoc] using base) loc f.right_barrier
        (Z:=p₂) (Y₀:=wpow U O.e ++ J ++ M ++ F₀)
        (by simpa only [wg,List.append_assoc] using seen')
      exact h.thin ⟨M++J++M++J,by simp only [wg,List.append_assoc]⟩
  · have tb := reverse_tail f fr cu st loc (F:=J++M++B)
      (c:=p₁) (by simpa only [List.append_assoc] using base)
    have tail := tb.thin (H:=M++B) ⟨U++J,by simp only [List.append_assoc]⟩
    have co := tail.common len (A₀:=p₀) ⟨P++M++J++M++J,by simp only [base,List.append_assoc]⟩
    rw [show o+e+2*v+B.length - ((M++B).length:Int) = o+(s+2*v) by
      rw [List.length_append,length_wpow];omega] at co
    have raised := address.lt K (X:=Y) (x:=C₀) (b:=B₀) lt
    rw [kv,kv] at raised
    refine ⟨.inr ⟨co,raised,_,point_dep Y A₀,by rw [address.dep];exact order_dep ord⟩,
      Int.ne_of_gt raised,?_,tail,?_⟩
    · have early := TailAt.depart_one apart lap (point_dep Y A₀) (point_dep Y B₀)
        (Int.le_of_lt (order_dep ord)) len (P:=P++M++J++wpow U O.e)
        (by rw [List.append_assoc (P++M++J) (wpow U O.e) U, ←show M = wpow U O.e ++ U from wpow_succ' U O.e];simp only [base,List.append_assoc]) tb
      rw [address.dep]
      simp only [List.length_append,length_wpow] at early
      omega
    · intro F₀ seen'
      have h := reverse_tail f fr cu st loc (F:=J++M++F₀)
        (c:=p₂) (by simpa only [List.append_assoc] using seen')
      exact h.thin ⟨U++J,by simp only [List.append_assoc]⟩

end ShortD
end Paths.Scene.Measure
