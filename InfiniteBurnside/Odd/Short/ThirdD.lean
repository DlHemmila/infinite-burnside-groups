import InfiniteBurnside.Odd.Short.FaceD

/-! (5.1), both alternatives. No initial agreement or equality of
departures is needed as an input. -/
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

variable {Y : Observer C} {A₀ B₀ C₀ : Point C} [Ungapped O]
local notation "p₀" => C.pt A₀.val
local notation "p₁" => C.pt B₀.val
local notation "p₂" => C.pt C₀.val
local notation "l₀" => C.ln Y.val

theorem third (f : Slot R w v s e U J) (room : e+2*v ≤ r)
    (base : O.pref (a⁻¹*b) = P ++ sg w s r ++ D) :
    O.pref (a⁻¹*b) = P ++ M ++ J ++ M ++ J ++ M ++ (sg w (e+2*v) r ++ D) := by
  have := f.stop
  have two := f.turns 2
  have mk : sg w (s+2*v) (e+2*v) = M := by
    rw [sg_per f.late.per s e 2, f.stop,sg_eq_seg,f.power]
  rw [base,sg_split w (by omega : s ≤ e+2*v) room,
    sg_split w (by omega : s ≤ s+2*v) (by omega : s+2*v ≤ e+2*v),mk]
  rw [show sg w s (s+2*v) = M++J++M++J by simpa only [wpow,List.append_nil,List.append_assoc] using two]
  simp only [List.append_assoc]

/-- If c→b misses the last lap, cut o→b at c. -/
theorem initial (fr : Framed O) (cu : O.Lap U)
    (tail : TailAt ℓ b (M++B)) (endB : Ends ℓ b (E+((M++B).length:Int)))
    (off : ¬ U ++ B <:+ O.pref (c⁻¹*b)) :
    ℓ.Agree (fun _ => b) (fun _ => c) (E+U.length) := by
  obtain ⟨i,h⟩ := tail
  obtain ⟨j,sizes⟩ := endB
  refine ⟨0,fun _ _ => ⟨i+j,fun k ge => ?_⟩⟩
  obtain ⟨K,e⟩ := h k (by omega)
  have sz := sizes k (by omega)
  rw [←e,List.length_append] at sz
  have cut : Flank U K B (ℓ.far k c) (O.pref (c⁻¹*b)) := by
    apply fr _ cu
    rw [show (ℓ.back k)⁻¹*c*(c⁻¹*b) = (ℓ.back k)⁻¹*b by group]
    rw [List.append_assoc]
    exact e.symm
  rcases cut with ⟨x,V,Q,_,g⟩|⟨V,y,Q,_,g⟩
  · rw [←e,g,show M = U ++ wpow U O.e from rfl,List.append_assoc U,
      ←List.append_assoc K]
    apply take_same
    rw [List.length_append]
    unfold Line.idx
    omega
  · exact False.elim (off ⟨Q++[y],by rw [g];simp⟩)

theorem no_third (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (face : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Y A₀ B₀ C₀ P)
    (base : O.pref ((p₀)⁻¹*(p₁)) = P ++ sg w s r ++ D)
    (room : s+5*v+U.length ≤ r) :
    ¬ P ++ M ++ J ++ M ++ J ++ M <+: O.pref ((p₀)⁻¹*(p₂)) := by
  rintro ⟨F,h⟩
  have := f.fit
  have := f.start
  have := f.stop
  have hi : e+2*v ≤ r := by omega
  obtain ⟨E,sz⟩ := ends_at (l₀) (p₁)
  let o := E-r-D.length
  let B := sg w (e+2*v) r ++ D
  have len : Ends (l₀) (p₁) (o+e+2*v+B.length) := by
    have := length_sg w hi
    rwa [show o+e+2*v+B.length = E by unfold B o;rw [List.length_append];omega]
  have b3 := third f hi base
  have seen : O.pref ((p₀)⁻¹*(p₂)) = P ++ M ++ J ++ M ++ J ++ U ++ (wpow U O.e ++ F) := by
    simp only [←h,show M = U ++ wpow U O.e from rfl,List.append_assoc]
  have setup := ready f d fr apart face b3 seen len
  have ag := TailAt.together (ℓ:=l₀) (A₀:=p₀) (B₀:=p₁) (Z:=p₂)
    (P:=P++M++J++M++J) (F:=B) (F':=F) (H:=[]) (R.cur_lap _ f.cur)
    (by simp only [List.append_nil,←List.append_assoc];exact b3)
    (by simp only [List.append_nil,←List.append_assoc];exact h.symm)
    (by rw [List.append_nil];exact setup.tail)
    (by rw [List.append_nil];exact setup.other F h.symm) len
  rw [show o+e+2*v+B.length-B.length=o+e+2*v by omega] at ag
  have dep := setup.left
  have eq := f.stop
  rw [d] at eq
  have vp := f.late.v_pos
  obtain ⟨n,tr⟩ := extra f d fr three short rfl rfl room base
    (o:=o) (by rwa [show o+r+D.length=E by unfold o;omega]) setup.side
    (t:=o+e+2*v) ag (by omega) (by omega) (by omega) setup.diff
  exact Int.lt_irrefl _ (tr.limit f)

/-- The complete short-run alternative, including the suffix on E→b. -/
theorem first_third (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (apart : NoReturn.Separated O) (three : Lost3 O) (short : Short R w 15)
    (face : Faces (Policy.safePolicy C (by omega : 6 ≤ O.d)) Y A₀ B₀ C₀ P)
    (base : O.pref ((p₀)⁻¹*(p₁)) = P ++ sg w s r ++ D)
    (room : s+5*v+U.length ≤ r)
    (seen : O.pref ((p₀)⁻¹*(p₂)) = P ++ M ++ J ++ M ++ J ++ U ++ F)
    (off : ¬ U ++ (sg w (e+2*v) r ++ D) <:+ O.pref ((p₂)⁻¹*(p₁))) :
    ∃ o n, Ends (l₀) (p₁) (o+r+D.length) ∧
      Trace Y.2 (p₀) (p₁) (p₂) (address Y B₀) (address Y C₀) w o s r
        (o+(s+2*v)+U.length) (o+s+v+U.length) (e+v-U.length) n ∧
      TailAt n.val (p₁) (U++(sg w (e+v) r++D)) := by
  have := f.fit
  have := f.start
  have := f.stop
  have hi : e+2*v ≤ r := by omega
  obtain ⟨E,sz⟩ := ends_at (l₀) (p₁)
  let o := E-r-D.length
  let B := sg w (e+2*v) r ++ D
  have len : Ends (l₀) (p₁) (o+e+2*v+B.length) := by
    have := length_sg w hi
    rwa [show o+e+2*v+B.length = E by unfold B o;rw [List.length_append];omega]
  have ln : Ends (l₀) (p₁) (o+r+D.length) := by
    rwa [show o+r+D.length = E by unfold o;omega]
  have setup := ready f d fr apart face (third f hi base) seen len
  have ag := initial (E:=o+(s+2*v)) fr (R.cur_lap _ f.cur) setup.tail
    (by change Ends (l₀) (p₁) (o+(s+2*v)+((M++B).length:Int))
        rw [List.length_append,length_wpow]
        rwa [show o+(s+2*v)+↑(O.d*U.length+B.length) = o+e+2*v+B.length by omega]) off
  have dep := setup.left
  have vp := f.late.v_pos
  obtain ⟨n,tr⟩ := extra f d fr three short rfl rfl room base ln setup.side
    (t:=o+(s+2*v)+U.length) ag (by omega) (by omega) (by omega) setup.diff
  exact ⟨o,n,ln,tr,tr.back f d fr rfl base ln (by omega) (by omega)⟩

end ShortD
end Paths.Scene.Measure
