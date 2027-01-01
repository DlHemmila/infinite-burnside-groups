import Burnside381.Odd.Short.TurnD
import Burnside381.Odd.Step.Six97

/-! Recover the two prices, the six occurrences and the early departure
from the definitions in `Step`. No extra condition on the chosen slot. -/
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

variable {Y Z : Observer C} {A₀ B₀ C₀ : Point C} [Ungapped O]
local notation "p₀" => C.pt A₀.val
local notation "p₁" => C.pt B₀.val
local notation "p₂" => C.pt C₀.val

open Tight (dst)
variable [Narrow O] {K : Policy C} {h : Int} {U₀ : Point C}
local notation "p₃" => C.pt U₀.val
variable {Z₀ : Point C}

/-- Turned observers use the sign of the actual line, not the
orientation chosen for the strip. Sixteen laps force a gap of ten,
one more than the price error. -/
theorem faces (d : O.d = 6)
    (left : LeftLine 16 A₀ B₀ P Y)
    (spent : (views111 K).Spent h A₀ B₀ Y C₀) (le : P.length ≤ H.length) :
    Faces K Y A₀ B₀ C₀ H := by
  obtain ⟨L,q,V,way,st,start⟩ := left
  have order := ordered (X:=Y) (a:=A₀) (b:=B₀) (by omega) st
  have cost := (views111 K).cost Y A₀
  have cost' := (views111 K).cost Y B₀
  have price := spent.off
  change raw Y A₀ ≤ K.lap Y.1 A₀.1 ∧ K.lap Y.1 A₀.1 ≤ raw Y A₀ + (O.d+3) at cost
  change raw Y B₀ ≤ K.lap Y.1 B₀.1 ∧ K.lap Y.1 B₀.1 ≤ raw Y B₀ + (O.d+3) at cost'
  change (K.lap Y.1 A₀.1 < K.lap Y.1 B₀.1 ∧ K.lap Y.1 B₀.1 < K.lap Y.1 C₀.1) ∨
    (K.lap Y.1 C₀.1 < K.lap Y.1 B₀.1 ∧ K.lap Y.1 B₀.1 < K.lap Y.1 A₀.1) at price
  refine ⟨q,V,by omega,?_⟩
  rcases way with f|r
  · rw [f] at st
    exact .inl ⟨st.mono (by omega),by omega⟩
  · have := order.2 r
    rw [r] at st
    exact .inr ⟨st.mono (by omega),by omega,by omega⟩

/-- An early exit cannot reach even the first lap of M₂. -/
theorem too_early (d : O.d = 6) (f : Slot R w v s e U J)
    (six : Six O U J H Q a b) (pre : P.length ≤ H.length)
    (base : O.pref (a⁻¹*b) = P ++ (seg w 0 (O.d*v) ++ D))
    (missed : ¬ Rch O a P w c (v+1)) :
    ¬ H ++ M ++ J ++ U <+: O.pref (a⁻¹*c) := by
  intro hit
  have whole : Rch O a P w b (O.d*v) := ⟨_,base⟩
  have := f.late.v_pos
  obtain ⟨W,word⟩ := whole.mono (show v+1 ≤ O.d*v by rw [d];omega)
  have start : P++seg w 0 (v+1) <+: O.pref (a⁻¹*b) := ⟨W,by rw [word,List.append_assoc]⟩
  have low : H++M++J++U <+: O.pref (a⁻¹*b) := by
    unfold Six at six
    exact ⟨wpow U O.e++J++M++J++tail3 (M) J Q,by
      simp only [six,show M = U ++ wpow U O.e from rfl,tail3,List.append_assoc]⟩
  have sub : P++seg w 0 (v+1) <+: H++M++J++U := by
    rcases List.prefix_or_prefix_of_prefix start low with l|l
    · exact l
    have sz := l.length_le
    have u0 := List.length_pos_iff.mpr (O.lap_ne _ (R.cur_lap _ f.cur))
    have sum := f.len
    have eq := l.eq_of_length (by
      simp only [List.length_append,length_wpow,length_seg] at sz ⊢
      omega)
    rw [eq];simp
  obtain ⟨F,eq⟩ := sub.trans hit
  exact missed ⟨F,by rw [←eq,List.append_assoc]⟩

/-- Cut out the six centered copies, keeping both external offsets. -/
theorem extract (d : O.d = 6) (f : Slot R w v s e U J)
    (base : O.pref (a⁻¹*b) = P ++ (seg w 0 (O.d*v) ++ D)) :
    ∃ H Q, Six O U J H Q a b ∧ P.length ≤ H.length ∧ D.length ≤ Q.length := by
  have lo := f.start
  have hi := f.fit
  have eq := f.stop
  have room : e+5*v ≤ 0+↑(O.d*v) := by rw [d];omega
  refine ⟨P ++ sg w 0 s,sg w (e+5*v) (0+↑(O.d*v)) ++ D,?_,
    by rw [List.length_append];omega,by rw [List.length_append];omega⟩
  unfold Six
  rw [base,←sg_eq_seg,sg_split w lo (by omega : s ≤ 0+↑(O.d*v)),
    sg_split w (by omega : s ≤ e+5*v) room,sg_six f]
  simp only [List.append_assoc]

/-- The two one-sided cases are independent of how the opposite
turn was obtained (visible or hidden). -/
theorem left_out (d : O.d = 6) (big : 48 ≤ h)
    (fr : Framed O) (apart : NoReturn.Separated O) (three : Lost3 O)
    (fail : Fails R C A₀ B₀ U₀ Z₀ P w v D) (short : Short R w 16)
    (right : RightLine 16 A₀ B₀ D Z)
    (spent : (views111 (Policy.safePolicy C (by omega : 6 ≤ O.d))).Spent h B₀ A₀ Z C₀)
    (choice : C₀ = U₀ ∨ ∃ Y, (views111 (Policy.safePolicy C (by omega : 6 ≤ O.d))).Turned
      h 19 A₀ B₀ Y U₀ C₀) : False := by
  obtain ⟨s,e,U,J,f⟩ := from_late fail.late
  obtain ⟨H,Q,six,pre,post⟩ := extract d f fail.base
  have first := too_early d f six pre fail.base fail.left
  have rf := faces (H:=S.winv Q) d right spent (by rw [S.length_winv,S.length_winv];exact post)
  rcases choice with eq|⟨Y,tr⟩
  · subst C₀
    exact absent f d fr apart three short rf six first
  · exact turned f d fr apart three short rf six first big tr spent

end ShortD
end Paths.Scene.Measure
