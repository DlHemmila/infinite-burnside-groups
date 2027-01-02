import InfiniteBurnside.Odd.Short.LastLapD

/-! (5.1) in the real paths. The price change is measured by the gate rule's
three-gate rule. On the b side it must be a decrease, so an extra
line cannot be the first line. -/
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
local notation "T" => tree hX

namespace ShortD
variable [Ungapped O]
local notation "Γ₁" => Gates.Three.law (LapD.gatesAt O.e 15)
local notation "φ₁" => Line.kap (C.ln X) 200
local notation "π₁" => Gates.value (T) (Γ₁) (φ₁)

/-- Reverse entrance, with the *sign* of the price change. -/
theorem enter (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (short : Short R w 15) (fix : z.val = fun _ => b)
    {da : Int} (a0 : Dep (C.ln X) (fun _ => a) da) (ahead : (T).D z < da)
    (room : s+5*v+U.length ≤ r)
    (base : O.pref (a⁻¹*b) = P ++ sg w s r ++ D)
    (len : Ends (C.ln X) b (o+r+D.length))
    (in3 : Common (C.ln X) a b (o+(s+2*v)))
    (dep : (T).D u = (T).D z) (raised : (π₁) u < (π₁) z) :
    ∃ k, k < o+s ∧ Common (C.ln X) a b k := by
  have six : 6 ≤ O.d := by omega
  haveI := LapD.good_at (low:=15) six (by omega) hX
  have back := Gates.Short97.price_ge (φ:=φ₁) (LapD.lag_at 15 hX) u
  rw [dep] at back
  apply f.entry six _ (fr _ (R.cur_lap _ f.cur)).deep clip_rule fix a0 ahead room base len in3
  · change Gates.value (T) (LapD.gatesAt O.e (2*O.d+3)).law (φ₁) z ≠ _
    rw [show 2*O.d+3=15 by omega]
    exact Int.ne_of_gt (Int.lt_of_le_of_lt back raised)
  · change Short R w (2*O.d+3)
    rwa [show 2*O.d+3=15 by omega]

/-- The alternatives for the deciding end. In the forward case the
initial mark of X survives to c. In the reverse case we need only
initial contact from M₃, and the order of the prices. -/
def Facing (hX : C.line X) (a b c : G) (z u : C.Dest X) (s₁ s₃ : Int) : Prop :=
  (Common (C.ln X) a b s₁ ∧ ∃ q H, Str O a c (C.ln X) q O.d H) ∨
  (Common (C.ln X) a b s₃ ∧ Gates.value (tree hX) (Γ₁) (φ₁) u < Gates.value (tree hX) (Γ₁) (φ₁) z ∧
    ∃ da, Dep (C.ln X) (fun _ => a) da ∧ (tree hX).D z < da)

/-- The low display is an actual occurrence on a → c. -/
structure Display (L : Line O) (a c : G) (m : Nat) : Prop where
  showAt : ∃ q P D, L.Phase q ∧ O.pref (a⁻¹*c) = P ++ wpow L.V m ++ D ∧
    L.vtx (q + (m:Int)*L.p) * S.ev D = c

/-- A packet of geometric information for the extra line in (5.1). -/
structure Trace (hX : C.line X) (a b c : G) (z u : C.Dest X)
    (w : Int → A) (o s r t m l : Int) (n : C.Dir X) : Prop where
  suffixOn : ∃ k, k ≤ o+s ∧ Common (C.ln X) a b k
  read : Strip (C.ln X) z.val w o s r
  added : Gates.Short97.Added (tree hX) (Γ₁) (φ₁) z u m t n
  early : (n.run hX).σ < o+l
  carry : Straight R w l (t-o)
  start : ∃ k, Common (C.ln X) a c k ∧ k < (tree hX).σ n
  shown : Display n.val a c 15

theorem extra (f : Slot R w v s e U J) (d : O.d = 6) (fr : Framed O)
    (three : Lost3 O) (short : Short R w 15)
    (fix : z.val = fun _ => b) (fix' : u.val = fun _ => c)
    (room : s+5*v+U.length ≤ r)
    (base : O.pref (a⁻¹*b) = P ++ sg w s r ++ D)
    (len : Ends (C.ln X) b (o+r+D.length))
    (side : Facing hX a b c z u (o+s) (o+(s+2*v)))
    (ag : (T).agree z u t) (depart : (T).D z < t)
    (from3 : o+(s+2*v+U.length) ≤ t) (stopAt : t ≤ o+r)
    (cost : (π₁) z ≠ (π₁) u) :
    ∃ n, Trace hX a b c z u w o s r t (o+s+v+U.length) (e+v-U.length) n := by
  haveI := LapD.good_at (low:=15) (by omega : 6 ≤ O.d) (by omega) hX
  have dep := (T).dep _ _ _ ag depart
  have W := LapD.lag_at 15 hX
  have suffixOn : ∃ k, k ≤ o+s ∧ Common (C.ln X) a b k := by
    rcases side with ⟨co,_⟩|⟨co,up,da,a0,ah⟩
    · exact ⟨_,Int.le_refl _,co⟩
    obtain ⟨k,lt,part⟩ := enter f d fr short fix a0 ah room base len co dep up
    exact ⟨k,Int.le_of_lt lt,part⟩
  have read : Strip (C.ln X) z.val w o s r := by
    rw [fix]
    obtain ⟨k,h,co⟩ := suffixOn
    exact co.strip len base (Int.le_refl _) (by omega) h
  have fw := (fr _ (R.cur_lap _ f.cur)).deep
  have pos := f.start
  have stop := f.stop
  have fit := f.fit
  have nz : 0 < v := by
    have u0 := O.lap_ne _ (R.cur_lap _ f.cur)
    have : U.length ≠ 0 := fun eq => u0 (List.length_eq_zero_iff.mp eq)
    rw [d] at stop
    omega
  obtain ⟨n,g⟩ := Gates.Short97.added W ag
    (Int.le_of_lt (f.depart hX read (Int.le_refl _) (by omega))) (by omega) cost
    (fun _ born _ low hit => f.cap short fw read (Int.le_refl _) (by omega) born low hit)
  have σ := f.born6 fr d read (by omega) (by omega) n g.front g.born
  have st : ∃ k, Common (C.ln X) a c k ∧ k < (T).σ n := by
    rcases side with ⟨_,q,H,bl⟩|⟨_,up,da,a0,ah⟩
    · exact ⟨q,DecidingD.forward (hX:=hX) fix' bl n g.low d⟩
    have prev := g.prev.resolve_left (by
      have bound := Gates.Short97.price_ge (φ:=φ₁) W u
      rw [dep] at bound
      exact Int.ne_of_gt (Int.lt_of_le_of_lt bound up))
    obtain ⟨_,hit,step⟩ := prev
    exact DecidingD.successor d rfl fr three fix' a0 (dep ▸ ah) hit step
  refine ⟨n,suffixOn,read,g,by omega,read.carrier (n.run hX) n.cur g.front (by omega)
    (by omega) (by rw [d] at stop;omega) (by omega),st,?_⟩
  obtain ⟨k,co,bef⟩ := st
  obtain ⟨P',D',disp,addr⟩ := DecidingD.display (hX:=hX) fix' n g.low co
    (Int.le_trans (Int.le_of_lt bef) ((T).start n))
  exact ⟨_,P',D',(n.run hX).q_phase,disp,addr⟩

end ShortD
end Paths.Scene.Measure
