import Burnside381.Odd.Frame.Clip

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

open NoClock
variable {s e : Int} {U J : List A} {z u : C.Dest X}
local notation "T" => tree hX

/-- A visible low gate crosses the reference after at most `2 e`
aligned laps. The other endpoint is arbitrary beyond the departure.
Only Clip uses inheritance from the preceding rank. -/
theorem Clip.cut12 (clip : Clip R)
    {A₀ B₀ : G} {da : Int} (a0 : Dep (C.ln X) (fun _ => A₀) da)
    (fix : z.val = fun _ => B₀) (ahead : (T).D z < da)
    (n : C.Dir X) (hit : (T).agree z n.e ((T).cut n (O.d + 2 * O.e))) :
    Common (C.ln X) A₀ B₀ ((T).cut n (2 * O.e)) := by
  let ℓ := C.ln X
  let ρ := n.run hX
  let db := (T).D z
  have dep : Dep ℓ z.val db := (z.dep hX).choose_spec
  rw [fix] at dep
  obtain ⟨j,h⟩ := a0
  obtain ⟨j',h'⟩ := dep
  obtain ⟨lA,ra⟩ := h j (Nat.le_refl _)
  obtain ⟨lB,rb⟩ := h' j' (Nat.le_refl _)
  obtain ⟨ia,fa⟩ := ra.reads
  obtain ⟨ib,fb⟩ := rb.reads
  let q := ρ.q
  let k := q + ((2*O.e+O.d:Nat):Int)*n.val.p
  have q0 : ρ.s ≤ q := ρ.q_ge
  have k0 : q ≤ k := by have : (0:Int) ≤ ((2*O.e+O.d:Nat):Int)*n.val.p := Int.mul_nonneg (by omega) (by omega)
                        unfold k;omega
  have h19 : ρ.at k = (T).cut n (O.d + 2 * O.e) := by
    change ρ.at k = ρ.at q + ((O.d:Int)+2*O.e)*n.val.p
    unfold Line.Run.at k
    rw [Int.natCast_add,Int.add_mul,Int.add_mul,Int.natCast_mul]
    change _ = _ + (_ + 2*(O.e:Int)*n.val.p)
    have : ((2:Nat):Int) = 2 := rfl
    rw [this]
    omega
  obtain ⟨jr,m⟩ := ρ.read (Int.le_trans q0 k0) (s:=z.val) hit (Int.le_of_eq h19)
  obtain ⟨ir,g⟩ := m jr (Nat.le_refl _)
  have timed : db < ρ.at q + O.d*(n.val.p:Int) := by
    have small : (T).D n.e < (T).cut n (T).d := (T).off n
    have b : (T).D n.e < (T).cut n (O.d + 2 * O.e) :=
      Int.lt_of_lt_of_le small ((T).cut_mono n (by change (O.d:Int) ≤ O.d + 2*O.e; omega))
    unfold db
    rw [(T).dep _ _ _ ((T).symm _ _ _ hit) b]
    change (T).D n.e < ρ.at q + (O.d:Int)*n.val.p at small
    exact small
  refine ⟨ia+ib+ir+ρ.i₁,fun i hi => ?_⟩
  obtain ⟨_,fi⟩ := fa i (by omega)
  obtain ⟨early,fj⟩ := fb i (by omega)
  obtain ⟨D,word⟩ := g i (by omega)
  let P := ρ.U i ++ sg n.val.lab ρ.s q
  have psize : (P.length:Int) = ℓ.W.length+(ρ.at q-ℓ.pos i) := by
    have len := ρ.len i (by omega)
    unfold P
    rw [List.length_append,Int.natCast_add,length_sg _ q0]
    unfold Line.Run.at ℓ
    omega
  rw [fix,sg_split n.val.lab q0 k0,n.val.sg_phase (q:=q) (hi:=k) ρ.q_phase (2*O.e+O.d) rfl,
    ← List.append_assoc] at word
  change ℓ.far i B₀ = P ++ wpow n.val.V (2*O.e+O.d) ++ D at word
  let Z := O.pref (A₀⁻¹*B₀)
  have base : O.Pref (P ++ wpow n.val.V (2*O.e+O.d) ++ D) := word ▸ ℓ.far_pref i B₀
  have e : S.ev (P ++ wpow n.val.V (2*O.e+O.d) ++ D) = S.ev (ℓ.far i A₀) * S.ev Z := by
    rw [←word];unfold Line.far Z;rw [O.ev_pref,O.ev_pref,O.ev_pref];group
  rcases clip _ n.cur P D _ _ base (ℓ.far_pref i A₀) (O.pref_pref _) e with pre|post
  · exfalso
    have len : ℓ.W.length + (db-ℓ.pos i) < ((P++wpow n.val.V O.d).length:Int) := by
      rw [List.length_append,length_wpow,n.val.length_V]; omega
    have eq : ℓ.far i B₀ = P ++ wpow n.val.V O.d ++ (wpow n.val.V (2*O.e) ++ D) := by
      rw [word,←List.append_assoc,List.append_assoc P (wpow n.val.V O.d),←wpow_add,Nat.add_comm O.d]
    cases lB with
    | nil =>
      have g1 := congrArg List.length (eq.symm.trans fj)
      simp only [List.length_append,List.length_nil] at g1 len
      have := length_sg ℓ.lab early
      omega
    | cons x lB =>
      exact missed_start i lA da db ahead fi eq fj (rb.stop x lB rfl) early len pre
  · refine ⟨P ++ wpow n.val.V (2*O.e),wpow n.val.V O.d ++ D,?_,?_,post⟩
    · rw [word,←List.append_assoc,List.append_assoc P (wpow n.val.V (2*O.e)),←wpow_add]
    · rw [List.length_append,length_wpow,n.val.length_V]
      change ((_ + 2*O.e * n.val.p:Nat):Int) = ℓ.W.length+(ρ.at q+2*O.e*n.val.p-ℓ.pos i)
      rw [Int.natCast_add,Int.natCast_mul,Int.natCast_mul]
      have : ((2:Nat):Int) = 2 := rfl
      rw [this]
      omega

end Paths.Scene.Measure
