import InfiniteBurnside.Odd.Frame.Align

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
variable [Ungapped O] {A₀ B₀ : G} {P D : List A} {da : Int}

/-- The observer who joins the display late. If its price for
the destination changed, it must in fact read from the first mark.
The initial contact is assumed only from the third mark. -/
theorem Slot.entry (f : Slot R w v s e U J)
    (d : 6 ≤ O.d) (short : Short R w (Policy.safePolicy C d).low) (fw : Deep O.pref O.d U)
    (clip : Clip R) (fix : z.val = fun _ => B₀)
    (a0 : Dep (C.ln X) (fun _ => A₀) da) (ahead : (T).D z < da)
    (room : s+5*v+U.length ≤ r)
    (base : O.pref (A₀⁻¹*B₀) = P ++ sg w s r ++ D)
    (len : Ends (C.ln X) B₀ (o+r+D.length))
    (in3 : Common (C.ln X) A₀ B₀ (o+(s+2*v)))
    (ne : (Policy.safePolicy C d).val hX z ≠ (C.ln X).kap 200 ((T).D z)) :
    ∃ k, k < o+s ∧ Common (C.ln X) A₀ B₀ k := by
  have read : Strip (C.ln X) z.val w (o+2*v) s (r-2*v) := by
    rw [fix]
    have p := (in3.strip len base (x:=s+2*v) (by omega)
      (by omega) (Int.le_refl _)).slide f.late.per 2
    rwa [Int.add_sub_cancel] at p
  have dg := (Policy.safePolicy C d).low_ge
  have gH : (Policy.safePolicy C d).low + (O.e + 4) ≤ (Policy.safePolicy C d).top := by
    have := (Policy.safePolicy C d).top_ge; have : O.d = O.e + 1 := rfl; omega
  obtain ⟨n,root,gates⟩ := model121.gate d hX ne
  let k := (T).cut n (O.e + 4)
  have common := clip.cut12 a0 fix ahead n ((T).mono _ _ _ _ (gates.sees (by change (O.d:Int) ≤ (Policy.safePolicy C d).low; omega) (by change ((Policy.safePolicy C d).low:Int) ≤ (Policy.safePolicy C d).top; omega)) ((T).cut_mono n (by change (O.d:Int)+(O.e+4) ≤ (Policy.safePolicy C d).low; omega)))
  have pos : k < o+2*v+s := f.gate_cut dg gH short fw read (Int.le_refl _) (by omega) root gates
  refine ⟨k,?_,common⟩
  apply Int.lt_of_not_ge
  intro bad
  have full : Strip (C.ln X) z.val w o (k-o) r := by
    rw [fix]; exact common.strip len base (by omega) (by omega) (by omega)
  have bound : k < o+2*v+(k-o-2*v) :=
    f.gate_cut dg gH short fw (full.slide f.late.per 2) (by omega) (by omega) root gates
  omega

end Paths.Scene.Measure
