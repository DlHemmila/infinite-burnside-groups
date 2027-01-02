import InfiniteBurnside.Odd.Frame.DeepBirth

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

variable {s e : Int} {U J : List A} {z u : C.Dest X}

/-- There is no current run of `g` designated laps anywhere
in the two-sided periodic display. -/
def Short (R : Ranks O) (w : Int → A) (g : Nat) : Prop :=
  ∀ V, R.Cur V → ∀ i, seg w i (g*V.length) ≠ wpow V g

/-- A completed turn visible to the observer either started before
the strip or already violates the short-run assumption. -/
theorem Short.enter {g : Nat} (short : Short R w g)
    (read : Strip (C.ln X) z.val w o l r)
    (n : C.Dir X) {k : Int} (low : (tree hX).cut n g ≤ k)
    (hi : k ≤ o+r) (ag : (tree hX).agree z (n.e) k) :
    (n.run hX).σ < o+l := by
  let ρ := n.run hX
  have esc : ρ.at (ρ.q + ↑(g*n.val.p:Nat)) ≤ k := by
    change ρ.at ρ.q + (g:Int) * n.val.p ≤ k at low
    unfold Line.Run.at at *
    omega
  apply Int.lt_of_not_ge
  intro start
  have lead : o+l ≤ ρ.at ρ.q := by
    change o+l ≤ ρ.σ at start
    have := ρ.q_ge
    unfold Line.Run.at
    omega
  have shown := read.letters ρ ag (k:=g*n.val.p) ρ.q_ge esc lead (by omega)
  apply short _ n.cur (ρ.at ρ.q-o)
  rw [n.val.length_V, ← shown, ← sg_eq_seg]
  exact n.val.sg_phase ρ.q_phase _ (by omega)

/-- If a full forward mark occurs on the common ray and the
two ends of n part by its first lap, the run of n starts before
the end of this mark. -/
theorem Strip.born (read : Strip (C.ln X) z.val w o l r)
    {m : Int} (fw : Deep O.pref O.d U)
    (mark : seg w m (O.d * U.length) = wpow U O.d)
    (n : C.Dir X) (ag : (tree hX).agree z n.e t)
    (lo : l ≤ m) (hi : m+↑(O.d*U.length) ≤ r)
    (reach : o+(m+↑(O.d*U.length)) ≤ t)
    (split : (tree hX).b n ≤ o+m+U.length) :
    (n.run hX).σ < o+m+↑(O.d*U.length) := by
  apply Int.lt_of_not_ge
  intro bad
  have mp := read.transfer (b:=n.val.rev.back) ag lo (by omega) hi reach
  have q : (C.ln X).Agree n.e.val n.rev.e.val (o+m+U.length+1) := by
    rw [n.e_rev]
    apply (n.run hX).deep_gap fw
    · obtain ⟨j,hj⟩ := mp
      refine ⟨j,fun h ge => ?_⟩
      obtain ⟨i,hi'⟩ := hj h ge
      refine ⟨i,fun a le => ?_⟩
      obtain ⟨P,T,word,len⟩ := hi' a le
      rw [sg_eq_seg,mark] at word
      exact ⟨P,T,word,len⟩
    · rwa [length_wpow]
  have := (n.b_spec hX _).mp q
  change n.b hX ≤ _ at split
  omega

end Paths.Scene.Measure
