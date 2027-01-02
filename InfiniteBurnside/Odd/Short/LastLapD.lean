import InfiniteBurnside.Odd.Short.ForkD

/-! The stronger birth cut of (5.1). Using the full flank, the last
letter before lap six, rather than the last letter of the mark,
is available at the entrance of the new carrier. -/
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

theorem strong_gap (τ : ℓ.Run Y) (d : O.d = 6) (both : Both7 O.pref O.d U) {p : Int}
    (hr : ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ i₀ : Nat, ∀ i, i₀ ≤ i → ∃ P D,
      ℓ.far i (Y.rev.back j) = P ++ wpow U O.d ++ D ∧
        (P.length : Int) = ℓ.W.length + (p - ℓ.pos i))
    (late : p + ((wpow U O.d).length : Int) - U.length ≤ τ.σ) :
    ℓ.Agree Y.rev.back Y.back (p + U.length + 1) := by
  obtain ⟨j₀, hr⟩ := hr
  refine ⟨j₀ + τ.j₁ + O.d + (-(τ.s - 1)).toNat, fun j hj => ?_⟩
  obtain ⟨i₀, hr⟩ := hr j (by omega)
  refine ⟨i₀ + τ.i₁, fun i hi => ?_⟩
  obtain ⟨P, D, f, l⟩ := hr i (by omega)
  have cov : Flank U P D (ℓ.far i (Y.back j)) (Y.far j (Y.rev.back j)) := by
    apply both
    rw [show (ℓ.back i)⁻¹ * Y.back j * ((Y.back j)⁻¹ * Y.rev.back j) = (ℓ.back i)⁻¹ * Y.rev.back j by group]
    exact f
  rcases cov with ⟨x, V, Q, head, eq⟩ | ⟨V, y, Q, tail, eq⟩
  · have hf : ℓ.far i (Y.rev.back j) = P ++ U ++ [x] ++ (V ++ wpow U 4 ++ D) := by
      rw [f,d,wpow_succ U 5,wpow_succ U 4,head]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [hf, eq, show P ++ U ++ x :: Q = P ++ U ++ [x] ++ Q by simp]
    apply take_same
    rw [List.length_append,List.length_append,List.length_singleton]
    unfold Line.idx
    omega
  · exfalso
    have left : y :: (U ++ D) <:+ ℓ.far i (Y.rev.back j) := by
      refine ⟨P ++ wpow U 4 ++ V, ?_⟩
      rw [f,d,wpow_succ' U 5,wpow_succ' U 4,tail]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    have upper := LapD.last_suffix τ (by omega) (by omega) (by omega)
      (by have := Y.pos_le j; omega) left ⟨Q,eq.symm⟩
    have := τ.len i (by omega)
    rw [f] at upper
    simp only [List.length_cons, List.length_append] at upper
    omega

theorem Slot.born6 (f : Slot R w v s e U J) (fr : Framed O) (d : O.d = 6)
    (read : Strip (C.ln X) z.val w o s r)
    (hi : e+v ≤ r) (reach : o+(e+v) ≤ t)
    (n : C.Dir X) (hit : (T).agree z n.e t) (split : (T).b n ≤ o+s+v+U.length) :
    (n.run hX).σ < o+(e+v)-U.length := by
  have pow : seg w (s+v) (O.d*U.length) = wpow U O.d := by
    simpa only [Int.one_mul,f.power] using seg_per f.late.per s 1 (O.d*U.length)
  have := f.stop
  apply Int.lt_of_not_ge
  intro bad
  have mp := read.transfer (b:=n.val.rev.back) hit (show s ≤ s+v by omega)
    (show s+v ≤ s+v+↑(O.d*U.length) by omega) (by omega) (by omega)
  have q : (C.ln X).Agree n.e.val n.rev.e.val (o+(s+v)+U.length+1) := by
    rw [n.e_rev]
    apply strong_gap (n.run hX) d (fr _ (R.cur_lap _ f.cur))
    · obtain ⟨j,hj⟩ := mp
      refine ⟨j,fun h ge => ?_⟩
      obtain ⟨i,hi'⟩ := hj h ge
      refine ⟨i,fun a le => ?_⟩
      obtain ⟨P,D,word,len⟩ := hi' a le
      rw [sg_eq_seg,pow] at word
      exact ⟨P,D,word,len⟩
    · rw [length_wpow];omega
  have := (n.b_spec hX _).mp q
  change n.b hX ≤ _ at split
  omega

end Paths.Scene.Measure
