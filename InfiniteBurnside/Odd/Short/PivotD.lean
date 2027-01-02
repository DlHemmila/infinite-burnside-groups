import InfiniteBurnside.Odd.Short.AxisD

/-! Pivot comparison. We need not prove the bound of fifteen in
(5.3), 1. The departure bound gives a cap of 24, and 34 − 25 − 3 = 6.
The other direction uses the five-lap cap as in (5.2). -/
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

theorem pick_pivot (d : O.d = 6) (big : 46 ≤ h)
    (turn : (views111 K).Turned h 18 A₀ B₀ Y U₀ C₀) :
    ∃ L q H, C.Way Y.1 L ∧ Str O (p₀) (p₂) L q 34 H ∧
      LikeEnd O L.rev (p₀) (p₁) (p₃) ∧ LikeEnd O L (p₀) (p₁) (p₂) := by
  have far : h+1-((O.d:Int)+3) ≤ dst (raw Y C₀) (raw Y A₀) := turn.finish.raw_far
  obtain ⟨L,k,B,w,st⟩ := wide_laps (X:=Y) (a:=A₀) (b:=C₀) (k:=34) (by omega)
    (by unfold dst at *;omega)
  refine ⟨L,k,B,w,st,?_⟩
  have order := ordered (X:=Y) (a:=A₀) (b:=C₀) (by omega) st
  have arms : (raw Y U₀ + (O.d + 4) ≤ min (raw Y A₀) (raw Y B₀) ∧
      max (raw Y A₀) (raw Y B₀) + (O.d + 4) ≤ raw Y C₀) ∨
      (raw Y C₀ + (O.d + 4) ≤ min (raw Y A₀) (raw Y B₀) ∧
      max (raw Y A₀) (raw Y B₀) + (O.d + 4) ≤ raw Y U₀) := by
    have ac := turn.across
    change (_ ∧ _) ∨ (_ ∧ _) at ac
    simpa only [Reading.Views.Across,views111,Int.add_assoc] using turn.across
  have ends (x : Point C) :
      (max (raw Y A₀) (raw Y B₀) + (O.d + 4) ≤ raw Y x →
        LikeEnd O (C.ln Y.1) (p₀) (p₁) (C.pt x.1)) ∧
      (raw Y x + (O.d + 4) ≤ min (raw Y A₀) (raw Y B₀) →
        LikeEnd O (C.ln Y.1).rev (p₀) (p₁) (C.pt x.1)) := by
    constructor
    · intro high
      rcases Beyond.shared (X:=Y) (a:=A₀) (b:=B₀) (t:=x) (.inr high) with ⟨_,s⟩|⟨lt,_⟩
      · exact s.like
      · omega
    · intro low
      rcases Beyond.shared (X:=Y) (a:=A₀) (b:=B₀) (t:=x) (.inl low) with ⟨lt,_⟩|⟨_,s⟩
      · omega
      · exact s.like
  rcases w with e|e
  · have := order.1 e
    rw [e]
    exact ⟨(ends U₀).2 (by omega),(ends C₀).1 (by omega)⟩
  · have := order.2 e
    rw [e,Line.rev_rev]
    exact ⟨(ends U₀).1 (by omega),(ends C₀).2 (by omega)⟩

/-- An interval of 25 whole phases would put the two base
departures at least 19 apart. The pivot has at most 18. -/
theorem cap25 (d : O.d = 6)
    (narrow : dst (raw Y A₀) (raw Y B₀) ≤ 18)
    (way : C.Way Y.1 ℓ) (st : Str O (p₀) (p₂) ℓ q 34 H)
    (off : ¬ B <+: O.pref ((p₀)⁻¹*(p₂))) (base : B <+: O.pref ((p₀)⁻¹*(p₁)))
    (seen : B <+: O.pref ((p₀)⁻¹*a)) :
    ¬ Head H ℓ.V (O.pref ((p₀)⁻¹*a)) 25 := by
  intro long
  have t := st.mono (show 25 ≤ 34 by decide)
  obtain ⟨F,word⟩ := t.word
  have ac : H ++ wpow ℓ.V 25 <+: O.pref ((p₀)⁻¹*(p₂)) := ⟨F,by rw [word,List.append_assoc]⟩
  rcases List.prefix_or_prefix_of_prefix seen long with large|small
  · exact off (large.trans ac)
  obtain ⟨W,eq⟩ := small.trans base
  have run : Str O (p₀) (p₁) ℓ q 25 H := ⟨t.phase,⟨W,by rw [←eq,List.append_assoc]⟩,t.src⟩
  have le := ordered (X:=Y) (a:=A₀) (b:=B₀) (by omega) run
  unfold dst at narrow
  rcases way with e|e
  · have := le.1 e;omega
  · have := le.2 e;omega

theorem pivot_shows (d : O.d = 6) (fr : Framed O) (three : Lost3 O)
    (narrow : dst (raw Y A₀) (raw Y B₀) ≤ 18)
    (way : C.Way Y.1 ℓ) (st : Str O (p₀) (p₂) ℓ q 34 H)
    (off : ¬ B <+: O.pref ((p₀)⁻¹*(p₂))) (base : B <+: O.pref ((p₀)⁻¹*(p₁)))
    {N : Line O} (tail : TailAt N (p₀) (S.winv B)) :
    ∃ j, Line.Shows N.back ℓ j O.d (p₂) := by
  have law := fr _ ℓ.lapV
  rw [d] at law
  obtain ⟨D,word⟩ := st.word
  have addr := Line.end_of st.phase word st.src
  obtain ⟨i₀,see⟩ := tail
  refine ⟨q+28*ℓ.p,st.phase.add _,i₀,fun i ge => ?_⟩
  have cap := cap25 (A₀:=A₀) (B₀:=B₀) (C₀:=C₀) d narrow way st off base
    ((tail_head (g:=N.back i)).mp (see i ge))
  have cut : O.pref ((p₀)⁻¹*N.back i * ((N.back i)⁻¹*(p₂))) = H ++ wpow ℓ.V 34 ++ D := by
    rw [show (p₀)⁻¹*N.back i * ((N.back i)⁻¹*(p₂)) = (p₀)⁻¹*(p₂) by group,word,List.append_assoc]
  obtain ⟨P,e⟩ := (outside (i:=25) (j:=6) law (three _ ℓ.lapV ⟨_,_,ℓ.crossV⟩)
    cut (by decide) (by decide) (by decide)).resolve_left cap
  refine ⟨P,D,by rw [d,List.append_assoc];exact e.symm,?_⟩
  rw [d,show q+28*(ℓ.p:Int)+((6:Nat):Int)*ℓ.p=q+((34:Nat):Int)*ℓ.p by omega]
  exact addr

end ShortD
end Paths.Scene.Measure
