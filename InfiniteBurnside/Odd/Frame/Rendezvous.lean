import InfiniteBurnside.Odd.Frame.Entry

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
    {ℓ Y : Line O} {a b : Nat → G} {w : Int → A} {l r o t : Int} {v : Nat}

variable {A₀ B₀ Z : G} {P D U H F F' : List A} {E da db : Int}

/-- Fixed suffix on all sufficiently remote paths. -/
def TailAt (ℓ : Line O) (z : G) (D : List A) : Prop :=
  ∃ i₀ : Nat, ∀ i, i₀ ≤ i → D <:+ ℓ.far i z

theorem TailAt.thin (u : TailAt ℓ Z D) (sub : H <:+ D) : TailAt ℓ Z H := by
  obtain ⟨i,h⟩ := u
  exact ⟨i,fun j ge => sub.trans (h j ge)⟩

theorem TailAt.common (u : TailAt ℓ B₀ D) (len : Ends ℓ B₀ E)
    (s : D <:+ O.pref (A₀⁻¹*B₀)) : Common ℓ A₀ B₀ (E-D.length) := by
  obtain ⟨i,h⟩ := u
  obtain ⟨j,g⟩ := len
  refine ⟨i+j,fun k ge => ?_⟩
  obtain ⟨Q,f⟩ := h k (by omega)
  have a := g k (by omega)
  rw [←f,List.length_append] at a
  exact ⟨Q,D,f.symm,by omega,s⟩

theorem splice_start {L M Y Y' : List A} (lap : O.Lap U)
    (one : O.Pref (L ++ wpow U O.d ++ Y)) (two : O.Pref (M ++ wpow U O.d ++ Y'))
    (eq : S.ev L = S.ev M) : L = M := by
  have cross := Old.Pref.splice lap one two (Nat.le_refl _)
  have h : S.ev (L ++ wpow U O.d ++ Y') = S.ev (M ++ wpow U O.d ++ Y') := by
    simp only [S.ev_append, eq]
  have v := congrArg O.pref h
  rw [cross,two] at v
  exact List.append_cancel_right (List.append_cancel_right v)

theorem TailAt.together (lap : O.Lap U)
    (ab : O.pref (A₀⁻¹*B₀) = P ++ (wpow U O.d ++ H ++ F))
    (ax : O.pref (A₀⁻¹*Z) = P ++ (wpow U O.d ++ H ++ F'))
    (b : TailAt ℓ B₀ (wpow U O.d ++ H ++ F))
    (x : TailAt ℓ Z (wpow U O.d ++ H ++ F')) (len : Ends ℓ B₀ E) :
    ℓ.Agree (fun _ => B₀) (fun _ => Z) (E-F.length) := by
  obtain ⟨i,h⟩ := b
  obtain ⟨j,g⟩ := x
  obtain ⟨l,z⟩ := len
  refine ⟨0,fun _ _ => ⟨i+j+l,fun k ge => ?_⟩⟩
  obtain ⟨L,e⟩ := h k (by omega)
  obtain ⟨M,f⟩ := g k (by omega)
  have eq (B : G) (Q T : List A) (p : O.pref (A₀⁻¹*B) = P ++ T) (r : Q ++ T = ℓ.far k B) :
      S.ev Q = (ℓ.back k)⁻¹ * A₀ * S.ev P := by
    have e1 := congrArg S.ev p
    have e2 := congrArg S.ev r
    unfold Line.far at e2
    rw [O.ev_pref,S.ev_append] at e1
    rw [S.ev_append,O.ev_pref] at e2
    have u : S.ev Q * S.ev T = ((ℓ.back k)⁻¹ * A₀ * S.ev P) * S.ev T := by
      rw [e2,mul_assoc ((ℓ.back k)⁻¹ * A₀),←e1];group
    exact mul_right_cancel u
  have e' := ℓ.far_pref k B₀
  have f' := ℓ.far_pref k Z
  rw [←e,List.append_assoc,←List.append_assoc] at e'
  rw [←f,List.append_assoc,←List.append_assoc] at f'
  have same : L = M := splice_start lap e' f' ((eq _ _ _ ab e).trans (eq _ _ _ ax f).symm)
  subst M
  have length := z k (by omega)
  rw [←e,List.length_append,List.length_append] at length
  rw [←e,←f,←List.append_assoc L (wpow U O.d ++ H),←List.append_assoc L (wpow U O.d ++ H)]
  apply take_same
  rw [List.length_append]
  unfold Line.idx
  omega

end Paths.Scene.Measure
