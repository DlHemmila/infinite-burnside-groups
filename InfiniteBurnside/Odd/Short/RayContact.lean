import InfiniteBurnside.Odd.Frame.Burnside.Reading.Splice

/-! If each backward ray to c has a mark of the other directed line,
the two lines are the same up to shift. This uses the length of the
suffix after the true departure, not a distance between vertices. -/

set_option autoImplicit false
namespace Paths.Line
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {L M : Line O} {z : G} {q i j : Int} {X Y : List A}

theorem Shows.rest_drop (shown : Shows M.back L q O.d z)
    (cur : R.Cur L.V) (other : R.Cur M.V) (ne : ∀ s, ¬ Shift L M s)
    (left : L.IsRay z i X) (right : M.IsRay z j Y) : X.length < Y.length := by
  obtain ⟨T,v,read⟩ := shown.tail
  have lt := Shows.tail_lt shown.1 (fun _ h => R.no_mark_on cur other ne shown.1 h.symm)
    right v read
  obtain ⟨k,hk⟩ := read
  obtain ⟨P,f⟩ := hk k (Nat.le_refl _)
  have pref := O.pref_pref ((M.back k)⁻¹ * z)
  rw [f] at pref
  rw [(left.of_mark pref shown.1 v).2, List.length_append] at lt
  omega

theorem mutual_shows {q' : Int} (cur : R.Cur L.V) (other : R.Cur M.V)
    (p : Shows M.back L q O.d z) (p' : Shows L.back M q' O.d z) :
    ∃ s, Shift L M s := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,left⟩ := L.exists_ray z
  obtain ⟨_,_,right⟩ := M.exists_ray z
  exact Nat.lt_asymm (p.rest_drop cur other (fun s h => ne ⟨s,h⟩) left right)
    (p'.rest_drop other cur (fun s h => ne ⟨-s,h.symm⟩) right left)
end Paths.Line

namespace Paths.Scene
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Z : α} {c : G}

theorem directed_shift {L : C.Dir X} {M : C.Dir Z} {s : Int}
    (h : Line.Shift L.1 M.1 s) : L.1 = M.1 := by
  obtain ⟨Y,ly,_,a⟩ := L.2
  obtain ⟨Y',ly',_,b⟩ := M.2
  by_cases yy : Y = Y'
  · subst Y'
    rcases a with a | a <;> rcases b with b | b
    · exact a.trans b.symm
    · rw [a,b] at h
      exact False.elim (R.not_shift_rev _ s h)
    · rw [a,b] at h
      exact False.elim (R.not_shift_rev _ (-s) h.symm)
    · exact a.trans b.symm
  · have diff := C.differ Y Y' ly ly' yy
    exfalso
    rcases a with a | a <;> rcases b with b | b <;> rw [a,b] at h
    · exact diff.1 s h
    · exact diff.2 s h
    · exact diff.rev_left.1 s h
    · exact diff.rev_left.2 s h

/-- A comparison in one scene, even when the observers differ. -/
theorem directed_contact {L : C.Dir X} {M : C.Dir Z} {q q' : Int}
    (p : Line.Shows M.1.back L.1 q O.d c)
    (p' : Line.Shows L.1.back M.1 q' O.d c) : L.1 = M.1 := by
  obtain ⟨_,h⟩ := Line.mutual_shows L.cur M.cur p p'
  exact directed_shift (L:=L) (M:=M) h

end Paths.Scene
