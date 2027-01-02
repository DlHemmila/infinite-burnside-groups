import InfiniteBurnside.Odd.Frame.TailDistance

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
    {s t : Nat → G} {e k h f : Int} {ℓ m n : Line O}
namespace Scene
open Clock Tight
namespace Policy

variable (K : Policy C) [Ungapped O]

/-- When the two ends leave at different places, `2 d + 3` laps suffice to
restrict the price to those of the two ends, even before freezing. -/
theorem cut_before (lx : C.line X) (m n : C.Dir X)
    (ne : m ≠ n) (split : (tree lx).D n.e ≠ (tree lx).D n.rev.e)
    (eq : (tree lx).D m.e = (tree lx).D n.e)
    (v : Line.Agree (C.ln X) s m.e.val ((tree lx).cut m (O.d + (O.e + 4))))
    (w : Line.Agree (C.ln X) s n.e.val k) : k < (tree lx).cut m (O.d + (O.e + 4)) := by
  apply Int.lt_of_not_ge
  intro ge
  have born := (tree lx).early_birth (n:=n) split
  have j := (wait9 lx).wait m n O.d ne (Int.le_refl _) (v.symm.trans (w.mono ge))
  have off := (tree lx).off m
  have c : (tree lx).D m.e < (tree lx).cut m O.d := off
  rw [eq] at c
  exact Int.lt_irrefl _ (Int.lt_of_le_of_lt (Int.le_trans j born) c)

theorem split_price (lx : C.line X) (nz : Z ≠ X) (st : C.At Z s)
    (ds : Dep (C.ln X) s e) (n : C.Dir X)
    (de : (tree lx).D n.e = e) (dh : (tree lx).D n.rev.e = h) (ne : e ≠ h)
    (vis : Line.Agree (C.ln X) s n.e.val ((tree lx).cut n (O.d + (O.e + 4)))) :
    K.cash X Z = (C.ln X).kap 200 e ∨ K.cash X Z = (C.ln X).kap 200 h := by
  let z : C.Dest X := ⟨s,Z,nz,st⟩
  have ev : K.cash X Z = K.val lx z := K.eval lx nz st
  have dz : (tree lx).D z = e := Dep.unique (z.dep lx).choose_spec ds
  have born : (tree lx).b n ≤ (tree lx).D n.e :=
    (tree lx).early_birth (n:=n) (show (tree lx).D n.e ≠ (tree lx).D n.rev.e by omega)
  have ag : (tree lx).agree z n.e ((tree lx).cut n (O.d + (O.e + 4))) := vis
  by_cases eq : K.cash X Z = (C.ln X).kap 200 e
  · exact .inl eq
  have low := (K.gain lx nz st ds).1
  rw [← dz, ev] at eq low
  have Q := (K.good lx)
  rcases Q.trace z with a | ⟨m,r,a,b,c⟩
  · exact absurd a eq
  have a := (tree lx).mono _ _ _ _ a ((tree lx).cut_mono m (by have := K.low_ge; omega : (O.d : Int) + (O.e + 4) ≤ K.low))
  have mn : m = n := by
    by_cases same : m = n
    · exact same
    have dm : (tree lx).D ((tree lx).e m) = e := b.symm.trans dz
    have dn : (tree lx).D ((tree lx).e n) = e := de
    change (tree lx).b n ≤ (tree lx).D ((tree lx).e n) at born
    unfold NoClock.Root at r
    rcases Int.le_total ((tree lx).cut m (O.d + (O.e + 4))) ((tree lx).cut n (O.d + (O.e + 4))) with le | le
    · have j := (wait9 lx).wait m n O.d same (Int.le_refl _)
        ((tree lx).trans _ _ _ _ ((tree lx).symm _ _ _ a) ((tree lx).mono _ _ _ _ ag le))
      have off := (tree lx).off m
      change (tree lx).D ((tree lx).e _) < (tree lx).a _ + O.d * (tree lx).p _ at off
      unfold Tree.cut at j; omega
    · have j := (wait9 lx).wait n m O.d (Ne.symm same) (Int.le_refl _)
        ((tree lx).trans _ _ _ _ ((tree lx).symm _ _ _ ag) ((tree lx).mono _ _ _ _ a le))
      have off := (tree lx).off n
      change (tree lx).D ((tree lx).e _) < (tree lx).a _ + O.d * (tree lx).p _ at off
      unfold Tree.cut at j; omega
  subst m
  have u := c.trans (Q.root n r)
  change K.val lx z = max ((C.ln X).kap 200 ((tree lx).D n.e))
    ((C.ln X).kap 200 ((tree lx).D n.rev.e)) at u
  rw [de,dh] at u
  rw [dz] at eq
  rw [ev,u,Int.max_def]
  split
  · exact .inr rfl
  · exact .inl rfl

end Policy
end Scene
end Paths
