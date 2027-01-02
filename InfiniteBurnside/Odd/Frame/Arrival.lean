import InfiniteBurnside.Odd.Frame.Creek

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ridge
variable {α : Type} {P : Space α}
namespace Motion
variable {g f : Motion P} {X Y Z U V : α} {i j : Int}

def L (g : Motion P) (Y X : α) (i : Int) := P.D Y (g.f (-1) Y) (g.f i X)
def R (g : Motion P) (Y X : α) (i : Int) := P.D Y (g.f 1 Y) (g.f i X)

theorem through (ne : ¬ g.Rel X Y) (i : Int) :
    g.angle Y ≤ g.L Y X i + g.R Y X i := by
  have := P.tri Y (g.f (-1) Y) (g.f i X) (g.f 1 Y)
    (fun e => ne ⟨i,e.symm⟩)
  rw [P.sym Y (g.f i X)] at this
  exact this

theorem before (g : Motion P) (Y X : α) (i : Int) :
    g.L Y X i = P.D (g.f 1 Y) Y (g.f (i+1) X) := by
  unfold L
  rw [←g.dist 1, g.add,g.add,show 1+(-1:Int) = 0 by omega,g.zero,Int.add_comm 1 i]

theorem after (g : Motion P) (Y X : α) (i : Int) :
    g.R Y X (i+1) = P.D (g.f (-1) Y) Y (g.f i X) := by
  unfold R
  rw [←g.dist (-1),g.add,g.add,show -1+(1:Int) = 0 by omega,
    g.zero,show -1+(i+1) = i by omega]

theorem arrive (h : P.H < g.angle Y) (ne : ¬ g.Rel X Y) :
    ∃ i : Int, i ≤ 0 ∧ g.L Y X i = 0 := by
  have := P.pos
  have := P.room
  have high : 4*P.u < g.angle Y := by omega
  apply Classical.byContradiction
  intro no
  have noL (i : Int) (hi : i ≤ 0) : g.L Y X i ≠ 0 := fun a => no ⟨i,hi,a⟩
  have r4 (i : Int) (hi : i ≤ 0) : g.R Y X i ≤ 4*P.u := by
    apply Int.le_of_not_gt
    intro k
    apply noL (i-1) (by omega)
    rw [before,show i-1+1 = i by omega]
    exact P.pin _ _ _ k
  have r2 (i : Int) (hi : i ≤ -1) : g.R Y X i ≤ 2*P.u := by
    have := through ne (i+1)
    have := r4 (i+1) (by omega)
    apply Int.le_of_not_gt
    intro k
    have m := P.weak _ _ _ (show 2*P.u < P.D Y (g.f 1 Y) (g.f i X) from k)
    have e := before g Y X (i-1)
    rw [show i-1+1 = i by omega] at e
    have := r4 (i-1) (by omega)
    have := through ne (i-1)
    omega
  have r1 (i : Int) (hi : i ≤ -2) : g.R Y X i < P.u := by
    have := through ne (i-1)
    have := r2 (i-1) (by omega)
    have l : 2*P.u < g.L Y X (i-1) := by omega
    have a := after g Y X (i-1)
    rw [show i-1+1 = i by omega] at a
    rw [a]
    exact P.weak _ _ _ l
  have r0 (i : Int) (hi : i ≤ -3) : g.R Y X i = 0 := by
    have := through ne (i-1)
    have := r1 (i-1) (by omega)
    have l : 4*P.u < g.L Y X (i-1) := by omega
    have a := after g Y X (i-1)
    rw [show i-1+1 = i by omega] at a
    rw [a]
    exact P.pin _ _ _ l
  obtain ⟨xs,q⟩ := P.finite Y X
  apply no_stream xs (fun k => g.f (↑k+3) Y)
  · intro a b eq
    have := distinct high eq
    omega
  intro k
  apply q
  let i : Int := -(↑k+3)
  have s := one_side high (show i < 0 by unfold i; omega)
  have t := r0 i (by unfold i;omega)
  have ay := through ne i
  rw [←g.dist i,g.add,show i + (↑k+3) = 0 by unfold i;omega,g.zero,
    ← Space.extR s.2 (next_ne high).2 s.1]
  change P.H < g.L Y X i
  omega
end Motion
end Ridge
