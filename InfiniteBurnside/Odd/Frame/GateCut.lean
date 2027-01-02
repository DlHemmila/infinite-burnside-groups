import InfiniteBurnside.Odd.Frame.NoEscape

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
variable {g H : Nat}

/-- In the second alternative the second run must start after
`d + 3` laps of the first. Indeed the first `g` are visible
on both rays and otherwise the two lines share a full mark. -/
theorem second_start (dg : O.d + (O.e + 4) ≤ g) (gH : g + (O.e + 4) ≤ H)
    {n m : C.Dir X} (ne : m ≠ n) (born : (T).cut n g ≤ (T).b m)
    (back : (T).agree m.rev.e n.e ((T).cut n H)) :
    (T).cut n (O.e + 4) < (m.run hX).σ := by
  have link : (T).agree n.e m.e ((T).cut n g) := by
    apply (T).symm
    apply (T).trans _ m.rev.e _ _ ((T).birth _ _ |>.mpr born)
    exact (T).mono _ _ _ _ back ((T).cut_mono n (by omega))
  apply Int.lt_of_not_ge
  intro le
  apply (T).only n m _ (O.e + 4) (Ne.symm ne) link (by omega) le
  exact (T).cut_mono n (by change (O.e : Int) + 4 + O.d ≤ g; omega)

theorem Slot.gate_cut (dg : O.d + (O.e + 4) ≤ g) (gH : g + (O.e + 4) ≤ H) (f : Slot R w v s e U J) (short : Short R w g)
    (fw : Deep O.pref O.d U)
    (read : Strip (C.ln X) z.val w o l r) (entry : l ≤ s)
    (room : s+3*v+U.length ≤ r)
    {n : C.Dir X} (root : Root (T) n) (gates : TwoGates (T) g H n z) :
    (T).cut n (O.e + 4) < o+l := by
  have dl (m : C.Dir X) : (T).cut m (T).d ≤ (T).cut m g := (T).cut_mono m (by change (O.d : Int) ≤ g; omega)
  have lh (m : C.Dir X) : (T).cut m g ≤ (T).cut m H := (T).cut_mono m (by omega)
  have ag := gates.sees (by change (O.d : Int) ≤ g; omega) (by omega)
  have past : (T).D n.e < (T).cut n g := Int.lt_of_lt_of_le ((T).off n) (dl n)
  have dep : (T).D n.e = (T).D z :=
    ((T).dep _ _ _ ((T).symm _ _ _ ag) past).symm
  have b : (T).b n ≤ o+s+v+U.length := by
    have cap := f.depart hX read entry (by omega)
    exact Int.le_trans root (Int.le_trans (Int.le_of_eq dep) (Int.le_of_lt cap))
  apply Int.lt_of_not_ge
  intro bad
  rcases gates with hi'|⟨m,diff,born,lt,back,showing⟩
  · have cap := f.cap short fw read entry room b
      (lh n) hi'
    exact short.high read n gH hi' bad (by omega)
  · have mh := Int.le_trans (Int.le_of_lt ((T).early m)) (dl m)
    have meet : (T).agree z n.e ((T).b m) :=
      (T).trans _ _ _ _ ((T).mono _ _ _ _ showing mh)
        ((T).trans _ _ _ _ (((T).birth m _).mpr (Int.le_refl _)) ((T).mono _ _ _ _ back (Int.le_of_lt lt)))
    have mb := f.cap short fw read entry room b born meet
    have cap := f.cap short fw read entry room (Int.le_of_lt mb) (Int.le_refl _) showing
    have start := short.enter read m (Int.le_refl _) (by omega) showing
    have next := second_start dg gH diff born back
    omega

end Paths.Scene.Measure
