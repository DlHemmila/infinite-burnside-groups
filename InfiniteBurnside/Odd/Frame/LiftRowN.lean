import InfiniteBurnside.Odd.Frame.BaseN
import InfiniteBurnside.Odd.Frame.GateBound

/-! # The preferred word of an element of the next group

Above each element of the next group there is a point that is short for 1 (`findLift`), and
its preferred word is chosen as the word of the element (`chosenPath`). Two points have the
same image exactly if turns lead from one to the other (`pointOrbit`). See (8.5) of
docs/odd.md. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n}
    {odd : n % 2 = 1}
local notation "π" => coord r₀ d n hn
local notation "τ" => turns r₀ d n hn odd

def Close (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n) (x z : G) :=
  (coord r₀ d n hn).Tight (.point x) (.point z)

theorem pointOrbit
    {z : G} {t : Obj R} :
    (τ).Orbit (.point z) t ↔ ∃ g, Ker R n g ∧ t = .point (g * z) := by
  constructor
  · intro h
    have key : ∀ (x t : Obj R), (τ).Orbit x t →
        ∀ g, Ker R n g → x = .point (g * z) → ∃ g, Ker R n g ∧ t = .point (g * z) := by
      intro x t h
      induction h with
      | refl x => exact fun g hg hx => ⟨g, hg, hx⟩
      | step Z m _ _ ih =>
        intro g hg hx
        refine ih (tau Z (m * n) * g) (.step Z m g hg) ?_
        rw [hx]
        show Obj.point (tau Z (m * n) * (g * z)) = _
        rw [mul_assoc]
    exact key _ t h 1 .one (by rw [one_mul])
  · rintro ⟨g, hg, rfl⟩
    -- move by the factors from the right
    have key : ∀ g, Ker R n g → (τ).Orbit (.point z) (.point (g * z)) := by
      intro g hg
      induction hg with
      | one => rw [one_mul]; exact .refl _
      | step X k g _ ih =>
        refine ih.chain ?_
        cases X with
        | point x =>
          have : tau (.point x : Obj R) (k * n) * g * z = g * z := by
            show 1 * g * z = _
            rw [one_mul]
          rw [this]
          exact .refl _
        | line q =>
          refine .step (.line q) k trivial ?_
          have : (τ).rot (.line q) k (.point (g * z)) =
              .point (tau (.line q) (k * n) * g * z) := by
            show Obj.point (tau (.line q) (k * n) * (g * z)) = _
            rw [mul_assoc]
          rw [this]
          exact .refl _
    exact key g hg

theorem close_move (t : G) {a z : G} (h : Close r₀ d n hn a z) :
    Close r₀ d n hn (t * a) (t * z) := by
  intro X lX _
  obtain ⟨Y, rfl⟩ := (act_moves r₀ t).surj X
  have lY : IsLine Y := (act_line_iff t Y).mp lX
  obtain ⟨u, hu⟩ := (act_moves r₀ t).ln Y lY
  have na : (Obj.point a : Obj R) ≠ Y := fun e => by subst e; exact lY
  have nz : (Obj.point z : Obj R) ≠ Y := fun e => by subst e; exact lY
  have e1 := coord_move r₀ d n hn lY hu na
  have e2 := coord_move r₀ d n hn lY hu nz
  have h1 := h Y lY (Ne.symm nz)
  have h2 : (((π).p Y (.point a) -
      (π).p Y (.point z)).natAbs : Int) < 10050 * n := h1
  show (((π).p (act t Y) (act t (.point a)) -
      (π).p (act t Y) (act t (.point z))).natAbs : Int) < 10050 * n
  rw [e1, e2]
  omega

theorem findLift (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1) (x : New R n) :
    ∃ z, toNew R n z = x ∧ Close r₀ d n hn 1 z := by
  induction x using new_ind with | _ a =>
  obtain ⟨b,h,c,_⟩ := lift r₀ d n hn odd 1 a
  obtain ⟨g,hg,rfl⟩ := pointOrbit.mp h
  exact ⟨g*a,(toNew_eq.mpr ⟨g,hg,rfl⟩).symm,c⟩

/-- The preferred word, in the old group, of the only short lift. -/
noncomputable def chosenPath (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1) (x : New R n) : List A :=
  O.pref (findLift r₀ d n hn odd x).choose

local notation "sel" => chosenPath r₀ d n hn odd

theorem path_spec (x : New R n) :
    ∃ z, toNew R n z = x ∧ Close r₀ d n hn 1 z ∧ (sel) x = O.pref z :=
  ⟨_, (findLift r₀ d n hn odd x).choose_spec.1,
    (findLift r₀ d n hn odd x).choose_spec.2,rfl⟩

theorem path_value (x : New R n) : (newGens R n).ev ((sel) x) = x := by
  obtain ⟨z,e,_,p⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) x
  rw [p,new_ev,O.ev_pref,e]

theorem path_of_close {z : G} (odd : n % 2 = 1) (h : Close r₀ d n hn 1 z) :
    chosenPath r₀ d n hn odd (toNew R n z) = O.pref z := by
  obtain ⟨b,eq,q,f⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) (toNew R n z)
  obtain ⟨p,hp,e⟩ := toNew_eq.mp eq
  have o : (turns r₀ d n hn odd).Orbit (.point b) (.point z) := pointOrbit.mpr ⟨p,hp,congrArg Obj.point e⟩
  obtain ⟨s,_,_,un⟩ := lift r₀ d n hn odd 1 b
  have he := (un _ (.refl _) q).trans (un _ o h).symm
  injection he with h'
  rw [f,h']

end Paths.Scene.Measure.RealN
