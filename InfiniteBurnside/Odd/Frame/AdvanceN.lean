import InfiniteBurnside.Odd.Frame.Advance121
import InfiniteBurnside.Odd.Frame.PatchN

/-! # The next stage is a stage

`advance`: the paths between short points (`Close`) are the preferred paths of the next
group. `advance_framed`: they satisfy the rule of `d` laps again, if `FrameStep` holds.
This is (8.8) of docs/odd.md. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n}
    {odd : n % 2 = 1}

local notation "sel" => chosenPath r₀ d n hn odd
variable {w : Int → A} {v : Nat} {U V P D L N : List A} {a b c u z : G}

theorem path_iff (w : List A) :
    (sel) ((newGens R n).ev w) = w ↔ O.Pref w ∧ Close r₀ d n hn 1 (S.ev w) := by
  constructor
  · intro h
    obtain ⟨z,_,t,p⟩ := path_spec (r₀:=r₀) (d:=d) (hn:=hn) (odd:=odd) ((newGens R n).ev w)
    rw [h] at p
    have e : S.ev w = z := by rw [p, O.ev_pref]
    exact ⟨by unfold Old.Pref; rw [e, ← p], by rw [e]; exact t⟩
  · rintro ⟨p,t⟩
    rw [new_ev, path_of_close odd t, p.eq]

def FrameStep (r₀ : Raw R) (d : 6 ≤ O.d) (n : Int) (hn : Room O.d n)
    (odd : n % 2 = 1) : Prop :=
  ∀ V, O.Lap V → ¬ R.Cur V → Both7 (chosenPath r₀ d n hn odd) O.d V

end Paths.Scene.Measure.RealN

namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n}
    {odd : n % 2 = 1}

local notation "sel" => chosenPath r₀ d n hn odd
variable {w : Int → A} {v : Nat} {U V P D L N : List A} {a b c u z : G}

noncomputable def advance (s : FrameStep r₀ d n hn odd) : Old (newGens R n) where
  e := O.e
  e_pos := O.e_pos
  pref := sel
  ev_pref := path_value
  pref_one := path_one
  pref_inv := path_inv
  Lap := fun U => O.Lap U ∧ ¬ R.Cur U
  lap_ne := fun U h => O.lap_ne U h.1
  lap_inv := by
    intro U h
    refine ⟨O.lap_inv U h.1, fun hc => h.2 ?_⟩
    have := R.cur_inv _ hc
    rw [new_winv,S.winv_winv] at this
    exact this
  direction := fun U h => .inl ((s U h.1 h.2).deepPath)
  cover := by
    rintro x y P U T ⟨lap,later⟩ e
    rcases (s U lap later).deepPath x y P T e with ⟨i,K,B,g,p⟩|hit
    · exact .inl ⟨i,K,K ++ i :: B,g,by rw [p,g,List.append_assoc]; rfl⟩
    · exact .inr hit
  splice := by
    rintro U P T Q T' ⟨hU, hl⟩ h1 h2 k hk
    obtain ⟨p₁,t₁⟩ := (path_iff _).mp h1
    obtain ⟨p₂,t₂⟩ := (path_iff _).mp h2
    exact (path_iff _).mpr ⟨p₁.splice hU p₂ hk, splice_close odd hU hl p₁ t₁ p₂ t₂ k hk⟩

theorem advance_framed (s : FrameStep r₀ d n hn odd) : Framed (advance s) :=
  fun V h => s V h.1 h.2

end Paths.Scene.Measure.RealN
