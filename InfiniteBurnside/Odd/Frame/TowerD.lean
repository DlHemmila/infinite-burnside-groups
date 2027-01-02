import InfiniteBurnside.Odd.Frame.Limit121
import InfiniteBurnside.Odd.Frame.LossN
import InfiniteBurnside.Odd.Frame.FirstFrame
import InfiniteBurnside.Odd.Frame.AdvanceN
import InfiniteBurnside.Odd.Frame.Crossless
import InfiniteBurnside.Odd.Frame.Covered

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# The induction for any number of laps

`d ≥ 6` is the number of laps (`Turns.d`), the gates are those of the reading model. If the rule of `d` laps and the
rule of three laps pass from the current laps to all later laps (`Steps`), then `B(2, n)` is infinite for every odd `n`
with enough room (`Room`).

A third rule holds at every stage without any further assumption: no whole lap lies in the overlap of two preferred paths
(`NoReturn.Separated`, proved in `Crossless`). `Steps` may use it for the current stage.

A fourth rule (`NoReturn.Covered`) is carried along. It is clear in the free group, and `Steps` has to hand it on.
-/

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Separated Covered)
variable [T₀ : Turns] [model121 : ReadingModel]

/-- The three-lap rule holds in the free group, where nothing is lost. -/
theorem first_three [T₀ : Turns] : Lost3 Free.first := by
  intro U hU _ x y P T m e _ _ i j hm
  change (x*y).val = P ++ wpow U m ++ T at e
  change (∃ c V E, U = c :: V ∧ x.val = P ++ wpow U i ++ c :: E) ∨ (∃ V c E, U = V ++ [c] ∧ y.val = E ++ c :: (wpow U j ++ T))
  have ne := Free.first.lap_ne _ hU
  obtain ⟨L, F, X, Y, h, hx, hy⟩ := Free.triangle x.val y.val x.property y.property
  rw [Free.S.ev_append, Free.pref_ev, Free.pref_ev, e] at h
  subst hm
  have size := congrArg List.length h
  simp only [List.length_append, length_wpow] at size
  have total : (i + 3 + j) * U.length = i * U.length + 3 * U.length + j * U.length := by rw [Nat.add_mul, Nat.add_mul]
  have cut : wpow U (i + 3 + j) = wpow U i ++ (U ++ (U ++ (U ++ wpow U j))) := by
    rw [wpow_add, show i + 3 = i + 1 + 1 + 1 by omega, wpow_succ', wpow_succ', wpow_succ']
    simp only [List.append_assoc]
  have pos : 0 < U.length := List.length_pos_iff.mpr ne
  by_cases c : P.length + i * U.length < L.length
  · left
    obtain ⟨a, u, hU'⟩ := List.exists_cons_of_ne_nil ne
    have g : ((P ++ wpow U i) ++ [a]) ++ (u ++ (U ++ (U ++ wpow U j)) ++ T) = L ++ F := by
      rw [← h, cut]
      conv => rhs; rw [show U ++ (U ++ (U ++ wpow U j)) = (a :: u) ++ (U ++ (U ++ wpow U j)) by rw [← hU']]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨M, q, _⟩ := prefix_cut g (by rw [List.length_append, List.length_append, length_wpow, List.length_singleton]; omega)
    exact ⟨a, u, M ++ X, hU', by rw [hx, q]; simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  right
  obtain ⟨b, v, hU'⟩ := Free.split_last ne
  have g : L ++ F = (P ++ wpow U i ++ U ++ U ++ v) ++ (b :: (wpow U j ++ T)) := by
    rw [← h, cut]
    conv => lhs; rw [show U ++ (U ++ (U ++ wpow U j)) = U ++ (U ++ ((v ++ [b]) ++ wpow U j)) by rw [← hU']]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨M, q, _⟩ := suffix_cut g (by
    rw [List.length_cons, List.length_append, length_wpow]; omega)
  exact ⟨v, b, Y ++ M, hU', by rw [hy, q]; simp only [List.append_assoc]⟩

variable {n i : Nat}

theorem clocked (six : 6 ≤ T₀.d) (u : Level n i) : 6 ≤ u.O.d := by rw [u.clock]; exact six
theorem roomed (hn : Room T₀.d n) (u : Level n i) : Room u.O.d n := by rw [u.clock]; exact hn

/-- **What has to be proved about one step of the induction**, for a stage whose current laps satisfy both rules. -/
structure Steps (six : 6 ≤ T₀.d) (n : Nat) (hn : Room T₀.d n) (od : (n : Int) % 2 = 1) : Prop where
  /-- the rule of `d` laps for all later laps -/
  laps : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    FrameStep r (clocked six u) n (roomed hn u) od
  /-- the rule of three laps for all later laps -/
  three : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ∀ s : FrameStep r (clocked six u) n (roomed hn u) od, Lost3 (advance s)
  /-- the rule for covered paths for all later laps -/
  cover : ∀ {i : Nat} (u : Level n i) (fr : Framed u.O) (l3 : Lost3 u.O) (_ : Separated u.O) (_ : Covered u.O) (r : Raw u.plan.ranks),
    letI : Ungapped u.O := fr.rules l3
    letI : Narrow u.O := l3.narrow
    ∀ s : FrameStep r (clocked six u) n (roomed hn u) od, Covered (advance s)

variable {six : 6 ≤ T₀.d} {hn : Room T₀.d n} {od : (n : Int) % 2 = 1}

def Good (u : Level n i) : Prop := Framed u.O ∧ Lost3 u.O ∧ Separated u.O ∧ Covered u.O

theorem next (st : Steps six n hn od) (u : Level n i) (good : Good u) :
    ∃ v : Level n (i + 1), u.Link v ∧ Good v := by
  let R := u.plan.ranks
  by_cases active : Nonempty (Raw R)
  · have wide := u.wide active
    obtain ⟨r⟩ := active
    letI : Scene.Ungapped u.O := good.1.rules good.2.1
    letI : Narrow u.O := good.2.1.narrow
    have h := st.laps u good.1 good.2.1 good.2.2.1 good.2.2.2 r
    let V := advance h
    have sub : ∀ w, V.Pref w → u.O.Pref w := fun w p =>
      ((path_iff (r₀ := r) (d := clocked six u) (hn := roomed hn u) (odd := od) w).mp p).1
    let v : Level n (i + 1) := {
      G := New R n
      S := newGens R n
      O := V
      clock := u.clock
      law := by
        have law := SpinN.periodic_step h good.1 (by simpa using u.law)
        simpa using law
      plan := u.plan.next V rfl rfl sub (fun _ => Iff.rfl)
      wide := fun _ U b => u.plan.next_big wide U b.1 b.2 }
    refine ⟨v, ⟨?_, ?_⟩, advance_framed h, st.three u good.1 good.2.1 good.2.2.1 good.2.2.2 r h, NoReturn.of_grades u.plan (filling h),
      st.cover u good.1 good.2.1 good.2.2.1 good.2.2.2 r h⟩
    · intro a b e
      change (newGens R n).ev a = (newGens R n).ev b
      rw [new_ev, new_ev, e]
    · intro w hw lost k hk
      have c : u.O.e + 1 = T₀.d := u.clock
      obtain ⟨U, L, T, lap, eq⟩ := RealN.loss h hw lost k (by omega)
      exact ⟨U, L, T, lap, wide U lap, eq⟩
  · exact ⟨{ u with wide := fun h => (active h).elim }, ⟨fun _ _ e => e, fun _ p a => (a p).elim⟩, good⟩

noncomputable def levels (st : Steps six n hn od) : (j : Nat) → {v : Level n j // Good v}
  | 0 => ⟨Free.start n, Free.first_framed, first_three, NoReturn.initial _ fun _ => rfl, NoReturn.initial_covered _ fun _ => rfl⟩
  | j+1 =>
    let u := levels st j
    let step := next st u.val u.property
    ⟨step.choose, step.choose_spec.2⟩

theorem large (six : 6 ≤ T₀.d) (hn : Room T₀.d n) : 8 * T₀.d + 4 ≤ n := by
  have := hn.size
  have := ReadingModel.gates T₀.d six
  omega

noncomputable def tower (st : Steps six n hn od) : TowerOfLinks n where
  large := large six hn
  stage := fun i => (levels st i).val
  link := fun i => (next st (levels st i).val (levels st i).property).choose_spec.1
  atom := fun a => Free.fixed (Free.Red.one a)
  cancel := by
    intro a
    change Free.S.gen a * (Free.S.gen (Free.S.bar a) * 1) = 1
    rw [mul_one, Free.S.gen_bar, mul_inv]

/-- **If the rules are handed on, `B(2, n)` is infinite.** -/
theorem infinite (six : 6 ≤ T₀.d) (hn : Room T₀.d n) (od : (n : Int) % 2 = 1) (st : Steps six n hn od) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) := by
  intro i j eq
  have hk : 2 * 3 + 6 * T₀.d ≤ n := by have := large six hn; omega
  have pa := Odd.safe_binary i
  have pb := Odd.safe_binary j
  have same := (tower st).separate hk (Free.fixed pa.1) (Free.fixed pb.1) pa.2 pb.2 eq
  simpa only [Odd.binary_len] using congrArg List.length same

end Paths.TowerD
