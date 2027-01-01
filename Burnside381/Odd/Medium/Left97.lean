import Burnside381.Odd.Medium.Link97

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

/-!
# The line on which the misread point parts, on the paths from a

`left_line` is `Gates.part_line` for real paths. `B*` is the run of largest period that lies across an edge, `n` the line on which c parts from b, seen from a left observer `X`.
-/

namespace Paths.Scene.Measure
open Words (Per)
open Clock
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X : Observer C}
  {a b c : Point C} {w : Int → A} {v : Nat} {P D U : List A} {β m k : Nat} {o x s y : Int} {φ : Int → Int}

local notation "𝕋" => tree X.property
local notation "Λ" => Gates.law97.law

/-- What `part_line` finds, on the paths from `a`: the back end of `n` does not show the first lap of `B*`, and `a → c` contains 16 laps of `n`, `a → b` not the first six. -/
def Parts (O : Old S) (w : Int → A) (v : Nat) (P : List A) (a b c : G) (M : Nat) (n : Line O) : Prop :=
  (¬ ∃ p : Nat, ∀ i, p ≤ i → Rch O a P w (n.back i) M) ∧
    ∃ q H, Str O a c n q 16 H ∧ ¬ (H ++ wpow n.V 6 <+: O.pref (a⁻¹ * b))

theorem left_line [Ungapped O] (d : O.d = 6) (full : C.Full) (T : Stage R (C.pt a.1) (C.pt b.1) P w v D) (sp : Spot R w v U k x s y)
    (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v) (hβ : (β : Int) ≤ s - 2 * v + 10 * U.length) (V : ClockSight X.2 (address X b) w v o β (C.pt a.1 * S.ev P))
    (sees : ∀ y m T', O.pref ((C.pt a.1)⁻¹ * y) = P ++ (seg w 0 m ++ T') → s - 2 * v + ((k * U.length : Nat) : Int) ≤ m →
      View (C.ln X.1) (C.pt a.1 * S.ev P) w β m T' y)
    (n₂ : C.Dir X.1) (p₂ : (𝕋).p n₂ = U.length) {r₂ : Int} (r0 : 0 ≤ r₂) (at₂ : (𝕋).cut n₂ r₂ = o + s - 2 * v + 10 * U.length)
    (low : (𝕋).D (address X b) ≤ o + s - 2 * v + 11 * U.length)
    (small : ∀ R, R ≠ n₂ → (𝕋).agree (address X b) ((𝕋).e R) (Gates.L 𝕋 Λ R) → Gates.L 𝕋 Λ R ≤ o + 5 * v →
      (𝕋).agree (address X b) ((𝕋).e R) (o + s - 2 * v + 10 * U.length) → (𝕋).p R ≤ U.length)
    (third : (∀ n : C.Dir X.1, n.1.V = U → (𝕋).a n = o + s → (𝕋).agree (address X b) ((𝕋).e n) (o + s + ((k * U.length : Nat) : Int)) →
      ∃ k f, Gates.Chain 𝕋 Λ (address X b) k f ∧ (f k).line = n) → False)
    (ne : Gates.value 𝕋 Λ φ (address X b) ≠ Gates.value 𝕋 Λ φ (address X c)) {M N : Nat} (hM : (M : Int) = s + U.length) (hN : (N : Int) = s + 11 * U.length)
    (one : Rch O (C.pt a.1) P w (C.pt c.1) M) (out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) N) :
    ∃ n : C.Dir X.1, Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) M n.1 := by
  have L := T.late
  have vp := L.v_pos
  have per := L.per
  have u0 := sp.pos
  have sz := sp.size
  have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have k16 := Nat.mul_le_mul_right U.length sp.size
  have ku : ((k * U.length : Nat) : Int) = (k : Int) * U.length := Int.natCast_mul _ _
  have b0 := V.lo
  have sp1 := sp.shift per (-1)
  obtain ⟨J, hV, ha, hσ, ⟨qJ, phJ, vtJ, hsJ, hqJ⟩, on⟩ := sp.dir V d full (by omega) (by omega)
  obtain ⟨J₁, hV₁, ha₁, hσ₁, ⟨q₁, ph₁, vt₁, hs₁, hq₁⟩, on₁⟩ := sp1.dir V d full (by omega) (by omega)
  have pJ : J.1.p = U.length := by rw [← J.1.length_V, hV]
  have pJ₁ : J₁.1.p = U.length := by rw [← J₁.1.length_V, hV₁]
  have d6 := d97 (C := C) d X.2
  have aJ : (𝕋).a J = (J.run X.2).at (J.run X.2).q := rfl
  have aJ₁ : (𝕋).a J₁ = (J₁.run X.2).at (J₁.run X.2).q := rfl
  -- what the deciding end sees of b and of c
  obtain ⟨Tc, wc⟩ := id one
  have vb := sees (C.pt b.1) (6 * v) D T.base (by omega)
  obtain ⟨sn, hsn⟩ : ∃ sn : Nat, (sn : Int) = s - v := ⟨(s - v).toNat, by omega⟩
  have mid : seg w sn (6 * U.length) = wpow U 6 := by
    have := sp1.seven; rw [← this]; congr 1; omega
  have Sb : Sees X a b P w v D β o (C.pt b.1) (6 * v) D :=
    vb.sees d L V vb (by omega) sp.cur mid (by omega) (by omega) (by omega)
  have Sc : Sees X a b P w v D β o (C.pt c.1) M Tc :=
    vb.sees d L V (sees _ M Tc wc (by omega)) (by omega) sp.cur mid (by omega) (by omega) (by omega)
  have ag : (𝕋).agree (address X b) (address X c) (o + M) :=
    Sees.agree (by omega) ⟨0, fun _ _ => ⟨_, _, by omega, Sb⟩⟩ ⟨0, fun _ _ => ⟨_, _, Nat.le_refl _, Sc⟩⟩
  -- a line that starts in the third lap or before does not go through the fifth one
  have lap : ∀ n, (𝕋).agree (address X b) ((𝕋).e n) (o + 5 * v) → ¬ (𝕋).σ n ≤ o + s := by
    intro n on' le
    have le : (n.run X.2).σ ≤ o + s := le
    obtain ⟨x', hx⟩ : ∃ x', x' = (n.run X.2).s + (o + 5 * v - (n.run X.2).σ) := ⟨_, rfl⟩
    have at5 : (n.run X.2).at x' = o + 5 * v := by unfold Line.Run.at; omega
    have rd := (V.read n (x := x') (by omega) (by rw [at5]; exact on') (by omega) (by omega)).2.1
    apply L.not_on n.cur 4 (x' - v)
    apply seg_congr
    intro i hi
    rw [rd (x' - v + i) (by omega) (by omega) (by unfold Line.Run.at at *; omega)]
    congr 1; unfold Line.Run.at at *; omega
  -- b leaves the second copy at its end
  have off₁ : ¬ (𝕋).agree (address X b) ((𝕋).e J₁) (o + s + U.length) := by
    intro on'
    obtain ⟨z, hz⟩ : ∃ z, z = (J₁.run X.2).q + (y + -1 * v - (s + -1 * v)) := ⟨_, rfl⟩
    have atz : (J₁.run X.2).at z = o + (y + -1 * v) := by rw [hz]; unfold Line.Run.at at *; omega
    have rd := (V.read J₁ (x := z + 1) (by have := (J₁.run X.2).q_ge; omega) (Line.Agree.mono on' (by unfold Line.Run.at at *; omega)) (by unfold Line.Run.at at *; omega)
      (by unfold Line.Run.at at *; omega)).2.1
    apply sp1.right
    have qge := (J₁.run X.2).q_ge
    have r1 := rd z (by omega) (by omega) (by omega)
    have r2 := rd (z - U.length) (by omega) (by omega) (by unfold Line.Run.at at *; omega)
    have lp := J₁.1.per (z - U.length)
    rw [pJ₁, show z - (U.length : Int) + U.length = z by omega] at lp
    rw [show y + -1 * (v : Int) - U.length = (J₁.run X.2).at (z - U.length) - o by unfold Line.Run.at at *; omega,
      show y + -1 * (v : Int) = (J₁.run X.2).at z - o by omega, ← r1, ← r2, lp]
  -- c does not follow the third copy for eleven laps
  have outJ : ¬ (𝕋).agree (address X c) ((𝕋).e J) ((𝕋).cut J 11) := by
    intro on'
    have on'' : Line.Agree (C.ln X.1) (fun _ => C.pt c.1) J.1.rev.back ((J.run X.2).at ((J.run X.2).q + (11 : Nat) * J.1.p)) :=
      Line.Agree.mono (show Line.Agree (C.ln X.1) (fun _ => C.pt c.1) J.1.rev.back ((𝕋).cut J 11) from on') (by
        show _ ≤ (J.run X.2).at (J.run X.2).q + 11 * J.1.p; unfold Line.Run.at; omega)
    have hσ' : (J.run X.2).σ = o + x := hσ
    obtain ⟨H, st, lH⟩ := Sc.run (by omega) wc J (J.run X.2).q_phase (J.run X.2).q_ge (by omega) on''
    obtain ⟨T', f⟩ := st.word
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Nat, (s₀ : Int) = s := ⟨s.toNat, by omega⟩
    have cut : seg w 0 M = seg w 0 s₀ ++ seg w (s₀ : Int) (M - s₀) := by
      conv => lhs; rw [show M = s₀ + (M - s₀) by omega]
      rw [seg_add, Int.zero_add]
    have hH : H = P ++ seg w 0 s₀ := by
      have e := f.symm.trans wc
      rw [cut, List.append_assoc, ← List.append_assoc P] at e
      exact (List.append_inj e (by rw [List.length_append, length_seg]; omega)).1
    have p11 : seg w (s₀ : Int) (11 * U.length) = wpow U 11 := by
      have := sp.part (i := 0) (j := 11) (by omega)
      rw [← this]; congr 1; omega
    apply out
    refine ⟨T', ?_⟩
    rw [f, hH, hV, show N = s₀ + 11 * U.length by omega, seg_add, Int.zero_add, p11]
    simp only [List.append_assoc]
  have notJ : ¬ ∃ k f, Gates.Chain 𝕋 Λ (address X b) k f ∧ (f k).line = J := by
    intro ch
    apply third
    intro n hVn han onn
    have : n = J := by
      apply Classical.byContradiction
      intro nn
      have sJ := (𝕋).start J
      have pn : (𝕋).p n = U.length := by show (n.1.p : Int) = _; rw [← n.1.length_V, hVn]
      refine (𝕋).only n J (o + s + ((k * U.length : Nat) : Int)) 0 nn (Gates.swap onn on) (Int.le_refl _) (by omega) ?_
      rw [d6, han, pn]; omega
    rw [this]; exact ch
  -- the translate of a line by one later lap
  have back : ∀ n c₀, (𝕋).cut J₁ 10 < (𝕋).σ n → (𝕋).cut n 6 ≤ c₀ → (𝕋).agree (address X b) ((𝕋).e n) c₀ → c₀ ≤ o + 5 * v →
      ∃ n', (𝕋).p n' = (𝕋).p n ∧ (𝕋).a n' = (𝕋).a n - v ∧ (𝕋).σ n' = (𝕋).σ n - v ∧ (𝕋).agree (address X b) ((𝕋).e n') (c₀ - v) := by
    intro n c₀ st6 c6 onn cE
    have c10 : (𝕋).cut J₁ 10 = o + (s + -1 * v) + 10 * U.length := by
      show (𝕋).a J₁ + 10 * (J₁.1.p : Int) = _; rw [ha₁, pJ₁]
    have st6 : o + (s + -1 * v) + 10 * U.length < (n.run X.2).σ := by rw [← c10]; exact st6
    have qge := (n.run X.2).q_ge
    have np := n.1.p_pos
    have e6 : (𝕋).cut n 6 = (n.run X.2).at ((n.run X.2).q + ((6 : Nat) : Int) * n.1.p) := by
      show (n.run X.2).at (n.run X.2).q + 6 * (n.1.p : Int) = _; unfold Line.Run.at; omega
    rw [e6] at c6
    obtain ⟨n', e1, e2, e3, e4, e5⟩ := LapD.moved V (K := 6) (by omega) full n (-1) (by omega) (by omega) (Line.Agree.mono onn c6) (by omega) (by omega)
    rw [Int.neg_mul, Int.one_mul] at e2 e3 e4 e5
    have pn' : n'.1.p = n.1.p := by rw [← n'.1.length_V, e1, n.1.length_V]
    have q' := (n'.run X.2).q_ge
    refine ⟨n', by show (n'.1.p : Int) = n.1.p; rw [pn'], by show (n'.run X.2).at (n'.run X.2).q = (n.run X.2).at (n.run X.2).q - v; omega,
      by show (n'.run X.2).σ = (n.run X.2).σ - v; omega, ?_⟩
    obtain ⟨t, ht⟩ : ∃ t, t = c₀ - (n.run X.2).at (n.run X.2).q := ⟨_, rfl⟩
    have a6 : (n'.run X.2).at ((n'.run X.2).q + 6 * n.1.p) = (n.run X.2).at ((n.run X.2).q + ((6 : Nat) : Int) * n.1.p) + -v := by unfold Line.Run.at at *; omega
    have at' : (n'.run X.2).at ((n'.run X.2).q + t) = c₀ - v := by unfold Line.Run.at at *; omega
    have atn : (n.run X.2).at ((n.run X.2).q + t) = c₀ := by unfold Line.Run.at at *; omega
    have rd := (V.read n (x := (n.run X.2).q + t) (by unfold Line.Run.at at *; omega) (by rw [atn]; exact onn) (by omega) (by unfold Line.Run.at at *; omega)).2.1
    have ex := extend V n' (x := (n'.run X.2).q + 6 * n.1.p) (x' := (n'.run X.2).q + t) (by omega) (by unfold Line.Run.at at *; omega) (by unfold Line.Run.at at *; omega)
      (by omega) (by rw [a6]; exact e5) (fun i h1 h2 => by
        have r := rd ((n.run X.2).q + (i - (n'.run X.2).q)) (by omega) (by omega) (by unfold Line.Run.at at *; omega)
        have l1 : n'.1.lab i = n.1.lab ((n.run X.2).q + (i - (n'.run X.2).q)) := by
          rw [show i = (n'.run X.2).q + (i - (n'.run X.2).q) by omega, n'.1.lab_phase (n'.run X.2).q_phase, Line.lab_eq e1, ← n.1.lab_phase (n.run X.2).q_phase]
          congr 1; omega
        rw [l1, r]
        have pw := per.add_mul ((n'.run X.2).at i - o) 1
        rw [Int.one_mul] at pw
        rw [← pw]; congr 1; unfold Line.Run.at at *; omega)
    rw [at'] at ex; exact ex
  obtain ⟨n, onL, onM, born, start, six⟩ := Gates.part_line (φ := φ) (T := 𝕋) (J₂ := n₂) (J₁ := J₁) (J := J) (P := U.length) (s := o + s) (v := v) (E := o + 5 * v) (k := k) (j := 1)
    d6 (lag97 (C := C) d X.2) (sharp97 (C := C) d X.2) sz (by omega) (Nat.le_refl _) (by decide) (by omega) p₂ (by show (J₁.1.p : Int) = _; rw [pJ₁]) (by show (J.1.p : Int) = _; rw [pJ])
    ha (by rw [ha₁]; omega) r0 at₂ (Gates.down on₁ (by omega)) off₁ (Gates.down on (by omega)) outJ low (by omega) (Gates.down ag (by omega)) ne notJ
    (fun R nR l le q => small R nR l (by omega) q) (fun n h => lap n h) back
  -- back to the paths from a
  have c10 : (𝕋).cut J₁ 10 = o + (s + -1 * v) + 10 * U.length := by
    show (𝕋).a J₁ + 10 * (J₁.1.p : Int) = _; rw [ha₁, pJ₁]
  have vis : o + β ≤ (n.run X.2).σ := by
    have : (𝕋).cut J₁ 10 < (n.run X.2).σ := start
    omega
  have on16 : Line.Agree (C.ln X.1) (fun _ => C.pt c.1) n.1.rev.back ((n.run X.2).at ((n.run X.2).q + (16 : Nat) * n.1.p)) :=
    Line.Agree.mono (show Line.Agree (C.ln X.1) (fun _ => C.pt c.1) n.1.rev.back (Gates.L 𝕋 Λ n) from onL) (by
      show _ ≤ (n.run X.2).at (n.run X.2).q + 16 * n.1.p; unfold Line.Run.at; omega)
  obtain ⟨H, st, lH⟩ := Sc.run (by omega) wc n (n.run X.2).q_phase (n.run X.2).q_ge vis on16
  refine ⟨n, ?_, _, H, st, ?_⟩
  · -- the back end
    rintro ⟨p, shows⟩
    have early : (𝕋).agree ((𝕋).e ((𝕋).rev n)) (address X b) (o + M) := by
      show Line.Agree (C.ln X.1) n.rev.e.1 (address X b).1 (o + M)
      rw [n.e_rev]
      refine Sees.agree (by omega) ⟨p, fun j hj => ?_⟩ ⟨0, fun _ _ => ⟨_, _, by omega, Sb⟩⟩
      obtain ⟨T', f⟩ := shows j hj
      exact ⟨M, T', Nat.le_refl _, vb.sees d L V (sees _ M T' f (by omega)) (by omega) sp.cur mid (by omega) (by omega) (by omega)⟩
    have onb : (𝕋).agree (address X b) ((𝕋).e n) (o + M) := (𝕋).trans _ _ _ _ ag (Gates.down onM (by omega))
    have := ((𝕋).birth n _).mp ((𝕋).symm _ _ _ ((𝕋).trans _ _ _ _ early onb))
    omega
  · -- six laps on a → b
    rintro ⟨T', f⟩
    apply six
    have st6 : Str O (C.pt a.1) (C.pt b.1) n.1 (n.run X.2).q 6 H := ⟨(n.run X.2).q_phase, ⟨T', by rw [← f, List.append_assoc]⟩, st.src⟩
    have s0 : (n.run X.2).σ ≤ (n.run X.2).at (n.run X.2).q := by have := (n.run X.2).q_ge; unfold Line.Run.at; omega
    have r := Sb.laps (by omega) T.base n (k := 6) (by omega) st6 (by omega)
    refine Line.Agree.mono (show Line.Agree (C.ln X.1) (address X b).1 n.e.1 _ from r) ?_
    show (n.run X.2).at (n.run X.2).q + 6 * (n.1.p : Int) ≤ _
    unfold Line.Run.at; omega

end Paths.Scene.Measure
