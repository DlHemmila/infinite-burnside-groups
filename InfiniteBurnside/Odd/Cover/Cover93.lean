import InfiniteBurnside.Odd.Assembly.Parts93
import InfiniteBurnside.Odd.Cover.Straighten
import InfiniteBurnside.Odd.Cover.TwoMarks

/-!
# Covered paths at the next stage

Two preferred words of the next stage, `X U Q` and `K U C`, share the later lap `U`. `X U C` is the word crossed at this single lap,
and `L M` the preferred word with the same ends. If `X U C` begins with `L` and ends with `M`, then `X U C = L M`.

In the old group `X U C` leads from `1` to a point `z`, and `L M` from `1` to the short lift `b` of the same point. Let `z ≠ b`.
* Every line sees at most `d + 3` laps more than half a turn between `1` and `z` (`light`), because of the two short pairs which share the lap.
* So `straighten` applies. The first wrong line `F` and the moved last one `G` see `b` in the other direction than they saw `z`.
* The word `L M` contains a mark of `F`, and a mark of `G` behind it (`two_marks`). If the cut lies behind the first one, this mark lies on `X U C` too, in the wrong
  direction. Otherwise the second one lies in `M`, and it lies on the end of `X U C`, again in the wrong direction.

Only facts about the old group are used, and nothing about `Covered` at the stage before.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace Paths.Scene.Measure.RealN
open Policy.SafeN
open Tight (dst)
open NoReturn (Inside Covered)
variable [model121 : ReadingModel]
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} [Ungapped O] [Narrow O]
    {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n} {odd : n % 2 = 1} {U X Q K₁ C₁ L M Y Z : List A}

/-- No line contains a later lap with a current mark inside. (Text of the private lemma in `NoReturn`.) -/
theorem not_on_line {ℓ : Line O} (cur : R.Cur ℓ.V) (lap : O.Lap U) (inside : Inside R U) (i l : Int) (B D : List A) :
    sg ℓ.lab i l ≠ B ++ U ++ D := by
  intro onLine
  unfold sg at onLine
  have size := congrArg List.length onLine
  rw [length_seg,List.length_append,List.length_append] at size
  have len : (l - i).toNat = B.length + (U.length + D.length) := by omega
  rw [len,seg_add,seg_add,List.append_assoc] at onLine
  obtain ⟨_,tail⟩ := List.append_inj onLine (length_seg _ _ _)
  obtain ⟨onU,_⟩ := List.append_inj tail (length_seg _ _ _)
  obtain ⟨V,I,W,hV,eq⟩ := inside
  let c := i + B.length
  have short : ℓ.p ≤ V.length := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k,X,Y,h⟩ := ℓ.seg_in_pow c U.length
    change seg ℓ.lab c U.length = U at onU
    rw [onU,eq] at h
    apply R.shorter V ℓ.V hV cur (by rw [ℓ.length_V]; exact lt) k (X ++ I) (W ++ Y)
    rw [h]
    simp only [List.append_assoc]
  have length := congrArg List.length eq
  rw [List.length_append,List.length_append,length_wpow] at length
  have := O.two_le V.length
  have pos := ℓ.p_pos
  obtain ⟨e,he⟩ : ∃ e, U.length = e + ℓ.p := ⟨U.length - ℓ.p,by omega⟩
  have front : U = seg ℓ.lab c e ++ seg ℓ.lab (c + e) ℓ.p := by
    rw [← seg_add,← he]; exact onU.symm
  have back : U = seg ℓ.lab c ℓ.p ++ seg ℓ.lab c e := by
    have per := seg_per ℓ.per c 1 e
    rw [Int.one_mul] at per
    rw [← per,← seg_add,show ℓ.p + e = U.length by omega]; exact onU.symm
  exact R.unbordered U lap _ _ _ (seg_ne_nil _ _ (by omega)) (seg_ne_nil _ _ pos) front back

/-- **All gaps are at most `d + 3` laps above half a turn.** -/
theorem light {a b o z : G} (lap : O.Lap U) (inside : Inside R U) (az : O.pref (a⁻¹ * z) = X ++ U ++ C₁) (ab : O.pref (a⁻¹ * b) = X ++ U ++ Q)
    (oz : O.pref (o⁻¹ * z) = K₁ ++ U ++ C₁) (tl : Close r₀ d n hn a b) (tr : Close r₀ d n hn o z) :
    (coord r₀ d n hn).Light (.point a) (.point z) := by
  intro Y v
  obtain ⟨line, _, far⟩ := v
  have size := hn.size
  have ge := ReadingModel.gates O.d d
  change 10050 * n < dst ((Policy.safePolicy (allScene r₀) d).grid Y (.point a)) ((Policy.safePolicy (allScene r₀) d).grid Y (.point z)) at far
  obtain ⟨ℓ, q, _, _, way, t⟩ := showsN (Policy.safePolicy (allScene r₀) d) ⟨Y, line⟩ ⟨.point a, fun h => h⟩ ⟨.point z, fun h => h⟩
    (k := O.d) (Nat.le_refl _) (Int.lt_trans (by omega) far)
  have ph : ℓ.Phase q := t.str.choose_spec.2.phase
  have t1 := tl Y line (fun e => by rw [e] at line; exact line)
  have t2 := tr Y line (fun e => by rw [e] at line; exact line)
  have price {u v : G} (h : NoReturn.Same ℓ u v ∨ NoReturn.Same ℓ.rev u v) :
      dst ((Policy.safePolicy (allScene r₀) d).lap Y (.point u)) ((Policy.safePolicy (allScene r₀) d).lap Y (.point v)) ≤ O.d + 3 :=
    same_price (X := ⟨Y, line⟩) (u := ⟨.point u, fun h => h⟩) (v := ⟨.point v, fun h => h⟩) (Policy.safePolicy (allScene r₀) d) (by
      rcases way with rfl | rfl
      · exact h
      · rw [Line.rev_rev] at h; exact h.symm)
  change dst (20100 * (Policy.safePolicy (allScene r₀) d).lap Y (.point a)) (20100 * (Policy.safePolicy (allScene r₀) d).lap Y (.point b)) < 10050 * n at t1
  change dst (20100 * (Policy.safePolicy (allScene r₀) d).lap Y (.point o)) (20100 * (Policy.safePolicy (allScene r₀) d).lap Y (.point z)) < 10050 * n at t2
  change dst (20100 * (Policy.safePolicy (allScene r₀) d).lap Y (.point a)) (20100 * (Policy.safePolicy (allScene r₀) d).lap Y (.point z)) ≤
    10050 * n + (20100 * (O.d + 3 : Int) + 1)
  rcases NoReturn.one_end t.block ph az ab oz (not_on_line (way.cur line) lap inside) with s | s
  · have p := price (u := z) (v := b) (.inl s)
    unfold dst at *; omega
  · have p := price (u := a) (v := o) (.inr s)
    unfold dst at *; omega

/-- A product of turns is a translation. -/
theorem carry_act {f : Obj R → Obj R} (c : (turns r₀ d n hn odd).Carry f) : ∃ g : G, ∀ x, f x = act g x := by
  induction c with
  | one => exact ⟨1, fun x => (act_one x).symm⟩
  | step N k _ _ ih =>
    obtain ⟨g, h⟩ := ih
    refine ⟨tau N (k * n) * g, fun x => ?_⟩
    show act (tau N (k * n)) _ = _
    rw [h, act_mul]

/-- **The rule for covered paths, for words.** -/
theorem covered_word (s : FrameStep r₀ d n hn odd) (lap : O.Lap U) (inside : Inside R U)
    (left : (advance s).Pref (X ++ U ++ Q)) (right : (advance s).Pref (K₁ ++ U ++ C₁)) (path : (advance s).Pref (L ++ M))
    (same : (newGens R n).ev (X ++ U ++ C₁) = (newGens R n).ev (L ++ M)) (e1 : X ++ U ++ C₁ = L ++ Y) (e2 : X ++ U ++ C₁ = Z ++ M) :
    X ++ U ++ C₁ = L ++ M := by
  obtain ⟨l₁, l₂⟩ := (path_iff (r₀ := r₀) (d := d) (hn := hn) (odd := odd) _).mp left
  obtain ⟨k₁, k₂⟩ := (path_iff (r₀ := r₀) (d := d) (hn := hn) (odd := odd) _).mp right
  obtain ⟨p₁, p₂⟩ := (path_iff (r₀ := r₀) (d := d) (hn := hn) (odd := odd) _).mp path
  have sp : O.Pref (X ++ U ++ C₁) := by
    obtain ⟨V, I, W, hV, eq⟩ := id inside
    rw [eq] at l₁ k₁ ⊢
    have l' : O.Pref ((X ++ I) ++ wpow V O.d ++ (W ++ Q)) := by simpa only [List.append_assoc] using l₁
    have r' : O.Pref ((K₁ ++ I) ++ wpow V O.d ++ (W ++ C₁)) := by simpa only [List.append_assoc] using k₁
    simpa only [List.append_assoc] using Old.Pref.splice (R.cur_lap _ hV) l' r' (Nat.le_refl _)
  apply Classical.byContradiction
  intro differ
  obtain ⟨z, hz⟩ : ∃ z, z = S.ev (X ++ U ++ C₁) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S.ev (L ++ M) := ⟨_, rfl⟩
  have zb : z ≠ b := fun e => differ (sp.unique p₁ (by rw [← hz, ← hb, e]))
  have az : O.pref ((1 : G)⁻¹ * z) = X ++ U ++ C₁ := sp.eq_pref (by rw [hz]; group)
  have ab : O.pref ((1 : G)⁻¹ * b) = L ++ M := p₁.eq_pref (by rw [hb]; group)
  let o := z * (S.ev (K₁ ++ U ++ C₁))⁻¹
  have oo : o * S.ev (K₁ ++ U ++ C₁) = z := by unfold o; group
  have tr := close_move o k₂
  rw [oo, mul_one] at tr
  have li : (coord r₀ d n hn).Light (.point 1) (.point z) :=
    light lap inside az (l₁.eq_pref (by group)) (k₁.eq_pref (by unfold o; group)) l₂ tr
  have orb : (turns r₀ d n hn odd).Orbit (.point z) (.point b) := by
    rw [new_ev, new_ev, ← hz, ← hb] at same
    obtain ⟨g, k, e⟩ := toNew_eq.mp same
    exact pointOrbit.mpr ⟨g, k, congrArg Obj.point e⟩
  rw [← hb] at p₂
  have no : ∀ x : G, ¬ (coord r₀ d n hn).line (.point x) := fun x h => h
  obtain ⟨F, E, f, c, fz, vF, vE, lG, flF, flG, ord⟩ := Sharp.Rot.straighten (P := coord r₀ d n hn) (R := turns r₀ d n hn odd)
    (o := (Obj.point 1 : Obj R)) (z := (Obj.point z : Obj R)) (b := (Obj.point b : Obj R))
    (no 1) (no z) li orb p₂ (fun e => zb (Obj.point.inj e))
  obtain ⟨g, hg⟩ := carry_act c
  rw [hg] at fz lG flG ord
  have gz : g * z = b := Obj.point.inj fz
  let k₀ := Policy.safePolicy (allScene r₀) d
  have tops : k₀.top = ReadingModel.top O.d := Policy.safe_top (allScene r₀) d
  have gates := ReadingModel.gates O.d d
  have size := hn.size
  let oF : Observer (allScene r₀) := ⟨F, vF.1⟩
  let oG : Observer (allScene r₀) := ⟨act g E, lG⟩
  let p1 : Point (allScene r₀) := ⟨.point 1, fun h => h⟩
  let pz : Point (allScene r₀) := ⟨.point z, fun h => h⟩
  let pb : Point (allScene r₀) := ⟨.point b, fun h => h⟩
  let pg : Point (allScene r₀) := ⟨.point (g * 1), fun h => h⟩
  have f1 : (k₀.lap F p1.1 < k₀.lap F pz.1 ∧ k₀.lap F pb.1 + (k₀.top + O.d + 7) ≤ k₀.lap F p1.1) ∨
      (k₀.lap F pz.1 < k₀.lap F p1.1 ∧ k₀.lap F p1.1 + (k₀.top + O.d + 7) ≤ k₀.lap F pb.1) := by
    change (20100 * k₀.lap F p1.1 < 20100 * k₀.lap F pz.1 ∧ 20100 * k₀.lap F pb.1 + 20100 * (O.d + 6 + k₀.top : Int) < 20100 * k₀.lap F p1.1) ∨
      (20100 * k₀.lap F pz.1 < 20100 * k₀.lap F p1.1 ∧ 20100 * k₀.lap F p1.1 + 20100 * (O.d + 6 + k₀.top : Int) < 20100 * k₀.lap F pb.1) at flF
    omega
  have f2 : (k₀.lap (act g E) pg.1 < k₀.lap (act g E) pb.1 ∧ k₀.lap (act g E) pb.1 + (k₀.top + O.d + 7) ≤ k₀.lap (act g E) p1.1) ∨
      (k₀.lap (act g E) pb.1 < k₀.lap (act g E) pg.1 ∧ k₀.lap (act g E) p1.1 + (k₀.top + O.d + 7) ≤ k₀.lap (act g E) pb.1) := by
    have lE : IsLine E := vE.1
    obtain ⟨u, hu⟩ := (act_moves r₀ g).ln E lE
    have m1 := coord_move r₀ d n hn lE hu (z := .point 1) (fun e => by rw [← e] at lE; exact lE)
    have m2 := coord_move r₀ d n hn lE hu (z := .point z) (fun e => by rw [← e] at lE; exact lE)
    change 20100 * k₀.lap (act g E) pg.1 = 20100 * k₀.lap E p1.1 - 20100 * u at m1
    rw [fz] at m2
    change 20100 * k₀.lap (act g E) pb.1 = 20100 * k₀.lap E pz.1 - 20100 * u at m2
    change (20100 * k₀.lap E p1.1 < 20100 * k₀.lap E pz.1 ∧ 20100 * k₀.lap (act g E) pb.1 + 20100 * (O.d + 6 + k₀.top : Int) < 20100 * k₀.lap (act g E) p1.1) ∨
      (20100 * k₀.lap E pz.1 < 20100 * k₀.lap E p1.1 ∧ 20100 * k₀.lap (act g E) p1.1 + 20100 * (O.d + 6 + k₀.top : Int) < 20100 * k₀.lap (act g E) pb.1) at flG
    omega
  have order : oF = oG ∨ (oF ≠ oG ∧ k₀.lap oF.1 oG.1 = k₀.lap oF.1 pb.1) := by
    rcases ord with e | ⟨ne, lt⟩
    · exact .inl (Subtype.ext e)
    · refine .inr ⟨fun e => ne (congrArg Subtype.val e), ?_⟩
      have h := lt.1
      change 20100 * k₀.lap F (act g E) = 20100 * k₀.lap F pb.1 at h
      show k₀.lap F (act g E) = k₀.lap F pb.1
      omega
  obtain ⟨m₁, q₁, P, T, m₂, q₂, P', T', t₁, h₁, t₂, h₂, le⟩ := two_marks k₀ (F := oF) (E := oG) (a := p1) (b := pb) (by omega)
    (by show _ ≤ dst (k₀.lap F p1.1) (k₀.lap F pb.1); unfold dst; omega)
    (by show _ ≤ dst (k₀.lap (act g E) p1.1) (k₀.lap (act g E) pb.1); unfold dst; omega) order
  by_cases cut : P.length + O.d * m₁.p ≤ L.length
  · obtain ⟨T₁, h⟩ := h₁.before (z := z) ab cut (az.trans e1)
    refine wrong_way k₀ (X := oF) (a := pz) (b := p1) ?_ h
    rcases t₁ with ⟨e, lt⟩ | ⟨e, lt⟩
    · have lt : k₀.lap F p1.1 < k₀.lap F pb.1 := lt
      exact .inl ⟨e, show k₀.lap F pz.1 < k₀.lap F p1.1 by omega⟩
    · have lt : k₀.lap F pb.1 < k₀.lap F p1.1 := lt
      exact .inr ⟨e, show k₀.lap F p1.1 < k₀.lap F pz.1 by omega⟩
  · have word : O.pref ((g * 1)⁻¹ * b) = Z ++ M := by
      rw [← gz, show (g * 1)⁻¹ * (g * z) = (1 : G)⁻¹ * z by group, az, e2]
    obtain ⟨P₁, h⟩ := h₂.behind (c := g * 1) ab (by omega) word
    refine wrong_way k₀ (X := oG) (a := pb) (b := pg) ?_ h
    rcases t₂ with ⟨e, lt⟩ | ⟨e, lt⟩
    · have lt : k₀.lap (act g E) p1.1 < k₀.lap (act g E) pb.1 := lt
      exact .inl ⟨e, show k₀.lap (act g E) pb.1 < k₀.lap (act g E) pg.1 by omega⟩
    · have lt : k₀.lap (act g E) pb.1 < k₀.lap (act g E) p1.1 := lt
      exact .inr ⟨e, show k₀.lap (act g E) pg.1 < k₀.lap (act g E) pb.1 by omega⟩

end Paths.Scene.Measure.RealN

namespace Paths.TowerD
open Scene Scene.Measure Scene.Measure.RealN
open NoReturn (Covered)
attribute [local instance] gates93

/-- **The rule for covered paths is handed on**, for every odd `n` with room, so for every odd `n ≥ 93`. -/
theorem cover93 (n : Nat) : Cover93 n := by
  intro hn od i u fr l3 _ _ r
  letI : Ungapped u.O := fr.rules l3
  letI : Narrow u.O := l3.narrow
  intro s U X Q K₁ C₁ L M Y Z a v o b lap left right eq cut e1 e2
  obtain ⟨old, late⟩ := lap
  have ins : NoReturn.Inside u.plan.ranks U := by
    obtain ⟨V, I, W, hV, zero, e⟩ := u.plan.inside U old (Nat.pos_of_ne_zero (fun h => late ⟨old, h⟩))
    exact ⟨V, I, W, ⟨hV, zero⟩, e⟩
  have pr {g : New u.plan.ranks n} {w : List Odd.Letter} (h : (advance s).pref g = w) : (advance s).Pref w := h ▸ (advance s).pref_pref g
  refine covered_word s old ins (pr left) (pr right) (pr cut) ?_ e1 e2
  rw [NoReturn.crossed right eq, ← cut, (advance s).ev_pref]

/-- The frame with four remaining inputs. -/
theorem frame93' {n : Nat} (big : 93 ≤ n) (odd : n % 2 = 1) (short : Short93 n) (medium : Medium93 n) (long : Long93 n) (inside : Inside93 n) :
    Function.Injective (fun i => Odd.classOf n (Odd.binary i)) := frame93 big odd short medium long inside (cover93 n)

end Paths.TowerD
