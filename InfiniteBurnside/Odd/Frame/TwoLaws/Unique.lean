import InfiniteBurnside.Odd.Frame.TwoLaws.Pair

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Exactly one tight object in every orbit

Existence is the descent.  Uniqueness is the ping-pong argument: a nonempty reduced word
takes a tight point beyond half a turn at its first letter.
-/
namespace Sharp
namespace Rot
open Classical
variable {α : Type} {P : Proj α} (R : Rot P) {o z b X Y U V : α} {N L : List α} {k : Int}
  {f g : α → α} {h : Option α}

/-- One turn at a listed violation, when the light ones are gone. -/
theorem bound_dark (no : ¬ P.line o) {n : Nat} {D : Int} (A : R.All o n) (B : R.Bound o (n + 1) D)
    (c : Cover P o z N []) (hN : N.length ≤ n + 1) (v : P.Viol o z X) (mX : X ∈ N)
    (dX : P.d X o z ≤ D + 1) : R.Good o z := by
  have size := P.sizes
  have lX := v.1
  have zX := v.2.1.symm
  have len := length_erase_lt mX
  have good : R.Good o X := A X _ _ (c.sub no v) (by omega)
  obtain ⟨k, small⟩ := R.exists_reduce (o := o) (z := z) lX (P.line_ne no lX) zX
  have f := R.far lX zX v.2.2 small
  have zX' : R.rot X k z ≠ X := R.rot_ne lX zX
  refine Good.turn R good lX k ?_
  obtain ⟨xs, fin⟩ := finite (P := P) o (R.rot X k z) no
  have old : ((N.erase X).map (R.move o X k)).length ≤ n := by rw [List.length_map]; omega
  by_cases one : ∃ Y, P.Mid o (R.rot X k z) X Y
  · obtain ⟨Y, mid⟩ := one
    have bY := mid.bound no lX zX'
    by_cases two : ∃ V, P.Mid o (R.rot X k z) X V ∧ Y ≠ V
    · obtain ⟨V, mid', ne⟩ := two
      have small2 : P.d Y o (R.rot X k z) < P.H + 2 * P.lam ∧
          P.d V o (R.rot X k z) < P.H + 2 * P.lam := by
        rcases mid.viol.cmp no mid'.viol ne with lt | lt
        · have := mid.pair lX mid' ne lt
          exact ⟨this.2.2.1, this.2.2.2⟩
        · have := mid'.pair lX mid ne.symm lt
          exact ⟨this.2.2.2, this.2.2.1⟩
      have c' : Cover P o (R.rot X k z) (Y :: V :: (N.erase X).map (R.move o X k)) xs := by
        intro U hU
        rcases Cover.turned R no v c small hU with h | h | h
        · exact .inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact .inr ⟨h, fin U hU⟩
        · left
          by_cases e1 : U = Y
          · rw [e1]; exact List.mem_cons_self
          · by_cases e2 : U = V
            · rw [e2]; exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact (h.no_three no lX mid mid' e1 e2 ne).elim
      exact R.pair_good no A B (by omega) xs.length _ Y V _ xs (Nat.le_refl _) c'
        (by simp only [List.length_cons]; omega) List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self) ne mid.viol mid'.viol small2.1 small2.2
    · have c' : Cover P o (R.rot X k z) (Y :: (N.erase X).map (R.move o X k)) xs := by
        intro U hU
        rcases Cover.turned R no v c small hU with h | h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr ⟨h, fin U hU⟩
        · left
          by_cases e : Y = U
          · rw [e]; exact List.mem_cons_self
          · exact (two ⟨U, h, e⟩).elim
      exact B _ _ _ c' (by simp only [List.length_cons]; omega)
        ⟨Y, mid.viol, List.mem_cons_self, by omega⟩
  · have c' : Cover P o (R.rot X k z) ((N.erase X).map (R.move o X k)) xs := by
      intro U hU
      rcases Cover.turned R no v c small hU with h | h | h
      · exact .inl h
      · exact .inr ⟨h, fin U hU⟩
      · exact (one ⟨U, h⟩).elim
    exact A _ _ _ c' old

theorem bound_step (no : ¬ P.line o) {n : Nat} {D : Int} (A : R.All o n)
    (B : R.Bound o (n + 1) D) : R.Bound o (n + 1) (D + 1) := by
  have size := P.sizes
  intro z N L c hN ⟨X, vX, mX, dX⟩
  obtain ⟨m, hm⟩ : ∃ m, L.length ≤ m := ⟨_, Nat.le_refl _⟩
  induction m generalizing z N L X with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    by_cases ex : ∃ U, P.Viol o z U ∧ P.d U o z ≤ P.H + P.lam
    · obtain ⟨U, v, l⟩ := ex
      have mU : U ∈ N := (c U v).resolve_right (by simp)
      have len := length_erase_lt mU
      exact R.peel no v l c (A U _ _ (c.sub no v) (by omega)) fun k big small c' =>
        A _ _ _ c' (by rw [List.length_map]; omega)
    · exact R.bound_dark no A B c hN vX mX dX
  | succ m ih =>
    by_cases ex : ∃ U, P.Viol o z U ∧ P.d U o z ≤ P.H + P.lam
    · obtain ⟨U, v, l⟩ := ex
      by_cases mU : U ∈ N
      · have len := length_erase_lt mU
        exact R.peel no v l c (A U _ _ (c.sub no v) (by omega)) fun k big small c' =>
          A _ _ _ c' (by rw [List.length_map]; omega)
      · have ne : X ≠ U := fun e => mU (e ▸ mX)
        have mL := ((c U v).resolve_left mU).2
        have len := length_erase_lt mL
        have lenN := erase_le U N
        have mX' : X ∈ N.erase U := (List.mem_erase_of_ne ne).mpr mX
        have cU := c.sub no v
        have good : R.Good o U := by
          by_cases h : P.Viol o U X
          · have e := (v.sub no h).2.2
            exact ih U _ _ cU (by omega) X h mX' (by omega) (by omega)
          · have := length_erase_lt mX'
            exact A U _ _ (cU.drop h) (by omega)
        refine R.peel no v l c good fun k big small c' => ?_
        obtain ⟨w, e⟩ := R.exact_new no v big small vX ne
        exact ih _ _ _ c' (by rw [List.length_map]; omega) _ w
          (List.mem_map.mpr ⟨X, mX', rfl⟩) (by omega) (by rw [List.length_map]; omega)
    · exact R.bound_dark no A B (no_light ex c) hN vX mX dX

theorem all_bound (no : ¬ P.line o) {n : Nat} (A : R.All o n) (D : Nat) :
    R.Bound o (n + 1) D := by
  induction D with
  | zero =>
    intro z N L _ _ ⟨U, v, _, d⟩
    have := v.2.2
    have := P.sizes
    omega
  | succ D ih => exact_mod_cast R.bound_step no A ih

theorem all (no : ¬ P.line o) (n : Nat) : R.All o n := by
  induction n with
  | zero => exact R.all_zero no
  | succ n A =>
    intro z N L c hN
    by_cases ex : ∃ U, P.Viol o z U ∧ U ∈ N
    · obtain ⟨U, v, m⟩ := ex
      have := v.2.2
      have := P.sizes
      exact R.all_bound no A (P.d U o z).toNat z N L c hN ⟨U, v, m, by omega⟩
    · refine R.all_zero no z [] L (fun U hU => ?_) (by simp)
      rcases c U hU with h | h
      · exact (ex ⟨U, hU, h⟩).elim
      · exact .inr h

/-- Every object is made tight by turns at tight lines. -/
theorem good (no : ¬ P.line o) (z : α) : R.Good o z := by
  obtain ⟨xs, fin⟩ := finite (P := P) o z no
  exact R.all no xs.length z xs [] (fun U hU => .inl (fin U hU)) (Nat.le_refl _)

/-- So every turn is a product of turns at tight lines. -/
theorem turn_word (no : ¬ P.line o) (lY : P.line Y) (k : Int) :
    ∃ f, R.Word o f ∧ ∀ z, f z = R.rot Y k z := Good.word R (R.good no Y) lY k

/-! ### Uniqueness -/

/-- Reduced words, with the line of the last turn. -/
inductive Reduced (o : α) : Option α → (α → α) → Prop where
  | nil : Reduced o none id
  | cons {h : Option α} {f : α → α} (X : α) (k : Int) : P.line X → P.Tight o X → k ≠ 0 →
      h ≠ some X → Reduced o h f → Reduced o (some X) (fun z => R.rot X k (f z))

theorem Word.reduce (w : R.Word o f) : ∃ h, R.Reduced o h f := by
  induction w with
  | one => exact ⟨none, .nil⟩
  | @step X k f l t _ ih =>
    obtain ⟨h, r⟩ := ih
    by_cases k0 : k = 0
    · subst k0
      refine ⟨h, ?_⟩
      have : (fun z => R.rot X 0 (f z)) = f := funext fun z => R.zero X (f z) l
      rwa [this]
    by_cases top : h = some X
    · subst top
      cases r with
      | @cons h g _ j _ _ _ sep r =>
        have e : (fun z => R.rot X k (R.rot X j (g z))) = fun z => R.rot X (k + j) (g z) :=
          funext fun z => R.add X k j (g z) l
        by_cases c : k + j = 0
        · refine ⟨h, ?_⟩
          rw [e, c]
          have : (fun z => R.rot X 0 (g z)) = g := funext fun z => R.zero X (g z) l
          rwa [this]
        · exact ⟨some X, by rw [e]; exact .cons X (k + j) l t c sep r⟩
    · exact ⟨some X, .cons X k l t k0 top r⟩

/-- Two different tight lines are not both violated. -/
theorem apart (no : ¬ P.line o) (tX : P.Tight o X) (tY : P.Tight o Y) (ne : X ≠ Y)
    (vX : P.Viol o z X) (vY : P.Viol o z Y) : False := by
  rcases vX.cmp no vY ne with lt | lt
  · have t := tY X vX.1 ne
    have := (vX.up lt ne).2
    have := vX.2.2
    omega
  · have t := tX Y vY.1 ne.symm
    have := (vY.up lt ne.symm).2
    have := vY.2.2
    omega

include R in
theorem crosses (lX : P.line X) (zX : z ≠ X) (k0 : k ≠ 0)
    (low : P.d X o z < P.H) : P.Viol o (R.rot X k z) X := by
  have sh := R.shift X k z lX zX
  have hH := P.sizes.2.2.2
  refine ⟨lX, (R.rot_ne lX zX).symm, ?_⟩
  by_cases c1 : 1 ≤ k
  · have m := Int.mul_le_mul_of_nonneg_right c1 (show 0 ≤ 2 * P.H by omega)
    rw [Int.one_mul] at m
    arith
  · have m := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show 0 ≤ 2 * P.H by omega)
    rw [Int.neg_mul, Int.one_mul] at m
    arith

theorem ping (no : ¬ P.line o) (nb : ¬ P.line b) (t : P.Tight o b) (r : R.Reduced o h f) :
    (h = none ∧ f b = b) ∨ ∃ X, h = some X ∧ P.Tight o X ∧ P.Viol o (f b) X := by
  induction r with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons h f X k l s k0 sep _ ih =>
    right
    refine ⟨X, rfl, s, ?_⟩
    rcases ih with ⟨_, e⟩ | ⟨Y, e, tY, vY⟩
    · show P.Viol o (R.rot X k (f b)) X
      rw [e]
      have bX : b ≠ X := P.line_ne nb l
      exact R.crosses l bX k0 (t X l bX.symm)
    · have ne : X ≠ Y := fun q => sep (by rw [e, q])
      have zX : f b ≠ X := by
        rintro rfl
        have := s Y vY.1 vY.2.1
        have := vY.2.2
        omega
      refine R.crosses l zX k0 ?_
      have nt := R.no_tie l (P.line_ne no l) zX
      apply Classical.byContradiction
      intro big
      exact apart no s tY ne ⟨l, zX.symm, by omega⟩ vY

/-- Joined by a chain of turns. -/
inductive Orbit : α → α → Prop where
  | refl (x : α) : Orbit x x
  | step {x z : α} (Z : α) (m : Int) : P.line Z → Orbit (R.rot Z m x) z → Orbit x z

theorem Word.orbit (w : R.Word o f) (z : α) : R.Orbit z (f z) := by
  have trans {x y z : α} (a : R.Orbit x y) (b : R.Orbit y z) : R.Orbit x z := by
    induction a with
    | refl => exact b
    | step Z m l _ ih => exact .step Z m l (ih b)
  induction w with
  | one => exact .refl _
  | step X k l _ _ ih => exact trans ih (.step X k l (.refl _))

theorem Orbit.word {x y : α} (no : ¬ P.line o) (c : R.Orbit x y) : ∃ f, R.Word o f ∧ f x = y := by
  induction c with
  | refl => exact ⟨id, .one, rfl⟩
  | step Z m l _ ih =>
    obtain ⟨f, w, e⟩ := ih
    obtain ⟨g, v, e'⟩ := R.turn_word no l m
    exact ⟨_, Word.comp R w v, by show f (g _) = _; rw [e', e]⟩

/-- **One tight point in each orbit.**  Only the laws `W` and `S`, and `a + lam < H`. -/
theorem representative (no : ¬ P.line o) (nb : ¬ P.line b) :
    ∃ t, R.Orbit b t ∧ P.Tight o t ∧ ∀ t', R.Orbit b t' → P.Tight o t' → t' = t := by
  obtain ⟨f, w, t⟩ := R.good no b
  refine ⟨f b, Word.orbit R w b, t, fun t' c s => ?_⟩
  obtain ⟨g, v, e⟩ := Orbit.word R no c
  obtain ⟨f', w', back, _⟩ := Word.inv R w
  -- the word from one tight point to the other
  have u := Word.comp R v w'
  obtain ⟨h, r⟩ := Word.reduce R u
  have nt : ¬ P.line (f b) := fun l => nb ((Word.line R w b).mp l)
  have go : g (f' (f b)) = t' := by rw [back, e]
  rcases R.ping no nt t r with ⟨_, e'⟩ | ⟨X, _, tX, vX⟩
  · rw [← go]; exact e'
  · have q := vX.2.2
    have q' := vX.2.1
    change P.H < P.d X o (g (f' (f b))) at q
    change X ≠ g (f' (f b)) at q'
    rw [go] at q q'
    have := s X vX.1 q'
    omega

end Rot
end Sharp
