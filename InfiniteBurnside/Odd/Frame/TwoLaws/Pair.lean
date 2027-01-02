import InfiniteBurnside.Odd.Frame.TwoLaws.Cover

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The descent

`pair_good` treats an object with two listed violations below `H + 2 lam`.  `bound_step`
turns at a listed violation.  At most two new violations are not light.  With one of them
the angle has dropped, with two of them `pair_good` applies.
-/
namespace Sharp
namespace Rot
open Classical
variable {α : Type} {P : Proj α} (R : Rot P) {o z X Y U V : α} {N L M : List α} {k : Int}

/-- Different violations stay different under an exact turn. -/
theorem move_inj (no : ¬ P.line o) (v : P.Viol o z X)
    (big : P.a < P.d X o (R.rot X k z)) (vU : P.Viol o z U) (vV : P.Viol o z V)
    (UX : U ≠ X) (VX : V ≠ X) (e : R.move o X k U = R.move o X k V) : U = V := by
  have size := P.sizes
  have sh1 := R.shift X k U v.1 UX
  have sh2 := R.shift X k V v.1 VX
  have sh3 := R.shift X k z v.1 v.2.1.symm
  have c1 := vU.cmp no v UX
  have c2 := vV.cmp no v VX
  have hX := v.2.2
  unfold move at e
  split at e <;> split at e
  · exact e
  · rename_i h1 h2
    exfalso
    rw [← e] at sh2
    rcases c2 with c2 | c2 <;> arith
  · rename_i h1 h2
    exfalso
    rw [e] at sh1
    rcases c1 with c1 | c1 <;> arith
  · exact R.inj v.1 e

/-- A light violation can be taken away if it is good. -/
theorem peel (no : ¬ P.line o) (v : P.Viol o z Y) (l : P.d Y o z ≤ P.H + P.lam)
    (c : Cover P o z N L) (good : R.Good o Y)
    (next : ∀ k, P.a < P.d Y o (R.rot Y k z) → P.d Y o (R.rot Y k z) < P.H →
      Cover P o (R.rot Y k z) ((N.erase Y).map (R.move o Y k)) ((L.erase Y).map (R.move o Y k)) →
      R.Good o (R.rot Y k z)) : R.Good o z := by
  obtain ⟨k, big, small⟩ := R.light no v l
  exact Good.turn R good v.1 k (next k big small (c.exact R no v big small))

theorem no_light (h : ¬ ∃ Y, P.Viol o z Y ∧ P.d Y o z ≤ P.H + P.lam)
    (c : Cover P o z N L) : Cover P o z N [] := by
  intro U hU
  rcases c U hU with a | ⟨a, _⟩
  · exact .inl a
  · exact (h ⟨U, hU, a⟩).elim

theorem finite (o z : α) (no : ¬ P.line o) : ∃ xs : List α, ∀ U, P.Viol o z U → U ∈ xs := by
  obtain ⟨xs, h⟩ := P.F o z
  exact ⟨xs, fun U u => h U u.1 (P.line_ne no u.1).symm u.2.1 u.2.2⟩

theorem erase_le (X : α) (N : List α) : (N.erase X).length ≤ N.length := List.length_erase_le

/-- Two violations below `H + 2 lam` and no light ones: turn at the later one. -/
theorem pair_dark (no : ¬ P.line o) {n : Nat} {D : Int} (A : R.All o n) (B : R.Bound o (n + 1) D)
    (room : P.H + 3 * P.lam ≤ D) (c : Cover P o z N []) (hN : N.length ≤ n + 2)
    (mY : Y ∈ N) (mV : V ∈ N) (ne : Y ≠ V) (vY : P.Viol o z Y) (vV : P.Viol o z V)
    (dY : P.d Y o z < P.H + 2 * P.lam) (dV : P.d V o z < P.H + 2 * P.lam)
    (lt : P.Lt o z Y V) : R.Good o z := by
  have size := P.sizes
  have lV := vV.1
  have oV := P.line_ne no lV
  have zV := vV.2.1.symm
  have len := length_erase_lt mV
  have mem : Y ∈ N.erase V := (List.mem_erase_of_ne ne).mpr mY
  -- the later line is good
  obtain ⟨up, same⟩ := vY.up lt ne
  have good : R.Good o V :=
    B V _ _ (c.sub no vV) (by omega) ⟨Y, up, mem, by omega⟩
  obtain ⟨k, small⟩ := R.exists_reduce (o := o) (z := z) lV oV zV
  have f := R.far lV zV vV.2.2 small
  refine Good.turn R good lV k ?_
  obtain ⟨xs, fin⟩ := finite (P := P) o (R.rot V k z) no
  have c' : Cover P o (R.rot V k z) ((N.erase V).map (R.move o V k)) xs := by
    intro U hU
    rcases Cover.turned R no vV c small hU with h | h | h
    · exact .inl h
    · exact .inr ⟨h, fin U hU⟩
    · have := (h.bound no lV (R.rot_ne lV zV)).1
      omega
  have stay : R.move o V k Y = Y := by unfold move; rw [if_pos lt.2]
  have mem' : Y ∈ (N.erase V).map (R.move o V k) := List.mem_map.mpr ⟨Y, mem, stay⟩
  by_cases h : P.Viol o (R.rot V k z) Y
  · refine B _ _ _ c' (by rw [List.length_map]; omega) ⟨Y, h, mem', ?_⟩
    have w := P.W Y V (R.rot V k z) vY.1 lV ne h.2.1.symm (R.rot_ne lV zV) (by
      have := lt.2
      arith)
    have := lt.1
    arith
  · have len' := length_erase_lt mem'
    rw [List.length_map] at len'
    exact A _ _ _ (c'.drop h) (by omega)

/-- The good object behind a listed pair. -/
theorem pair_sub (no : ¬ P.line o) {n : Nat} {D : Int} (A : R.All o n) (B : R.Bound o (n + 1) D)
    (room : P.H + 3 * P.lam ≤ D) (c : Cover P o z N L) (hN : N.length ≤ n + 2)
    (mU : U ∈ N) (mV : V ∈ N) (UV : V ≠ U) (vU : P.Viol o z U)
    (dV : P.d V o z < P.H + 2 * P.lam) : R.Good o U := by
  have size := P.sizes
  have len := length_erase_lt mU
  have mem : V ∈ N.erase U := (List.mem_erase_of_ne UV).mpr mV
  have c' := c.sub no vU
  by_cases h : P.Viol o U V
  · exact B U _ _ c' (by omega) ⟨V, h, mem, by have := (vU.sub no h).2.2; omega⟩
  · have := length_erase_lt mem
    exact A U _ _ (c'.drop h) (by omega)

theorem pair_good (no : ¬ P.line o) {n : Nat} {D : Int} (A : R.All o n) (B : R.Bound o (n + 1) D)
    (room : P.H + 3 * P.lam ≤ D) (m : Nat) : ∀ (z Y V : α) (N L : List α), L.length ≤ m →
    Cover P o z N L → N.length ≤ n + 2 → Y ∈ N → V ∈ N → Y ≠ V → P.Viol o z Y → P.Viol o z V →
    P.d Y o z < P.H + 2 * P.lam → P.d V o z < P.H + 2 * P.lam → R.Good o z := by
  have size := P.sizes
  induction m with
  | zero =>
    intro z Y V N L hL c hN mY mV ne vY vV dY dV
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    by_cases ex : ∃ U, P.Viol o z U ∧ P.d U o z ≤ P.H + P.lam
    · obtain ⟨U, v, l⟩ := ex
      have mU : U ∈ N := (c U v).resolve_right (by simp)
      have len := length_erase_lt mU
      obtain ⟨W, mW, UW, vW, dW⟩ : ∃ W, W ∈ N ∧ W ≠ U ∧ P.Viol o z W ∧
          P.d W o z < P.H + 2 * P.lam := by
        by_cases e : Y = U
        · exact ⟨V, mV, fun h => ne (e.trans h.symm), vV, dV⟩
        · exact ⟨Y, mY, e, vY, dY⟩
      refine R.peel no v l c (R.pair_sub no A B room c hN mU mW UW v dW) fun k big small c' => ?_
      obtain ⟨w, e⟩ := R.exact_new no v big small vW UW
      exact B _ _ _ c' (by rw [List.length_map]; omega)
        ⟨_, w, List.mem_map.mpr ⟨W, (List.mem_erase_of_ne UW).mpr mW, rfl⟩, by omega⟩
    · rcases vY.cmp no vV ne with lt | lt
      · exact R.pair_dark no A B room c hN mY mV ne vY vV dY dV lt
      · exact R.pair_dark no A B room c hN mV mY ne.symm vV vY dV dY lt
  | succ m ih =>
    intro z Y V N L hL c hN mY mV ne vY vV dY dV
    by_cases ex : ∃ U, P.Viol o z U ∧ P.d U o z ≤ P.H + P.lam
    · obtain ⟨U, v, l⟩ := ex
      by_cases mU : U ∈ N
      · have len := length_erase_lt mU
        obtain ⟨W, mW, UW, vW, dW⟩ : ∃ W, W ∈ N ∧ W ≠ U ∧ P.Viol o z W ∧
            P.d W o z < P.H + 2 * P.lam := by
          by_cases e : Y = U
          · exact ⟨V, mV, fun h => ne (e.trans h.symm), vV, dV⟩
          · exact ⟨Y, mY, e, vY, dY⟩
        refine R.peel no v l c (R.pair_sub no A B room c hN mU mW UW v dW) fun k big small c' => ?_
        obtain ⟨w, e⟩ := R.exact_new no v big small vW UW
        exact B _ _ _ c' (by rw [List.length_map]; omega)
          ⟨_, w, List.mem_map.mpr ⟨W, (List.mem_erase_of_ne UW).mpr mW, rfl⟩, by omega⟩
      · have YU : Y ≠ U := fun e => mU (e ▸ mY)
        have VU : V ≠ U := fun e => mU (e ▸ mV)
        have mL := ((c U v).resolve_left mU).2
        have len := length_erase_lt mL
        have lenN := erase_le U N
        have mY' : Y ∈ N.erase U := (List.mem_erase_of_ne YU).mpr mY
        have mV' : V ∈ N.erase U := (List.mem_erase_of_ne VU).mpr mV
        have cU := c.sub no v
        have good : R.Good o U := by
          by_cases hY : P.Viol o U Y
          · have eY := (v.sub no hY).2.2
            by_cases hV : P.Viol o U V
            · have eV := (v.sub no hV).2.2
              exact ih U Y V _ _ (by omega) cU (by omega) mY' mV' ne hY hV (by omega) (by omega)
            · have := length_erase_lt mV'
              exact B U _ _ (cU.drop hV) (by omega)
                ⟨Y, hY, (List.mem_erase_of_ne ne).mpr mY', by omega⟩
          · have := length_erase_lt mY'
            by_cases hV : P.Viol o U V
            · have eV := (v.sub no hV).2.2
              exact B U _ _ (cU.drop hY) (by omega)
                ⟨V, hV, (List.mem_erase_of_ne ne.symm).mpr mV', by omega⟩
            · have mV'' := (List.mem_erase_of_ne ne.symm).mpr mV'
              have := length_erase_lt mV''
              exact A U _ _ ((cU.drop hY).drop hV) (by omega)
        refine R.peel no v l c good fun k big small c' => ?_
        obtain ⟨wY, eY⟩ := R.exact_new no v big small vY YU
        obtain ⟨wV, eV⟩ := R.exact_new no v big small vV VU
        exact ih _ _ _ _ _ (by rw [List.length_map]; omega) c' (by rw [List.length_map]; omega)
          (List.mem_map.mpr ⟨Y, mY', rfl⟩) (List.mem_map.mpr ⟨V, mV', rfl⟩)
          (fun e => ne (R.move_inj no v big vY vV YU VU e)) wY wV (by omega) (by omega)
    · have c0 := no_light ex c
      rcases vY.cmp no vV ne with lt | lt
      · exact R.pair_dark no A B room c0 hN mY mV ne vY vV dY dV lt
      · exact R.pair_dark no A B room c0 hN mV mY ne.symm vV vY dV dY lt

end Rot
end Sharp
