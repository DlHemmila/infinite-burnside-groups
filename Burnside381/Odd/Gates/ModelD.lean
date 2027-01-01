import Burnside381.Odd.Gates.SightD
import Burnside381.Odd.Frame.ReadingModel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

/-!
# The gate rule is a reading model, for every number of laps

`gateModel low h` is an instance of `ReadingModel` of `Odd/Frame`. The lowest gate `low d` is a parameter with `3 d ≤ low d + 2`, the other two are `low d + e` and
`low d + 2 e` with `e = d - 1`, in the order top, low, middle, top, middle, low, ... The wait is `2 e` laps (`Policy.wait`), so that the rule for missed laps is not needed.
The sharp rule comes from the rule of `d` laps, which is a part of `Ungapped` there.
-/

namespace Gates
open Clock
variable {N Z : Type} {T : Tree N Z} {Γ : Law} [Fits T Γ]

/-- The value is a coordinate in the sense of `Odd/Frame`. -/
theorem coordinateD (W : Lag T Γ) (r : Range T Γ) (φ : Int → Int) : NoClock.Coordinate T Γ.lo Γ.hi φ (value T Γ φ) where
  ends := fun n => value_ends W r n
  freeze := fun z n a => value_freeze W r a
  root := fun n h => value_high W (root_end h)
  trace := by
    intro z
    rcases value_trace (T := T) (Γ := Γ) (φ := φ) z with h | ⟨n, st⟩
    · exact .inl h
    · exact .inr ⟨n, st.1.root, st.1.on, st.1.dep, by rw [value_high W st, value_high W (root_end st.1.root)]⟩

end Gates

namespace Paths
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : α}
namespace LapD
open Scene Clock Tight Measure
variable {g : G} {f : α → α}

/-- The three gates with the lowest one given, for marks of `e + 1` laps. -/
def gatesAt (e low : Nat) : Gates.Three := ⟨2 * e, low, low + e, low + 2 * e, e⟩

theorem good_at {low : Nat} (six : 6 ≤ O.d) (h : 3 * O.d ≤ low + 2) (hX : C.line X) : Gates.Good3 (tree hX) (gatesAt O.e low) := by
  have hd : O.d = O.e + 1 := rfl
  have dt : (tree hX).d = (O.e : Int) + 1 := by show (O.d : Int) = _; omega
  constructor <;> simp only [gatesAt, dt] <;> omega

theorem lag_at [Ungapped O] (low : Nat) (hX : C.line X) : Gates.Lag (tree hX) (gatesAt O.e low).law :=
  ⟨fun m n i ne hi a => synchronized C X hX m n i ne hi a⟩

theorem sharp_at [u : Ungapped O] (low : Nat) (hX : C.line X) : Gates.Sharp (tree hX) (gatesAt O.e low).e := by
  have e0 := O.e_pos
  have hd : O.d = O.e + 1 := rfl
  have ex : Exch ((O.e - 1) + 2) O := by rw [show O.e - 1 + 2 = O.d by omega]; exact u.framed
  have s := sharp ex hX
  rw [show ((O.e - 1 : Nat) : Int) + 1 = O.e by omega] at s
  exact s

/-- The reading. -/
noncomputable def policy [Ungapped O] (C : Scene R α) (low : Nat) (six : 6 ≤ O.d) (h : 3 * O.d ≤ low + 2) : Policy C where
  low := low
  top := low + 2 * O.e
  low_ge := by have hd : O.d = O.e + 1 := rfl; omega
  top_ge := Nat.le_refl _
  val := fun {X} l => Gates.value (tree l) (gatesAt O.e low).law ((C.ln X).kap 200)
  good := fun {X} l => by
    haveI := good_at six h l
    have q := Gates.coordinateD (lag_at low l) (Gates.Good3.range _ (gatesAt O.e low)) ((C.ln X).kap 200)
    have e : ((low + 2 * O.e : Nat) : Int) = (gatesAt O.e low).law.hi := by show _ = (low : Int) + 2 * O.e; omega
    rw [e]; exact q

section
variable [Ungapped O]

/-- A price that moves with matching trees moves with the group. -/
theorem motion (K : Policy C) (F : Moves C g f) (hX : C.line X) {u : Int}
    (h : Line.Trans g (C.ln X) (C.ln (f X)) u)
    (P : ∀ κ, (∀ x, (C.ln (f X)).kap (200:Nat) (x - u * (C.ln X).p) = (C.ln X).kap (200:Nat) x + κ) →
      ∀ z z', (F.match hX ((F.line_iff X).mpr hX) h).relZ z z' →
        K.val ((F.line_iff X).mpr hX) z' = K.val hX z + κ) {z : α} (hz : z ≠ X) :
    K.cash (f X) (f z) = K.cash X z - u * ((200:Nat) * (C.ln X).p) := by
  have hX' := (F.line_iff X).mpr hX
  have hz' : f z ≠ f X := fun e => hz (F.inj _ _ e)
  have hφ : ∀ x, (C.ln (f X)).kap (200:Nat) (x - u * (C.ln X).p) =
      (C.ln X).kap (200:Nat) x + -(u * ((200:Nat) * (C.ln X).p)) := by
    intro x
    rw [h.kap]
    have := (C.ln X).kap_move (200:Nat) x (-u)
    rw [Int.neg_mul, Int.neg_mul] at this
    have e : x - u * ((C.ln X).p : Int) = x + -(u * (C.ln X).p) := by omega
    rw [e, this]
  obtain ⟨s, s', hs, hs', hrel⟩ : ∃ s s', C.At z s ∧ C.At (f z) s' ∧
      ∀ c, Line.Agree (C.ln (f X)) s' (fun j => g * s j) c := by
    by_cases lz : C.line z
    · obtain ⟨u', h'⟩ := F.ln z lz
      have lz' := (F.line_iff z).mpr lz
      refine ⟨_, _, Or.inr ⟨lz, Or.inr rfl⟩, Or.inr ⟨lz', Or.inr rfl⟩, ?_⟩
      obtain ⟨n', hn'⟩ : ∃ n' : C.Dir (f X), n'.1 = C.ln (f z) :=
        ⟨⟨C.ln (f z), f z, lz', hz', Or.inl rfl⟩, rfl⟩
      rw [← hn'] at h' ⊢
      exact (n'.run hX').stable h'
    · have lz' : ¬ C.line (f z) := fun h => lz ((F.line_iff z).mp h)
      refine ⟨_, _, Or.inl ⟨lz, rfl⟩, Or.inl ⟨lz', rfl⟩, fun c => ?_⟩
      rw [F.pt z lz]
      exact Line.Agree.refl _ _ _
  rw [K.eval hX hz hs, K.eval hX' hz' hs']
  have := P _ hφ ⟨s, z, hz, hs⟩ ⟨s', f z, hz', hs'⟩ hrel
  rw [Int.sub_eq_add_neg]; exact this

end

theorem grid_of (K : Policy C) (hX : C.line X) (ny : Y ≠ X) (nz : Z ≠ X) {u u' : Nat → G}
    (hy : C.At Y u) (hz : C.At Z u') (h : K.val hX ⟨u, Y, ny, hy⟩ = K.val hX ⟨u', Z, nz, hz⟩) :
    K.grid X Y = K.grid X Z := by
  unfold Policy.grid Policy.lap
  rw [K.eval hX ny hy, K.eval hX nz hz, h]

/-- **The gate rule as a reading model for every number of laps `d ≥ 6`**, with the lowest gate `low d` as a parameter. -/
noncomputable def gateModel (low : Nat → Nat) (h : ∀ d, 6 ≤ d → 3 * d ≤ low d + 2) : ReadingModel where
  low := low
  top := fun d => low d + 2 * (d - 1)
  gates := fun d six => by have := h d six; omega
  pick := fun {G} _ {A} {S} {O} {R} {α} _ C d => policy C (low O.d) d (h _ d)
  at_low := fun _ _ => rfl
  at_top := fun _ _ => rfl
  motion := by
    intro G _ A S O R α _ C X g f d F hX u t z hz
    have hX' := (F.line_iff X).mpr hX
    haveI := good_at d (h _ d) hX
    haveI := good_at d (h _ d) hX'
    exact motion _ F hX t (fun κ hφ z z' r => (F.match hX hX' t).gate_price (lag_at _ hX) (lag_at _ hX') hφ r) hz
  gate := by
    intro G _ A S O R α _ C X d hX z ne
    haveI := good_at d (h _ d) hX
    have r := Gates.value_gate (T := tree hX) (Γ := (gatesAt O.e (low O.d)).law) (fun p => by
      simp [gatesAt, Gates.Three.law, Gates.three, show Gates.cnt [] p = 0 from rfl, ThreeGates.start]) ne
    have e : ((policy C (low O.d) d (h _ d)).top : Int) = (gatesAt O.e (low O.d)).law.hi := by
      show ((low O.d + 2 * O.e : Nat) : Int) = (low O.d : Int) + 2 * O.e; omega
    rw [e]; exact r
  birth := by
    intro G _ A S O R α _ C X d hX z u t m a dep ne early bound
    haveI := good_at d (h _ d) hX
    exact Gates.value_birth (T := tree hX) (Γ := (gatesAt O.e (low O.d)).law) (lag_at _ hX) a dep ne early bound
  display := by
    intro G _ A S O R α _ C X d full mv hX V hV hlate hocc x hx Y Z ny nz u u' hy hz g h1 h2
    apply grid_of _ hX ny nz hy hz
    haveI := good_at d (h _ d) hX
    have hd : O.d = O.e + 1 := rfl
    have l := h _ d
    obtain ⟨o, v, B, k, F, hB, Sh, tw, a⟩ := old_five full mv hX hV hlate hocc hx ⟨u, Y, ny, hy⟩ ⟨u', Z, nz, hz⟩ g h1 h2
      (gatesAt O.e (low O.d)) (by show 2 * (O.d : Int) < (low O.d : Int); omega) (by show (low O.d : Int) ≤ low O.d + 2 * O.e; omega)
    exact Gates.five_value (lag_at _ hX) (sharp_at _ hX) F hB Sh tw a

/-! ## The numbers -/

/-- The smallest lowest gate: 16 for six laps, 19 for seven. -/
noncomputable def leastModel : ReadingModel := gateModel (fun d => 3 * d - 2) (fun d _ => by show 3 * d ≤ 3 * d - 2 + 2; omega)

section
attribute [local instance] leastModel

/-- Six laps with the gates 16, 21, 26: the size condition of the frame is `97 ≤ n`. -/
theorem room_six (n : Int) : Room 6 n ↔ 97 ≤ n := by
  have t : ReadingModel.top 6 = 26 := rfl
  exact ⟨fun r => by have := r.lift; rw [t] at this; omega, fun r => ⟨by rw [t]; omega, by rw [t]; omega, by rw [t]; omega⟩⟩

end

end LapD
end Paths
