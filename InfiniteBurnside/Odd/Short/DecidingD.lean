import InfiniteBurnside.Odd.Short.EarlyD
import InfiniteBurnside.Odd.Short.MeetD
import InfiniteBurnside.Odd.Frame.InFrame
import InfiniteBurnside.Odd.Frame.Entry

/-!
# What the deciding end sees, docs/odd.md, (4.2)

Coordinates are letter cuts from the deciding end. Common includes the
entire remaining word to the target. At the low display the reverse
observer retains seven phases. A successor has its actual start, even
the preceding mismatch, strictly inside that suffix.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

namespace Paths.Scene.Measure
open SixWindow
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
  {R : Ranks O} {α : Type} {C : Scene R α} {X : α} {hX : C.line X}
  {ℓ : Line O} {a b : G} {P D U : List A} {E da db : Int}
  {z : C.Dest X}
local notation "T" => tree hX

/-- (4.2), 1, reverse observer. One aligned lap is enough. -/
theorem TailAt.depart_one (apart : NoReturn.Separated O) (lap : O.Lap U)
    (a0 : Dep ℓ (fun _ => a) da) (b0 : Dep ℓ (fun _ => b) db)
    (h : db ≤ da) (len : Ends ℓ b E)
    (base : O.pref (a⁻¹*b) = P ++ U ++ D)
    (mark : TailAt ℓ b (U ++ D)) : db < E-D.length := by
  apply Int.lt_of_not_ge
  intro bad
  obtain ⟨j,g⟩ := LapD.Short97.agree_to_exit b0 a0 h |>.symm
  obtain ⟨m,f⟩ := g j (Nat.le_refl _)
  obtain ⟨k,u⟩ := mark
  obtain ⟨l,q⟩ := len
  let i := m+k+l
  obtain ⟨Q,e⟩ := u i (by unfold i;omega)
  have size := q i (by unfold i;omega)
  rw [←e,←List.append_assoc,List.length_append] at size
  rw [← List.append_assoc] at e
  obtain ⟨Y,hit⟩ := take_prefix (f i (by unfold i;omega)) e.symm
    (by unfold Line.idx;omega)
  change ℓ.far i a = _ at hit
  apply apart (o := ℓ.back i) lap base hit
  apply mul_right_cancel (b := S.ev (U ++ D))
  rw [mul_assoc, mul_assoc, ← S.ev_append, ← S.ev_append,
    ← List.append_assoc, ← List.append_assoc, ← base, e, Line.far, O.ev_pref, O.ev_pref]
  group

/-- The word transfer used in (4.2), 1. The missed full phase is q+1.
At q=0 the six-lap law gives lap 6. Otherwise the three-lap law
recovers one further phase. -/
theorem SixWindow.retain {g h : G} {q m : Nat}
    (six : Both6 O.pref U) (three : Keep3 O.pref U)
    (word : O.pref (g*h) = P ++ wpow U m ++ D) (room : q+6 ≤ m)
    (miss : ¬ Head P U (O.pref g) (q+1)) :
    Tail U D (O.pref h) (m - (max 1 q + 4)) := by
  by_cases e : q = 0
  · subst q
    have r := (cut (i:=0) (j:=m-6) six word (by omega)).resolve_left miss
    exact r.less (by omega)
  · exact (outside (i:=q+1) six three word (by omega) (by omega) (by omega)).resolve_left miss

namespace DecidingD

/-- A complete aligned block on the deciding line also starts
a common suffix. Every line followed to the low test begins later. -/
theorem forward {q : Int} (fix : z.val = fun _ => b)
    (st : Str O a b (C.ln X) q O.d P)
    (n : C.Dir X) (hit : (T).agree z n.e ((T).cut n 15)) (d : O.d = 6) :
    Common (C.ln X) a b q ∧ q < (T).σ n := by
  let L := C.ln X
  let ρ := n.run hX
  obtain ⟨D,disp⟩ := st.word
  have endpt := Line.end_of st.phase disp st.src
  have pref := O.pref_pref (a⁻¹*b)
  rw [disp, ← List.append_assoc] at pref
  obtain ⟨ia,rays⟩ := Line.far_of_mark pref st.phase endpt
  have pos : q ≤ q + (O.d:Int) * L.p := by rw [d]; omega
  constructor
  · refine ⟨ia,fun i hi => ?_⟩
    obtain ⟨l,e⟩ := rays i hi
    refine ⟨L.W ++ sg L.lab (L.pos i) q, wpow L.V O.d ++ D, ?_, ?_, ⟨P,disp.symm⟩⟩
    · rw [e, sg_split L.lab l pos,L.sg_mark st.phase]
      simp only [L,List.append_assoc]
    · rw [List.length_append, Int.natCast_add,length_sg L.lab l]
  apply Int.lt_of_not_ge
  intro early
  change ρ.σ ≤ q at early
  have b0 : Dep L (fun _ => b) ((T).D z) := by
    have hh : Dep L z.val ((T).D z) := (z.dep hX).choose_spec
    rwa [fix] at hh
  obtain ⟨j,hj⟩ := b0
  obtain ⟨_,br⟩ := hj j (Nat.le_refl _)
  have eq := (br.of_mark pref st.phase endpt).1
  have limit : q + (O.d:Int) * L.p ≤ (T).cut n 15 := by
    have ne := Int.lt_of_lt_of_le ((T).off n) ((T).cut_mono n
      (by change (O.d:Int) ≤ 15; omega))
    have dep := (T).dep _ _ _ ((T).symm _ _ _ hit) ne
    exact Int.le_trans eq (Int.le_of_lt (dep.symm ▸ ne : (T).D z < (T).cut n 15))
  let x := ρ.s + (q-ρ.σ)
  let y := x + (O.d:Int)*L.p
  have r1 : ρ.s ≤ x := by unfold x;omega
  have r2 : x ≤ y := by unfold y;omega
  obtain ⟨j₀,read⟩ := ρ.read (Int.le_trans r1 r2) (s:=z.val) hit
    (by unfold Line.Run.at y x;omega)
  obtain ⟨i₀,read⟩ := read j₀ (Nat.le_refl _)
  let i := ia + i₀ + ρ.i₁
  obtain ⟨D',f⟩ := read i (by unfold i;omega)
  obtain ⟨l,g⟩ := rays i (by unfold i;omega)
  rw [fix,sg_split _ r1 r2,←List.append_assoc] at f
  rw [sg_split L.lab l pos,←List.append_assoc] at g
  have Lq := length_sg L.lab l
  have hlen := ρ.len_to (i:=i) (by unfold i;omega) r1
  have eqLen : (ρ.U i ++ sg n.val.lab ρ.s x).length = ((C.ln X).W ++ sg L.lab ((C.ln X).pos i) q).length := by
    rw [List.length_append (as := (C.ln X).W)]
    unfold Line.Run.at x at *
    omega
  have sgLen : (sg n.val.lab x y).length = (sg L.lab q (q + ↑O.d * ↑L.p)).length := by
    have := length_sg n.val.lab r2
    have := length_sg L.lab pos
    unfold y at *
    omega
  have w := List.append_inj (f.symm.trans g) (by simp only [List.length_append, sgLen]; simp only [List.length_append] at eqLen; omega)
  have w' := List.append_inj w.1 eqLen
  apply R.no_mark_on (C.cur X hX) n.cur (n.differ hX).1 st.phase (c' := x)
  constructor
  · rw [←ρ.src_at (i:=i) (by unfold i;omega) r1,w'.1,Line.back,S.ev_append,L.vtx_sg l]
    group
    rfl
  · have result := w'.2.symm
    unfold y at result
    rw [←Int.natCast_mul, sg_eq_seg, sg_eq_seg] at result
    exact result

/-- Read counted phases i+1 ... i+m. The cut before them is in
observer coordinates. The address after them is on the actual line. -/
theorem counted (fix : z.val = fun _ => b) (n : C.Dir X) {i m : Nat}
    (hit : (T).agree z n.e ((T).cut n ((i:Int)+m))) :
    ∃ j₀ : Nat, ∀ j, j₀ ≤ j → ∃ P D,
      (C.ln X).far j b = P ++ wpow n.1.V m ++ D ∧
      (P.length:Int) = (C.ln X).W.length + ((T).cut n i - (C.ln X).pos j) ∧
      n.1.vtx ((n.run hX).q + ((i:Int)+m)*n.1.p) * S.ev D = b := by
  let ρ := n.run hX
  let u := ρ.q + i * (n.1.p:Int)
  let v := ρ.q + ((i:Int)+m) * n.1.p
  have hi : ρ.s ≤ u := by
    have := ρ.q_ge
    have := Int.mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg n.1.p)
    unfold u;omega
  have hv : v = u + m * (n.1.p:Int) := by unfold v u;rw [Int.add_mul]; omega
  have hu : u ≤ v := by
    have := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg n.1.p)
    omega
  have le : ρ.at v ≤ (T).cut n ((i:Int)+m) := by
    change ρ.at v ≤ ρ.at ρ.q + ((i:Int)+m) * n.1.p
    unfold Line.Run.at v;omega
  obtain ⟨k,read⟩ := ρ.read (Int.le_trans hi hu) (s:=z.val) hit le
  obtain ⟨j₀,read⟩ := read k (Nat.le_refl _)
  refine ⟨j₀ + ρ.i₁,fun j hj => ?_⟩
  obtain ⟨D,f⟩ := read j (by omega)
  rw [fix] at f
  have addr := ρ.src_at (i:=j) (by omega) (Int.le_trans hi hu)
  refine ⟨ρ.U j ++ sg n.1.lab ρ.s u,D,?_,?_,?_⟩
  · rw [sg_split n.1.lab hi hu,n.1.sg_phase (ρ.q_phase.add i) m hv,
        ←List.append_assoc] at f
    exact f
  · rw [ρ.len_to (by omega) hi]
    change _ = _ + (ρ.at ρ.q + (i:Int)*n.1.p - _)
    unfold Line.Run.at u;omega
  · change n.1.vtx v * S.ev D = b
    rw [←addr,mul_assoc,← S.ev_append,← f,Line.far,O.ev_pref]; group

/-- (4.2), 2, from the b end. The maximum nine lost phases
uses Keep3 only after proving a miss at phase six. -/
theorem reverse (d : O.d = 6) (fr : Framed O) (three : Lost3 O)
    (fix : z.val = fun _ => b) (a0 : Dep (C.ln X) (fun _ => a) da)
    (ahead : (T).D z < da) (n : C.Dir X)
    (hit : (T).agree z n.e ((T).cut n 15)) :
    Common (C.ln X) a b ((T).cut n 9) := by
  let ℓ := C.ln X
  let db := (T).D z
  have dep : Dep ℓ z.val db := (z.dep hX).choose_spec
  rw [fix] at dep
  obtain ⟨j,h⟩ := a0
  obtain ⟨j',h'⟩ := dep
  obtain ⟨lA,ra⟩ := h j (Nat.le_refl _)
  obtain ⟨lB,rb⟩ := h' j' (Nat.le_refl _)
  obtain ⟨ia,fa⟩ := ra.reads
  obtain ⟨ib,fb⟩ := rb.reads
  obtain ⟨ir,g⟩ := counted (hX:=hX) fix n (i:=0) (m:=15) hit
  have timed : db < (T).cut n 6 := by
    have small : (T).D n.e < (T).cut n 6 := by
      have e : (T).d = 6 := by change (O.d:Int) = 6;omega
      rw [←e]; exact (T).off n
    have depEq := (T).dep _ _ _ ((T).symm _ _ _ hit)
      (Int.lt_of_lt_of_le small ((T).cut_mono n (by decide)))
    unfold db; rw [depEq]; exact small
  refine ⟨ia+ib+ir,fun i hi => ?_⟩
  obtain ⟨_,fi⟩ := fa i (by omega)
  obtain ⟨early,fj⟩ := fb i (by omega)
  obtain ⟨P,D,word,psize,_⟩ := g i (by omega)
  have miss : ¬ Head P n.1.V (ℓ.far i a) 6 := by
    have len : ℓ.W.length + (db-ℓ.pos i) < ((P++wpow n.1.V 6).length:Int) := by
      rw [List.length_append,length_wpow,n.1.length_V]
      change db < (T).a n + 6*(n.1.p:Int) at timed
      change (P.length:Int) = ℓ.W.length + ((T).a n + (0:Int)*(n.1.p:Int) - ℓ.pos i) at psize
      omega
    have eq : ℓ.far i b = P ++ wpow n.1.V 6 ++ (wpow n.1.V 9 ++ D) := by
      rw [word,←List.append_assoc,List.append_assoc P (wpow n.1.V 6),←wpow_add]
    cases lB with
    | nil =>
      have sz := congrArg List.length (eq.symm.trans fj)
      simp only [List.length_append,List.length_nil] at sz len
      have := length_sg ℓ.lab early
      omega
    | cons x lB =>
      letI := LapD.leastModel
      exact missed_start i lA da db ahead fi eq fj (rb.stop x lB rfl) early len
  have six := fr _ n.1.lapV
  rw [d] at six
  have right : Tail n.1.V D (O.pref (a⁻¹*b)) 6 := by
    have e : O.pref ((ℓ.back i)⁻¹ * a * (a⁻¹ * b)) = P ++ wpow n.1.V 15 ++ D := by
      rwa [show (ℓ.back i)⁻¹ * a * (a⁻¹ * b) = (ℓ.back i)⁻¹ * b by group]
    exact SixWindow.retain (q:=5) six (three _ n.1.lapV ⟨_,_,n.1.crossV⟩) e (by decide) miss
  refine ⟨P ++ wpow n.1.V 9,wpow n.1.V 6 ++ D,?_,?_,right⟩
  · rw [word,←List.append_assoc,List.append_assoc P (wpow n.1.V 9),←wpow_add]
  · rw [List.length_append,length_wpow,n.1.length_V]
    change (P.length:Int) = _ + ((T).a n + (0:Int)*(n.1.p:Int) - _) at psize
    change _ = _ + ((T).a n + 9*(n.1.p:Int) - _)
    omega

/-- A common suffix starting before the count carries the actual
display and the whole remaining word at their original address. -/
theorem display {k : Int} (fix : z.val = fun _ => b) (n : C.Dir X)
    (hit : (T).agree z n.e ((T).cut n 15))
    (co : Common (C.ln X) a b k) (before : k ≤ (T).a n) :
    ∃ P D, O.pref (a⁻¹*b) = P ++ wpow n.1.V 15 ++ D ∧
      n.1.vtx ((n.run hX).q + 15*n.1.p) * S.ev D = b := by
  obtain ⟨i,ca⟩ := co
  obtain ⟨j,cb⟩ := counted (hX:=hX) fix n (i:=0) (m:=15) hit
  obtain ⟨P,D,f,ps,post⟩ := ca (i+j) (by omega)
  obtain ⟨Q,E,g,qs,vtx⟩ := cb (i+j) (by omega)
  rw [List.append_assoc] at g
  have le : P.length ≤ Q.length := by
    change (Q.length:Int) = _ + ((T).a n + (0:Int)*(n.1.p:Int) - _) at qs
    omega
  obtain ⟨_,_,eq⟩ := prefix_cut (f.symm.trans g) le
  obtain ⟨W,w⟩ := post
  rw [eq,←List.append_assoc,←List.append_assoc] at w
  exact ⟨_,_,w.symm,vtx⟩

/-- (4.2), 3. The start of a successor is strictly inside the common
suffix of its predecessor. This is a comparison of letters. -/
theorem successor {Γ : Gates.Law} [Gates.Fits (T) Γ] (d : O.d = 6)
    (lo : Γ.lo = 15) (fr : Framed O) (three : Lost3 O)
    (fix : z.val = fun _ => b) (a0 : Dep (C.ln X) (fun _ => a) da)
    (ahead : (T).D z < da) {s : Gates.State (C.Dir X)} {n : C.Dir X}
    (hit : (T).agree z s.line.e (Gates.L (T) Γ s.line))
    (step : Gates.Step (T) Γ z s n) :
    ∃ k, Common (C.ln X) a b k ∧ k < (T).σ n := by
  have first := Gates.Short97.successor_start step hit
  have ht : (T).d = 6 := by change (O.d:Int) = 6;omega
  rw [ht,lo] at first
  unfold Gates.L at hit
  rw [lo] at hit
  exact ⟨_,reverse d fr three fix a0 ahead s.line hit,
    Int.lt_of_le_of_lt ((T).cut_mono _ (by decide)) first⟩

end DecidingD
end Paths.Scene.Measure
