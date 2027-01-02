import InfiniteBurnside.Odd.Medium.TwoArms93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

namespace Paths.Scene.Measure
open Words (Per)
open Tight (dst)
open NoReturn (Separated)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O} {α : Type} {C : Scene R α} {X Y Z : Observer C}
  {a b c t u z : Point C} {w : Int → A} {v : Nat} {P D U : List A} {k : Nat} {x s y h : Int} {g g' : G}

theorem plus_long (d : O.d = 6) (sp : Spot R w v U k x s y) {s₁ N : Nat} (hs : (s₁ : Int) = s) (yN : y < N) {m : Line O} (cm : R.Cur m.V) {a : G}
    (plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O a P w (m.rev.back l) N) {r : Int} {A₁ : List A} (ra : m.rev.IsRay a r A₁) :
    P.length + s₁ + 5 * U.length < A₁.length := by
  apply Nat.lt_of_not_ge
  intro low
  have sz := sp.size
  have k11 := Nat.mul_le_mul_right U.length (show 5 ≤ k - 6 by omega)
  obtain ⟨l₀, plus⟩ := plus
  obtain ⟨l, hl, le, f⟩ := ra.at (l₀ + P.length + N + r.natAbs)
  obtain ⟨T', e⟩ := plus l (by omega)
  have far := m.rev.pos_le l
  have eq : P ++ sg w 0 (0 + ((N : Nat) : Int)) ++ T' = S.winv A₁ ++ sg m.lab (-r) (-(m.rev.pos l)) ++ S.winv m.rev.W := by
    have h1 : O.pref (a⁻¹ * m.rev.back l) = S.winv (m.rev.far l a) := by unfold Line.far; rw [reflect O (m.rev.back l) a]
    rw [f, e] at h1
    rw [sg_eq_seg, List.append_assoc, h1, S.winv_append, S.winv_append, show m.rev.lab = rv S.bar m.lab from rfl, sg_rv, S.winv_winv]
    simp only [List.append_assoc]
  have lA := S.length_winv A₁
  refine sp.clash_right d cm (i := k - 6) (δ := -r + P.length - A₁.length) (by omega) fun j h1 h2 => ?_
  have mm := mid (u₁ := j) (u₂ := j + (-r + P.length - A₁.length)) (k := 1) eq (by omega) (by omega) (by omega) (by omega) (by omega)
  have := seg_get mm (x := 0) (Int.le_refl _) (by omega)
  rwa [Int.add_zero, Int.add_zero] at this

/-- The last fifteen laps of a 34-lap arm depart from the base.
If its first 25 laps were on the base, they would lie in the strip. -/
theorem late_arm (T : Stage R g g' P w v D) {m : Line O} (cm : R.Cur m.V)
    {f : G} {q : Int} {H : List A} (st : Str O g f m q 34 H)
    (long : P.length < H.length) {N : Nat} (le : N ≤ 6*v) (out : ¬ Rch O g P w f N) :
    ∃ j J, Str O g f m j 15 J ∧ ¬ (J ++ wpow m.V 6 <+: O.pref (g⁻¹ * g')) := by
  obtain ⟨E, hE⟩ := st.word
  refine ⟨_, H ++ wpow m.V 19, ⟨st.phase.add 19, ⟨E, ?_⟩, ?_⟩, ?_⟩
  · rw [hE, show 34 = 19 + 15 by decide, wpow_add]; simp only [List.append_assoc]
  · have := m.vtx_sg (show q ≤ q + ((19 : Nat) : Int) * m.p by omega)
    rw [m.sg_phase st.phase 19 rfl, st.src, mul_assoc, ← S.ev_append] at this
    exact this
  · intro pre
    have p : H ++ wpow m.V 25 <+: O.pref (g⁻¹ * g') := by
      rw [show 25 = 19 + 6 by decide, wpow_add, ← List.append_assoc]; exact pre
    by_cases fit : H.length + 25*m.p ≤ P.length + 6*v
    · obtain ⟨E',h'⟩ := p
      have sb : Str O g g' m q 25 H := ⟨st.phase, ⟨E',by rw [← h', List.append_assoc]⟩,st.src⟩
      apply T.cap m.V cm ((H.length : Int) - P.length)
      have l := sb.letters T.reach (x := (H.length : Int) - P.length) (l := 25 * m.p) (by omega) (by omega) (by omega) (by omega)
      rw [m.length_V, ← l, show q + ((P.length : Int) + ((H.length : Int) - P.length) - H.length) = q by omega, ← sg_eq_seg]
      exact m.sg_phase st.phase 25 (by omega)
    · apply out
      apply rch_front.mpr
      have pf := before_take97 (rch_front.mp (T.reach.mono le)) p (by
        rw [List.length_append, length_seg, List.length_append, length_wpow, m.length_V]; omega)
      obtain ⟨E',e⟩ := (st.mono (show 25 ≤ 34 by decide)).word
      exact pf.trans ⟨E',by rw [e, List.append_assoc]⟩

theorem missed_middle [Narrow O] (fr : Framed O) (d : O.d = 6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v)
    {sn : Nat} (hsn : (sn:Int) = s) (left : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (v+1))
    {m : Line O} (wm : C.Way Y.1 m) (ex : Shared m (C.pt a.1) (C.pt b.1) (C.pt c.1))
    (far : 10 ≤ dst (raw Y a) (raw Y u)) : ¬ Rch O (C.pt a.1) P w (C.pt c.1) (sn+U.length) := by
  intro ag
  have sz := sp.size; have p0 := sp.pos; have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have len := Nat.mul_le_mul_right U.length sp.size
  have vp := T.late.v_pos
  obtain ⟨r,hr⟩ : ∃ r : Nat, (r:Int) = s + -1 * v := ⟨(s-v).toNat, by omega⟩
  have sp₁ := sp.shift T.late.per (-1)
  have mark := spot_block T sp₁ (by omega) (by omega) hr 0 (by omega)
  rw [Nat.zero_mul, Nat.add_zero] at mark
  have plus : ∃ l₀ : Nat, ∀ l, l₀ ≤ l → Rch O (C.pt a.1) P w (m.rev.back l) (sn+U.length) := by
    obtain ⟨l₀, ev⟩ := ex.eventual
    exact ⟨l₀, fun l hl => rch_front.mpr ((ev l hl _ (rch_front.mp (T.reach.mono (by omega)))).mp (rch_front.mp ag))⟩
  obtain ⟨e,A₁,ra⟩ := m.rev.exists_ray (C.pt a.1)
  obtain ⟨e',A₂,ru⟩ := m.rev.exists_ray (C.pt u.1)
  have da : Dep m.rev (fun _ => C.pt a.1) e := ⟨0,fun _ _ => ⟨_,ra⟩⟩
  have du : Dep m.rev (fun _ => C.pt u.1) e' := ⟨0,fun _ _ => ⟨_,ru⟩⟩
  have long := plus_long d sp₁ hr (by omega) (wm.cur Y.2) plus ra
  have toM : Visits m.rev (C.pt a.1) P w (r+6*U.length) := by
    obtain ⟨l,h⟩ := plus
    exact Visits.of_eventual ⟨l,fun i hi => (h i hi).mono (by omega)⟩
  rw [stand6 fr d mark ra du toM ⟨0, fun _ _ h => left (h.mono (by omega))⟩ long] at da
  have := close_raw (X:=Y) (a:=a) (b:=u) wm.rev da du
  omega

/-- Case (6.5). The turning line itself gives a departing line. -/
theorem no_left_turn [Ungapped O] [Narrow O] (fr : Framed O) (sep : Separated O) (d : O.d = 6)
    (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f) (edge : Edge93 C d)
    (run : ∃ U t, RoundRun97 R w v U 15 t) (K : Policy C) (eK : K.lap = (policy97 C d).lap) (hh : 46 ≤ h)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U k x s y) (x2 : 2 * (v : Int) < x) (y4 : y < 4 * v)
    (left : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (v + 1))
    (right : Misled C d Z b a c (S.winv D)) {l : Int}
    (q : (views111 K).Turned h l a b Y u c) (zs : (views111 K).Spent h b a Z c) : False := by
  have far : h < dst (K.lap Y.1 a.1) (K.lap Y.1 c.1) := q.finish.far
  have ca := point_cost10 K Y a
  have cc := point_cost10 K Y c
  have wide : 34 + 4 ≤ dst (raw Y a) (raw Y c) := by unfold dst at *; omega
  obtain ⟨m,q₀,H,wm,st⟩ := wide_laps (X:=Y) (a:=a) (b:=c) (k:=34) (by omega) wide
  obtain ⟨o₁,o₂⟩ := ordered (X:=Y) (show O.d ≤ 34 by omega) st
  have ac : (raw Y u + (O.d + 3 + 1) ≤ min (raw Y a) (raw Y b) ∧ max (raw Y a) (raw Y b) + (O.d + 3 + 1) ≤ raw Y c) ∨
      (raw Y c + (O.d + 3 + 1) ≤ min (raw Y a) (raw Y b) ∧ max (raw Y a) (raw Y b) + (O.d + 3 + 1) ≤ raw Y u) := q.across
  have sh : Shared m (C.pt a.1) (C.pt b.1) (C.pt c.1) := shared_far (Y:=Y) d (by
    rcases wm with e|e
    · have := o₁ e; exact .inl ⟨e,by omega⟩
    · have := o₂ e; exact .inr ⟨e,by omega⟩)
  have sh' : Shared m.rev (C.pt a.1) (C.pt b.1) (C.pt u.1) := shared_far (Y:=Y) d (by
    rcases wm with e | e
    · have := o₁ e; exact .inr ⟨by rw [e], by omega⟩
    · have := o₂ e; exact .inl ⟨by rw [e, Line.rev_rev], by omega⟩)
  have off : (K.lap Y.1 a.1 < K.lap Y.1 b.1 ∧ K.lap Y.1 b.1 < K.lap Y.1 c.1) ∨
    (K.lap Y.1 c.1 < K.lap Y.1 b.1 ∧ K.lap Y.1 b.1 < K.lap Y.1 a.1) := q.finish.off
  have ne : Y ≠ Z := by
    intro e
    subst Z
    have : (K.lap Y.1 b.1 < K.lap Y.1 a.1 ∧ K.lap Y.1 a.1 < K.lap Y.1 c.1) ∨
      (K.lap Y.1 c.1 < K.lap Y.1 a.1 ∧ K.lap Y.1 a.1 < K.lap Y.1 b.1) := zs.off
    omega
  have tall : P.length < H.length := by
    apply Nat.lt_of_not_ge
    intro low
    exact medium fr sep d full mv edge T run ⟨_,_,_,wm,st,low,by rw [←eK];omega⟩ right
  let n : C.Dir Z.1 := ⟨m,Y.1,Y.2,distinct ne,wm⟩
  have sz := sp.size; have p0 := sp.pos; have fits := sp.fits
  have xl := sp.xl; have xs := sp.xs; have yl := sp.yl; have yu := sp.yu
  have len := Nat.mul_le_mul_right U.length sp.size
  have vp := T.late.v_pos
  obtain ⟨sn,hsn⟩ : ∃ sn : Nat, (sn:Int) = s := ⟨s.toNat, by omega⟩
  have hno := missed_middle (Y:=Y) fr d T sp x2 y4 hsn left wm sh (by unfold dst; omega)
  have endL := Remote2.left (n:=m) T ⟨sh',sh⟩ (by omega) left
  have pn : Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) (v+1) n.1 := by
    refine ⟨?_, late_arm T (wm.cur Y.2) st tall (by omega) hno⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ := endL
    exact hj (i+j) (by omega) (hi _ (by omega))
  have spr := (sp.reverse).shift (reversed_late T.late).per 6
  have lw := S.length_winv U
  obtain ⟨M', hM'⟩ : ∃ M' : Nat, (M' : Int) = -(s + ((k * U.length : Nat) : Int)) + 6 * v + U.length :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  let N' := M' + 10*U.length
  have outR : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) N' := by
    obtain ⟨L₀,j,I,way,st',low,ne'⟩ := right
    exact one_side_left fr d full mv T.flip spr (by omega) (by omega) way st' low ne' (by unfold N'; rw [lw];omega)
  have bk := spot_block T sp (by omega) (by omega) hsn 0 (by omega)
  have oneR : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) M' :=
    ((T.either fr d bk (C.pt c.1)).resolve_left (fun h => hno (h.mono (by omega)))).mono (by omega)
  obtain ⟨n',pn'⟩ := left_part (X:=Z) fr sep d full mv T.flip spr (by omega) (by omega) right (M:=M') (N:=N')
    (by rw [lw]; omega) (by unfold N'; rw [lw]; omega) oneR outR
  have endR : ∃ p : Nat, ∀ i, p ≤ i → ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (n'.1.back i) M' := by
    rcases settle (O := O) n'.1 (C.pt b.1) (S.winv D ++ seg (rv S.bar w) 0 M') with ⟨p, h⟩ | ⟨p, h⟩
    · exact absurd ⟨p, fun i hi => rch_front.mpr (h i hi)⟩ pn'.1
    · exact ⟨p, fun i hi x => h i hi (rch_front.mp x)⟩
  have sR : ∃ p : Nat, ∀ i, p ≤ i → Rch O (C.pt a.1) P w (n'.1.back i) (sn+U.length) := by
    obtain ⟨p,hp⟩ := endR
    have e : k*U.length = (k-6)*U.length + 6*U.length := by rw [←Nat.add_mul]; congr 1; omega
    have bk' := spot_block T sp (by omega) (by omega) hsn (k-6) (by omega)
    refine ⟨p, fun i hi => ((T.either fr d bk' (n'.1.back i)).resolve_right fun x => hp i hi (x.mono ?_)).mono ?_⟩ <;> omega
  obtain ⟨r,hr⟩ : ∃ r : Nat, (r:Int) = s + -1 * v := ⟨(s-v).toNat, by omega⟩
  have prev := spot_block T (sp.shift T.late.per (-1)) (by omega) (by omega) hr 0 (by omega)
  have sL : ∃ p : Nat, ∀ i, p ≤ i → Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (n.1.back i) N' := by
    obtain ⟨p,hp⟩ := endL
    refine ⟨p, fun i hi => ((T.either fr d prev (m.back i)).resolve_left fun x => hp i hi (x.mono ?_)).mono ?_⟩ <;> (try unfold N') <;> omega
  obtain ⟨q₁,s1⟩ := parts_shows d T n.cur pn hno (by omega) sR
  obtain ⟨q₂,s2⟩ := parts_shows d T.flip n'.cur pn' outR (by unfold N'; omega) sL
  rw [←d] at s1 s2
  have same : n.1 = n'.1 := Scene.directed_contact (L:=n) (M:=n') s1 s2
  obtain ⟨p,hp⟩ := sR
  rw [←same] at hp
  obtain ⟨i,hi⟩ := endL
  exact hi (i+p) (by omega) ((hp _ (by omega)).mono (by omega))

end Paths.Scene.Measure
