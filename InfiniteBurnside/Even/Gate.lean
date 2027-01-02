import InfiniteBurnside.Even.Strong

/-! Splits, the three-signal lemma and comparison with a fixed observer. -/
namespace EB
open Classical
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ}
variable {X Y Z V W U f f' : ℤ → S.E} {b : Obj S} {a a' x y d e : ℤ}

structure Branch (X : ℤ → S.E) (b : Obj S) (V : ℤ → S.E) (x d : ℤ) : Prop where
  sg : Sg X (Pi X b) V x
  high : d < x + 7 * per V
  dif : Dif (Pi X (.nd (rvl V))) (Pi X b) d
  low : ∀ U a, Sg X (Pi X b) U a → a < x →
    a + 8 * per U ≤ d ∧ (per V ≤ per U → a + 15 * per U ≤ d)
  base : bt X (.nd (rvl V)) = bt X b
  pos : cw X (.nd (rvl V)) = cw X b

theorem branch (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (h : Sg X (Pi X b) U a) (hV : Sg X (Pi X b) V x) (l : a < x) : ∃ d, Branch X b V x d := by
  have p := h.1.1.pos
  have pv := hV.1.1.pos
  have F := fr_of R hX hb o hV
  have s := (F.sg U a l.le).mpr h
  have nv := hV.2.1
  have hz : (Obj.nd V).ok := hV.1.1
  have hz' : (Obj.nd (rvl V)).ok := hV.1.1.rvl
  have ov := off_nd nv
  have ov' := off_nd (nl_rvl nv)
  obtain ⟨c,_,_,bt1⟩ := front R hX hb o hV.1 nv (by omega) hV.2.2.1
  obtain ⟨d,lo,_,cl,ag,ne,_,bt2⟩ := lag R hX hV.1 nv h.1 h.2.1 (sg_ne R hX hb o h hV l) s.2.2.1
  have w := (cl.cw R hX.1 hz ov hz' ov' h.1.1 (x := a) (by omega) (s.2.2.1.mono le_rfl (by omega))).1
  have w' := (c.cw R hX.1 hb o hz ov hV.1.1 (x := x) (by omega) (hV.2.2.1.mono le_rfl (by omega))).1
  have nn := h.nn
  have dif : Dif (pth X (.nd V)) (pth X (.nd (rvl V))) (cw X (.nd V) + d) := by
    refine ⟨fun q hq => (cl.1 q hq).symm, ?_⟩
    rw [Pi_nn (by omega), Pi_nn (by omega), w] at ne
    exact ne.symm
  have high : d < x + 7 * per V := by
    have hd := after_a R (u := .nd (rvl X)) hX.1.rvl hV.1.1 (off_x nv) dif
      (x := cw X (.nd V) + x) (c := -cw X (.nd V)) (m := 7 * per V) le_rfl (fun q l _ => by
        have := F.tl (q - cw X (.nd V)) (by omega)
        rw [Pi_nn (by have := hV.nn; omega), add_sub_cancel] at this
        exact this)
    push_cast at hd; omega
  refine ⟨d,hV,high,⟨fun q hq => (ag q hq).trans (F.ag q (by omega)),by rw [← F.ag d (by omega)]; exact ne⟩,
    ?_,bt2.trans bt1,w.trans w'⟩
  intro W y hW hy
  obtain ⟨e,lo',l',_,ag',ne',_⟩ := lag R hX hV.1 nv hW.1 hW.2.1 (sg_ne R hX hb o hW hV hy)
    ((F.sg W y hy.le).mpr hW).2.2.1
  have eq := Dif.uniq (show Dif _ _ d from ⟨ag,ne⟩) ⟨ag',ne'⟩
  subst eq; exact ⟨lo',l'⟩

theorem Branch.back (D : Branch X b V x d) (h : Sg X (Pi X b) U a) (l : a < x) :
    On (Pi X (.nd (rvl V))) U a (a + 8 * per U) := by
  have := (D.low U a h l).1
  exact fun q h1 h2 => by rw [D.dif.1 q (by omega)]; exact h.2.2.1 q h1 (by omega)

theorem Branch.ordered (D : Branch X b V x d) (B : Branch X b U a e) (l : a < x) : e < d := by
  have := (D.low U a B.sg l).1
  have := B.high
  omega

theorem Branch.extends_run (D : Branch X b V x d) (h : Sg X (Pi X b) U a) (l : a < x)
    (no : ¬ On (Pi X b) U a e) (p : On (Pi X (.nd (rvl V))) U a e) :
    On (Pi X b) U a d ∧ Pi X b d ≠ some (U d) := by
  have := (D.low U a h l).1
  have lt : d < e := by by_contra hc; exact no (fun q h1 h2 => by rw [← D.dif.1 q (by omega)]; exact p q h1 h2)
  exact ⟨fun q h1 h2 => by rw [← D.dif.1 q h2]; exact p q h1 (by omega),
    fun hc => D.dif.2 ((p d (by omega) lt).trans hc.symm)⟩

/-- If W still runs at the split of V, the intervening U overhangs,
has smaller period than both, and is cut off before lap fifteen. -/
theorem several (R : Rules S n) (D : Branch X b V x d)
    (hW : Sg X (Pi X b) W y) (h : Sg X (Pi X b) U a) (l : y < a) (l' : a < x) (on : On (Pi X b) W y d) :
    per U < per W ∧ per U < per V ∧ On (Pi X b) W y (a + 8 * per U) ∧
      ¬ On (Pi X (.nd (rvl V))) U a (a + 15 * per U) := by
  obtain ⟨lo,imp⟩ := D.low _ _ h l'
  have hi := (sg_two R hW h l on).2
  have p : per U < per W := by
    by_contra hc
    have eq := R.contact h.1.1 hW.1.1 (a := a) (b := a + 8 * per U) (fun q l1 l2 =>
      Option.some.inj ((h.2.2.1 q l1 (by omega)).symm.trans (on q (by omega) (by omega)))) (by omega)
    subst eq; exact h.2.2.2 (on _ (by omega) (by have := h.1.1.pos; omega))
  refine ⟨p,lt_of_not_ge (fun c => by have := imp c; omega),on.mono le_rfl lo,fun back => ?_⟩
  exact D.dif.2 ((back d (by omega) hi).trans (h.2.2.1 d (by omega) (by omega)).symm)

/-- The back end of the next signal follows the line for at least 8 laps. -/
theorem bk (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) (h : Sg X (Pi X b) f a) (h' : Sg X (Pi X b) f' a') (hl : a < a') :
    On (Pi X (.nd (rvl f'))) f a (a + 8 * per f) ∧ cw X (.nd (rvl f')) = cw X b ∧
    (per f' ≤ per f → On (Pi X b) f a (a + 39 * per f) → On (Pi X (.nd (rvl f'))) f a (a + 27 * per f)) := by
  have p := h.1.1.pos
  have p' := h'.1.1.pos
  obtain ⟨c1, c2, _, _⟩ := front R hX hb o h'.1 h'.2.1 (y := a' + 27 * per f') (by omega) h'.2.2.1
  have ne := sg_ne R hX hb o h h' hl
  have l1 := (sg_two R h h' hl h.2.2.1).2
  have on : On (Pi X (.nd f')) f a (a + 27 * per f) := fun q h1 h2 => by rw [c2 q (by omega)]; exact h.2.2.1 q h1 h2
  obtain ⟨d, d1, _, d2, d3, _, d5, _⟩ := lag R hX h'.1 h'.2.1 h.1 h.2.1 ne on
  have hz : (Obj.nd f').ok := h'.1.1
  have hz' : (Obj.nd (rvl f')).ok := h'.1.1.rvl
  have o1 := off_nd h'.2.1
  have o2 : Off X (.nd (rvl f')) := off_nd (fun h => h'.2.1 h.rvl_right)
  have h'on : On (Pi X b) f' a' (a' + 7 * per f') := h'.2.2.1.mono le_rfl (by omega)
  refine ⟨fun q h1 h2 => by rw [d3 q (by omega)]; exact on q h1 (by omega), ?_, fun hp h69 => ?_⟩
  · rw [(d2.cw R hX.1 hz o1 hz' o2 h.1.1 (x := a) (by omega) (on.mono le_rfl (by omega))).1,
      (c1.cw R hX.1 hb o hz o1 h'.1.1 (x := a') (by omega) h'on).1]
  · have l2 := (sg_two R h h' hl h69).2
    have on' : On (Pi X (.nd f')) f a (a + 39 * per f) := fun q h1 h2 => by rw [c2 q (by omega)]; exact h69 q h1 h2
    have hd : a + 27 * per f ≤ d := by
      by_contra hc
      have := (d5 f (a + 27 * per f - 1) (a + 39 * per f) h.1 ne (by omega) (on'.mono (by omega) le_rfl)).2 hp
      omega
    exact fun q h1 h2 => by rw [d3 q (by omega)]; exact on q h1 h2

/-- Strong pieces of `Y` and signals. -/
theorem Wi.sg (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b) {N : ℕ} {w σ E : ℤ} (W : Wi X b Y Z N w σ E) (ha : max 0 w < a) (ha' : σ + 15 * per Z ≤ a)
    (he : a + 27 * per f ≤ E) : Sg X (Pi X b) f a ↔ Str Y f a := by
  constructor
  · intro h
    refine ⟨h.1, fun q h1 h2 => ?_, fun hc => h.2.2.2 ?_⟩
    · have := h.2.2.1 q h1 h2
      rw [W.on q (by omega) (by omega)] at this; exact Option.some.inj this
    · rw [W.on _ (by omega) (by have := h.1.1.pos; omega), hc]
  · intro h
    have p := h.1.1.pos
    have on : On (Pi X b) f a (a + 27 * per f) := fun q h1 h2 => by rw [W.on q (by omega) (by omega), h.2.1 q h1 h2]
    have hL := W.hL
    refine ⟨h.1, fun hs => ?_, on, fun hc => h.2.2 ?_⟩
    · exact not_SL R hX hb o (h.1.shf (- cw X b)) (x := cw X b + a) (by omega)
        ((on.pth (by omega)).mono le_rfl (by rw [per_shf]; omega)) (hs.trans (SL.shf f _))
    · rw [W.on _ (by omega) (by omega)] at hc; exact Option.some.inj hc

theorem rvl_tr (k : ℤ) : rvl (tr Y k f) = shf (sh Y ^ k • rvl f) (k * per Y) := by
  unfold tr; rw [rvl_shf, rvl_smul, neg_neg]

/-- One lap later the back end of the next signal looks the same. -/
theorem bk_per (R : Rules S n) (hX : Cur S X) (hf' : Cur S f') (n1 : ¬ SL X f') (n2 : ¬ SL X (tr Y 1 f')) (hf : Cur S f) {w : ℤ}
    (w1 : cw X (.nd (rvl f')) = w) (w2 : cw X (.nd (rvl (tr Y 1 f'))) = w) (ha : 0 ≤ a)
    (h1 : On (Pi X (.nd (rvl f'))) f a (a + 7 * per f)) (h2 : On (Pi X (.nd (rvl (tr Y 1 f')))) (tr Y 1 f) (a + per Y) (a + per Y + 7 * per f)) :
    ∀ q ≥ a, Pi X (.nd (rvl (tr Y 1 f'))) (q + per Y) = (Pi X (.nd (rvl f')) q).map (fun e => sh Y • e) := by
  have p := hf.1.pos
  have hF : rvl (tr Y 1 f') = shf (sh Y • rvl f') (per Y) := by rw [rvl_tr, zpow_one, one_mul]
  have hz : (Obj.nd (sh Y • rvl f')).ok := hf'.1.rvl.smul _
  have n2' : ¬ SL X (sh Y • rvl f') := fun h => n2 (by
    refine h.trans ((SL.shf _ (per Y)).trans ?_); rw [← hF]; exact (SL.rvl _).symm)
  have o2 := off_nd n2'
  have n1' : ¬ SL X (rvl f') := fun h => n1 h.rvl_right
  have hz1 : (Obj.nd (rvl f')).ok := hf'.1.rvl
  have pe : pth X (.nd (rvl (tr Y 1 f'))) = pth X (.nd (sh Y • rvl f')) := by rw [hF]; exact pth_shf R hX.1 hz o2 _
  have sm1 : ∀ q, T (.nd (sh Y • rvl X)) (.nd (sh Y • rvl f')) q = (pth X (.nd (rvl f')) q).map (fun e => sh Y • e) :=
    T_smul R (u := .nd (rvl X)) (v := .nd (rvl f')) hX.1.rvl hz1 (off_nd n1').2 (sh Y)
  have ht : ∀ q, tr Y 1 f (q + per Y) = sh Y • f q := fun q => by have := tr_apply (Y := Y) (f := f) 1 q; rwa [one_mul, zpow_one] at this
  have k1 := h2.pth (by omega)
  rw [w2, pe] at k1
  have k2 := h1.pth (by omega)
  rw [w1] at k2
  have key := (T_ex R (u := .nd (rvl X)) (v := .nd (sh Y • rvl f')) (u' := .nd (sh Y • rvl X)) (v' := .nd (sh Y • rvl f'))
    hX.1.rvl hz (hX.1.rvl.smul _) hz o2.2 (adm_sm (sh Y) (off_nd n1').2) o2.2 ((cur_tr (Y := Y) hf 1).1.shf (-w)) (x := w + (a + per Y))
    (c := - per Y) (m := 7 * per f) (by rw [per_shf, per_tr]) (k1.mono le_rfl (by push_cast; omega)) (fun q h3 h4 => by
      push_cast at h4
      simp only
      rw [sm1, k2 _ (by omega) (by omega)]
      simp only [shf_apply, Option.map_some]
      rw [← ht]; congr 2; ring)).2
  intro q hq
  rw [Pi_nn (by omega), Pi_nn (by omega), w1, w2, pe]
  have := key (w + (q + per Y)) (by omega)
  unfold pth at this ⊢; rw [this]
  have e1 := sm1 (w + (q + per Y) + - per Y)
  rw [e1]; unfold pth; congr 2; ring

/-- Common signals have a common 27-lap prefix, so even a back pass
uses the original gate. -/
theorem pb_gate (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (hV : Sg X (Pi X b) V x) (p : Pb X V U a) (no : ¬ Ps X (Pi X b) U a) :
    On (Pi X (.nd (rvl V))) U a (a + gt X (Pi X b) U a * per U) := by
  have F := fr_of R hX hb o hV
  have l := F.pb R hX hV.1 hV.2.1 p.1
  have h := (F.sg _ _ l.le).mp p.1.1
  obtain ⟨d,D⟩ := branch R hX hb o h hV l
  have lo := (D.low _ _ h l).1
  have len : a + 27 * per U ≤ d := by
    by_contra hc
    exact D.dif.2 ((p.1.2.2.2.1 d (by omega) (by omega)).trans (h.2.2.1 d (by omega) (by omega)).symm)
  rw [← gt_loc R D.dif.1 h len]
  exact (p.2.resolve_left (fun hp => no ((F.ps _ _ l).mp hp))).2

/-- Every signal used in the trace is passed directly or selected by
a later signal. This larger set suffices for trace induction. -/
def Active (X : ℤ → S.E) (b : Obj S) (U : ℤ → S.E) (a : ℤ) : Prop :=
  Ps X (Pi X b) U a ∨ ∃ V x, Sg X (Pi X b) V x ∧ a < x ∧ Pb X V U a

theorem Branch.before (R : Rules S n) (A : Branch X b U a d) (B : Branch X b V x e)
    (lt : d < e) : a < x := by
  rcases lt_trichotomy a x with h | h | h
  · exact h
  · subst h
    have eq := sg_eq R A.sg B.sg
    subst eq; have := A.dif.uniq B.dif; omega
  · have := A.ordered B h; omega

/-- A shortening signal cannot occur in the trace in the presence of
an extension. The contradiction works even for a late trace successor. -/
theorem harmless (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (h : Sg X (Pi X b) f y) (A : Branch X b U a d) (B : Branch X b V x e)
    (l : y < a) (l' : y < x) (cut : d < y + 27 * per f)
    (ext : On (Pi X b) f y e) (stop : Pi X b e ≠ some (f e))
    (short : ¬ On (Pi X b) U a (a + 46 * per U)) : ¬ Active X b U a := by
  have lo := (B.low _ _ h l').1
  have he : y + 27 * per f ≤ e := by
    by_contra hc; exact stop (h.2.2.1 e (by omega) (by omega))
  have ax := A.before R B (by omega)
  obtain ⟨p,q,on,_⟩ := several R B h A.sg l ax ext
  have ov : Overhang X (Pi X b) U a := ⟨f,y,h,l,p,on⟩
  have gate : gt X (Pi X b) U a = 46 := if_pos ov
  have no : ¬ Ps X (Pi X b) U a := fun h => short (by have := h.2; rwa [gate] at this)
  intro act
  obtain ⟨W,z,hW,az,k⟩ := act.resolve_left no
  have pass := pb_gate R hX hb o hW k no
  rw [gate] at pass
  obtain ⟨j,C⟩ := branch R hX hb o A.sg hW az
  obtain ⟨run,miss⟩ := C.extends_run A.sg az short pass
  have lj := (C.low _ _ A.sg az).1
  have hj : a + 27 * per U ≤ j := by
    by_contra hc; exact miss (A.sg.2.2.1 j (by omega) (by omega))
  have bound := (sg_two R h A.sg l ext).2
  have xz := B.before R C (by omega)
  have := (several R C A.sg B.sg ax xz run).1
  omega

/-- Local test for an extending back end. -/
def ExtendsAt (X : ℤ → S.E) (b : Obj S) (f : ℤ → S.E) (a : ℤ) : Prop :=
  ∃ V x, Sg X (Pi X b) V x ∧ a < x ∧ On (Pi X (.nd (rvl V))) f a (a + 39 * per f)

/-- A passed big piece fixes the reading if long enough, or if it has
an extending witness. The bounds are needed only at reaching splits. -/
theorem passed (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (p : Ps X (Pi X b) f a) {v : ℤ} (hv : Vl X f v)
    (reach : ∀ V x d, Branch X b V x d → a < x → On (Pi X b) f a d →
      per V ≤ per f ∧ ¬ On (Pi X b) V x (x + 46 * per V))
    (test : On (Pi X b) f a (a + 39 * per f) ∨ ExtendsAt X b f a) : Rd X b v := by
  refine inh_rd R hX hb o hv p (Active X b) (fun _ _ h _ => Or.inl h) ?_
  intro V x hV l act
  have F := fr_of R hX hb o hV
  refine ⟨?_, fun U c h _ => Or.inr ⟨V,x,hV,F.pb R hX hV.1 hV.2.1 h.1,h⟩⟩
  have frontp := (F.ps _ _ l).mpr p
  obtain ⟨d,D⟩ := branch R hX hb o p.1 hV l
  have lo := (D.low _ _ p.1 l).1
  have pos := p.1.1.1.pos
  refine ⟨⟨frontp.1,p.1.1,p.1.2.1,?_,by rw [D.dif.1 _ (by omega)]; exact p.1.2.2.2⟩,Or.inl frontp⟩
  by_cases cut : d < a + 27 * per f
  · obtain ⟨sm,short⟩ := reach V x d D l (p.1.2.2.1.mono le_rfl cut.le)
    by_cases long : On (Pi X b) f a (a + 39 * per f)
    · exact (bk R hX hb o p.1 hV l).2.2 sm long
    obtain ⟨W,y,hW,l',on⟩ := test.resolve_left long
    obtain ⟨e,B⟩ := branch R hX hb o p.1 hW l'
    obtain ⟨ext,stop⟩ := B.extends_run p.1 l' long on
    exact (harmless R hX hb o p.1 D B l l' cut ext stop short act).elim
  exact fun q h1 h2 => by rw [D.dif.1 q (by omega)]; exact p.1.2.2.1 q h1 h2

theorem unpassed (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (h : Sg X (Pi X b) f a) (g : gt X (Pi X b) f a = 39)
    (short : ¬ On (Pi X b) f a (a + 39 * per f)) (no : ¬ ExtendsAt X b f a)
    (safe : ∀ W y, Sg X (Pi X b) W y → y < a → per f < per W → ¬ On (Pi X b) W y a) :
    Fall X b a := by
  have skip : ¬ Ps X (Pi X b) f a := fun p => short (by have := p.2; rwa [g] at this)
  refine ⟨fun U p => skip (by rwa [sg_eq R h p.1]), ?_⟩
  intro V x hV l
  obtain ⟨d,D⟩ := branch R hX hb o h hV l
  refine ⟨D.base,fun W y hy => ?_⟩
  rcases lt_or_eq_of_le hy with t | t
  · rw [pb_before R hX hb o hV (t.trans l) (fun hw => ⟨d,D.dif.1,fun run => ?_⟩)]
    · simp [t]
    have := (D.low _ _ h l).1
    exact safe W y hw t (several R D hw h t l run).1 (run.mono le_rfl (by omega))
  · subst y
    refine ⟨fun p => ?_,fun p => (lt_irrefl _ p.1).elim⟩
    have eq := sg_eq R ((fr_of R hX hb o hV).sg W a l.le |>.mp p.1.1) h
    subst eq
    have on := pb_gate R hX hb o hV p skip
    rw [g] at on
    exact (no ⟨V,x,hV,l,on⟩).elim

/-- The observer X stays fixed. Exchange with the moved observer at
the marked seven laps compares the two back paths from that start. -/
theorem back39_per (R : Rules S n) (hX : Cur S X) (hb : b.ok) (o : Off X b)
    (h : Sg X (Pi X b) f a) (h' : Sg X (Pi X b) (tr Y 1 f) (a + per Y))
    (k : Sg X (Pi X b) V x) (k' : Sg X (Pi X b) (tr Y 1 V) (x + per Y)) (l : a < x) :
    On (Pi X (.nd (rvl V))) f a (a + 39 * per f) ↔
    On (Pi X (.nd (rvl (tr Y 1 V)))) (tr Y 1 f) (a + per Y) (a + per Y + 39 * per (tr Y 1 f)) := by
  obtain ⟨p,w,_⟩ := bk R hX hb o h k l
  obtain ⟨p',w',_⟩ := bk R hX hb o h' k' (by omega)
  rw [per_tr] at p' ⊢
  have key := bk_per R hX k.1 k.2.1 k'.2.1 h.1 w w' h.nn (p.mono le_rfl (by omega)) (p'.mono le_rfl (by omega))
  have ht : ∀ q, tr Y 1 f (q + per Y) = sh Y • f q := fun q => by
    have := tr_apply (Y := Y) (f := f) 1 q; rwa [one_mul, zpow_one] at this
  constructor
  · intro run q l u
    have := key (q - per Y) (by omega)
    rw [sub_add_cancel, run _ (by omega) (by omega)] at this
    rw [this, ← sub_add_cancel q (per Y : ℤ), ht]; simp
  · intro run q l u
    have := key q l
    rw [run _ (by omega) (by omega), ht] at this
    exact map_sm_inj (g := sh Y) this.symm

end EB
