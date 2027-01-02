import InfiniteBurnside.Odd.Frame.ClosedSplice
import InfiniteBurnside.Odd.Frame.Collar157

/-!
In the group before the filling, a marked splice either traps the entire
shared word on the displayed line, or preserves the departure at one end.
All comparisons below are of words and addresses.
-/
set_option autoImplicit false
namespace Paths.NoReturn
variable {G A : Type} [Grp G] {S : Gens G A} {O : Old S}
  {L : Line O} {a b z o : G} {P M T Q R : List A} {e q : Int}

def Same (L : Line O) (a b : G) : Prop :=
  ∃ i D E, L.IsRay a i D ∧ L.IsRay b i E

private theorem pref_of {w : List A} {g : G} (h : O.pref g = w) : O.Pref w :=
  h ▸ O.pref_pref g

private theorem after_exit (r : L.IsRay z e R)
    (bl : L.Block a z q O.d) (ph : L.Phase q)
    (h : O.pref (a⁻¹ * z) = P ++ T) (k : O.pref (a⁻¹ * b) = P ++ Q)
    (past : T.length < R.length) : Same L z b := by
  obtain ⟨B,D,f,v⟩ := bl
  obtain ⟨le,rest⟩ := r.of_mark (pref_of f) ph v
  let t := q + (O.d : Int) * L.p
  let J := sg L.lab t e
  have hh : (B ++ wpow L.V O.d ++ J) ++ R = P ++ T := by
    rw [List.append_assoc, ← show D = J ++ R from rest, ← f, h]
  obtain ⟨U,eq,eq'⟩ := suffix_cut hh (Nat.le_of_lt past)
  cases U with
  | nil => simp only [List.nil_append] at eq; rw [eq] at past; omega
  | cons x U =>
    have off := r.stop x (U ++ T) eq
    have d : O.pref (a⁻¹ * b) = B ++ wpow L.V O.d ++ (J ++ x :: (U ++ Q)) := by
      rw [k,eq']; simp only [List.append_assoc,List.cons_append]
    have step := O.ev_pref (a⁻¹ * z)
    rw [f,S.ev_append] at step
    have va : L.vtx t = a * S.ev (B ++ wpow L.V O.d) := by
      apply mul_right_cancel (b := S.ev D)
      rw [show L.vtx t * S.ev D = z from v,mul_assoc,step]; group
    have vb : L.vtx t * S.ev (J ++ x :: (U ++ Q)) = b := by
      rw [va,mul_assoc,← S.ev_append,← d,O.ev_pref]; group
    obtain ⟨f',R',r'⟩ := L.exists_ray b
    obtain ⟨le',cmp⟩ := r'.of_mark (pref_of d) ph vb
    have equal : e = f' := by
      rcases Int.lt_trichotomy e f' with less|same|more
      · obtain ⟨D',hd⟩ := sg_append_eq cmp le less
        exact (off (List.cons.inj hd).1).elim
      · exact same
      · obtain ⟨D',hd⟩ := sg_append_eq cmp.symm le' more
        exact (r'.stop _ _ hd rfl).elim
    exact ⟨e,R,R',r,equal.symm ▸ r'⟩

private theorem between_exits {U V : List A} {r : Int}
    (bl : L.Block a z q O.d) (ph : L.Phase q)
    (src : L.rev.IsRay a r U) (tgt : L.IsRay z e V) :
    O.pref (a⁻¹ * z) = S.winv U ++ sg L.lab (-r) e ++ V := by
  obtain ⟨B,D,f,v⟩ := bl
  have step := O.ev_pref (a⁻¹ * z)
  rw [f,S.ev_append,S.ev_append] at step
  have len : q ≤ q + O.d * (L.p : Int) := by
    have := Int.mul_nonneg (Int.natCast_nonneg O.d) (Int.natCast_nonneg L.p)
    omega
  have m : L.vtx q * (S.ev B)⁻¹ = a := by
    rw [L.vtx_sg len,L.sg_phase ph O.d rfl] at v
    have va : L.vtx q = a * S.ev B := by
      apply mul_right_cancel (b := S.ev (wpow L.V O.d) * S.ev D)
      rw [← mul_assoc, v,mul_assoc,← mul_assoc (S.ev B),step]; group
    rw [va]; group
  obtain ⟨lo,head⟩ := src.before_mark (pref_of f) ph m
  obtain ⟨hi,tail⟩ := tgt.of_mark (pref_of f) ph v
  rw [f,head,tail,sg_split L.lab lo (Int.le_trans len hi),sg_split L.lab len hi,
    L.sg_phase ph O.d rfl]
  simp only [List.append_assoc]

/-- An aligned displayed block either redirects one end with unchanged
departure, or the entire common word lies on its periodic line. -/
theorem one_end {K : List A} (bl : L.Block a z q O.d) (ph : L.Phase q)
    (h : O.pref (a⁻¹ * z) = P ++ M ++ T)
    (k : O.pref (a⁻¹ * b) = P ++ M ++ Q)
    (j : O.pref (o⁻¹ * z) = K ++ M ++ T)
    (off : ∀ i l B D, sg L.lab i l ≠ B ++ M ++ D) :
    Same L z b ∨ Same L.rev a o := by
  obtain ⟨e,V,tgt⟩ := L.exists_ray z
  obtain ⟨r,U,src⟩ := L.rev.exists_ray a
  by_cases vt : T.length < V.length
  · exact .inl (after_exit tgt bl ph h k vt)
  by_cases up : P.length < U.length
  · right
    have az : O.pref (z⁻¹ * a) = S.winv T ++ S.winv M ++ S.winv P := by
      rw [show z⁻¹ * a = (a⁻¹ * z)⁻¹ by group,O.pref_inv,h,
        S.winv_append,S.winv_append,List.append_assoc]
    have oz : O.pref (z⁻¹ * o) = S.winv T ++ S.winv M ++ S.winv K := by
      rw [show z⁻¹ * o = (o⁻¹ * z)⁻¹ by group,O.pref_inv,j,
        S.winv_append,S.winv_append,List.append_assoc]
    exact after_exit src (bl.flip ph) (L.rev_phase (ph.add O.d)) az oz
      (by rwa [S.length_winv])
  have core := between_exits bl ph src tgt
  rw [h,List.append_assoc, List.append_assoc] at core
  obtain ⟨B,_,eq⟩ := prefix_cut core.symm (by rw [S.length_winv]; omega)
  have cc : B ++ M ++ T = sg L.lab (-r) e ++ V := by
    rw [List.append_assoc,eq]
  obtain ⟨D,_,done⟩ := suffix_cut cc (by omega)
  exact (off _ _ B D done).elim

end Paths.NoReturn

namespace Paths.NoReturn
variable {G A G' α : Type} [Grp G] [Grp G'] {S : Gens G A} {S' : Gens G' A}
  {O : Old S} {N : Old S'} {P : Sharp.Proj α}

/-- The interface between two successive preferred languages.
The last field asks only for a displayed block at a large price gap
and a bound on prices of points with identical departures. -/
structure Pass (R : Ranks O) (N : Old S') (T : Sharp.Rot P) where
  pt : G → α
  inj : ∀ {x y}, pt x = pt y → x = y
  plain : ∀ x, ¬P.line (pt x)
  depth : N.d = O.d
  sub : ∀ w, N.Pref w → O.Pref w
  later : ∀ U, N.Lap U → O.Lap U ∧ ¬ R.Cur U
  tight : ∀ w, N.Pref w → ∀ x, P.Tight (pt x) (pt (x * S.ev w))
  kernel : ∀ w, S'.ev w = 1 → T.Orbit (pt (S.ev w)) (pt 1)
  view : ∀ a z Y, P.line Y → 2 * P.H - P.a ≤ P.d Y (pt a) (pt z) →
    ∃ (L : Line O) (q : Int), R.Cur L.V ∧ L.Phase q ∧ L.Block a z q O.d ∧
      (∀ u v, Same L u v ∨ Same L.rev u v → P.d Y (pt u) (pt v) < P.lam)

variable {R : Ranks O} {T : Sharp.Rot P} (J : Pass R N T)
  {U D E X Q K C : List A}

/-- A marked *subword* of the new lap is enough. In the graded
tower this is supplied by Grades.inside without any visibility test
for the new lap itself. -/
def Inside (R : Ranks O) (U : List A) : Prop :=
  ∃ V I W, R.Cur V ∧ U = I ++ wpow V O.d ++ W

private theorem off_line {L : Line O} (cur : R.Cur L.V) (lap : O.Lap U)
    (inside : Inside R U) (i l : Int) (B D : List A) : sg L.lab i l ≠ B ++ U ++ D := by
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
  have short : L.p ≤ V.length := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨k,X,Y,h⟩ := L.seg_in_pow c U.length
    change seg L.lab c U.length = U at onU
    rw [onU,eq] at h
    apply R.shorter V L.V hV cur (by rw [L.length_V]; exact lt) k (X ++ I) (W ++ Y)
    rw [h]
    simp only [List.append_assoc]
  have length := congrArg List.length eq
  rw [List.length_append,List.length_append,length_wpow] at length
  have := O.two_le V.length
  have pos := L.p_pos
  obtain ⟨e,he⟩ : ∃ e, U.length = e + L.p := ⟨U.length - L.p,by omega⟩
  have front : U = seg L.lab c e ++ seg L.lab (c + e) L.p := by
    rw [← seg_add,← he]; exact onU.symm
  have back : U = seg L.lab c L.p ++ seg L.lab c e := by
    have per := seg_per L.per c 1 e
    rw [Int.one_mul] at per
    rw [← per,← seg_add,show L.p + e = U.length by omega]; exact onU.symm
  exact R.unbordered U lap _ _ _ (seg_ne_nil _ _ (by omega)) (seg_ne_nil _ _ pos) front back

include J in
/-- Closing the splice is impossible even if the spliced word is
not itself preferred in the new language. -/
theorem closed_word (u : N.Lap U) (inside : Inside R U)
    (left : N.Pref (X ++ U ++ Q)) (right : N.Pref (K ++ U ++ C)) :
    S'.ev (X ++ U ++ C) ≠ 1 := by
  intro close
  have lap := (J.later U u).1
  obtain ⟨V,I,W,hV,eq⟩ := id inside
  have sp : O.Pref (X ++ U ++ C) := by
    have l := J.sub _ left
    have r := J.sub _ right
    rw [eq] at l r ⊢
    have l' : O.Pref ((X ++ I) ++ wpow V O.d ++ (W ++ Q)) := by
      simpa only [List.append_assoc] using l
    have r' : O.Pref ((K ++ I) ++ wpow V O.d ++ (W ++ C)) := by
      simpa only [List.append_assoc] using r
    simpa only [List.append_assoc] using
      Old.Pref.splice (R.cur_lap _ hV) l' r' (Nat.le_refl _)
  let z := S.ev (X ++ U ++ C)
  let b := S.ev (X ++ U ++ Q)
  let o := z * (S.ev (K ++ U ++ C))⁻¹
  have oo : o * S.ev (K ++ U ++ C) = z := by unfold o; group
  have tl : P.Tight (J.pt 1) (J.pt b) := by
    have t := J.tight _ left 1
    rw [one_mul] at t
    exact t
  have tr := J.tight _ right o
  rw [oo] at tr
  have az : O.pref ((1 : G)⁻¹ * z) = X ++ U ++ C :=
    sp.eq_pref (by unfold z; group)
  have ab : O.pref ((1 : G)⁻¹ * b) = X ++ U ++ Q :=
    (J.sub _ left).eq_pref (by unfold b; group)
  have oz : O.pref (o⁻¹ * z) = K ++ U ++ C :=
    (J.sub _ right).eq_pref (by unfold o; group)
  have zz : z = 1 := by
    apply J.inj
    refine T.closed_splice (J.plain _) (J.plain _) (J.plain _) (J.kernel _ close) tl tr ?_
    intro Y line big
    obtain ⟨L,q,cur,ph,bl,same⟩ := J.view _ _ _ line big
    rcases one_end bl ph az ab oz (off_line cur lap inside) with s|s
    · obtain ⟨i,F,G',f,g⟩ := s
      exact .inl (same b z (.inl ⟨i,G',F,g,f⟩))
    · exact .inr (same 1 o (.inr s))
  have nil := sp.eq_nil zz
  simp only [List.append_eq_nil_iff] at nil
  exact O.lap_ne _ lap nil.1.2

include J in
/-- A single directed remaining lap cannot have the same address
on a → b and o → a. Only its internal block is needed. -/
theorem at_address_of_inside {a b o : G'} (u : N.Lap U) (inside : Inside R U)
    (left : N.pref (a⁻¹ * b) = X ++ U ++ Q) (right : N.pref (o⁻¹ * a) = K ++ U ++ C) :
    a * S'.ev X ≠ o * S'.ev K := by
  intro addr
  have h := N.ev_pref (o⁻¹ * a)
  rw [right,S'.ev_append,S'.ev_append] at h
  apply closed_word J u inside (pref_of left) (pref_of right)
  apply mul_left_cancel (a := a)
  calc
    a * S'.ev (X ++ U ++ C) = (a * S'.ev X) * S'.ev U * S'.ev C := by
      rw [S'.ev_append,S'.ev_append]; group
    _ = o * (o⁻¹ * a) := by rw [addr,← h]; group
    _ = a * 1 := by group

end Paths.NoReturn
