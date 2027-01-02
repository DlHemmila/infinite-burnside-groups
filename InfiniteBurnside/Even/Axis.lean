import InfiniteBurnside.Even.Out
import InfiniteBurnside.Even.Limit

/-! A finite comparison on an actual translated line.  The direction of
the line is chosen so that the translation is positive. -/
namespace EB

set_option autoImplicit false
variable {G : Type} [Group G] {S : PathSys G} {n : Nat} {f : Int → S.E}

theorem leastNat {P : Nat → Prop} (p : ∃ k, P k) : ∃ k, P k ∧ ∀ i, P i → k ≤ i := by
  classical
  exact ⟨Nat.find p,Nat.find_spec p,fun _ => Nat.find_min' p⟩

/-- Find an incoming block from any point using the path to the end. -/
theorem startsBlock (R : Rules S n) (h : Lin S f) (a : G) :
    ∃ p : Nat, ∃ b c, At (S.path a b) p f c (15 * per f) := by
  obtain ⟨e,p,c,onf,stable⟩ := exists_out R h a
  obtain ⟨k,hk⟩ := stable (p + 15 * per f)
  refine ⟨p,sh f ^ k,c,fun i hi => ?_⟩
  rw [hk k (Nat.le_refl _) (p+i) (by omega), onf]

/-- Extend an occurrence to any length, with no change of entrance. -/
theorem extendBlock (R : Rules S n) (h : Lin S f) {a b : G} {p : Nat} {c : Int}
    (start : At (S.path a b) p f c (15 * per f)) (k : Nat) :
    ∃ v, At (S.path a v) p f c (15 * per f + k) := by
  have hp := h.pos
  have l := start.len (by omega)
  obtain ⟨u,v,I,J,hv⟩ := h.occ c (15*per f + k)
  have t := start.split (by omega)
  rw [seg_add,← List.append_assoc,List.append_assoc _ (seg f (c+_) k)] at hv
  have eq := R.exch (h.block c (show 7*per f ≤ 15*per f by omega)) t hv.symm
  rw [← List.append_assoc, List.append_assoc _ (seg f c _), ← seg_add] at eq
  have q := at_of_split eq
  rw [List.length_take, Nat.min_eq_left (by omega)] at q
  exact ⟨v,q⟩

/-- The first index of an incoming ray has a minimum. Choosing a
shortest incoming prefix avoids a compactness argument on two ends. -/
theorem entrance (R : Rules S n) (h : Lin S f) (a : G) :
    ∃ b c p, At (S.path a b) p f c (15*per f) ∧
      ∀ v d j, At (S.path a v) j f d (15*per f) → c ≤ d := by
  obtain ⟨p,⟨b,c,occ⟩,least⟩ := leastNat (startsBlock R h a)
  refine ⟨b,c,p,occ,?_⟩
  intro v d j hit
  apply Int.le_of_not_gt
  intro lt
  obtain ⟨w,long⟩ := extendBlock R h hit (c-d).toNat
  have same := long.mono (c-d).toNat (15*per f) (by omega)
  rw [show d + ((c-d).toNat : Int) = c by omega] at same
  have pos := (R.same_start h (show 7*per f ≤ 15*per f by omega) occ same).1
  have minj := least j ⟨v,d,hit⟩
  omega

/-- The path between a point and its translate contains at least
L - 15r - 1 edges on f when the shift is L > 15r. -/
theorem longTranslate (R : Rules S n) (h : Lin S f) (a u : G) (m : Nat)
    {L : Int} (move : ∀ i, u • f i = f (i + L)) (space : 15 * (per f : Int) + m < L) :
    ∃ c p, At (S.path a (u*a)) p f c m := by
  obtain ⟨b,c,p,hit,minimal⟩ := entrance R h a
  let r := 15*per f
  obtain ⟨v,long⟩ := extendBlock R h hit (m+r)
  have gate := long.mono m r (by omega)
  rcases R.fk (u*a) h (Nat.le_refl _) gate with front | ⟨d,hd,_,suffix⟩
  · refine ⟨c,p,fun i hi => ?_⟩
    rw [front (p+i) (by omega)]
    exact long i (by omega)
  · have atEnd : At (S.path a (u⁻¹*v)) (((p+m+r : Nat) : Int)+d).toNat f
        (c+m+r-L) r := by
      intro i hi
      have endEq := suffix (p+m+r+i) (by omega)
      have val := long (m+r+i) (by omega)
      rw [show p + (m+r+i) = p+m+r+i by omega] at val
      have back := smul_getElem? (S := S) u⁻¹ (u*a) v (((p+m+r+i : Nat) : Int)+d).toNat
      rw [inv_mul_cancel_left, endEq, val, Option.map_some, shift_inv move] at back
      rw [show (((p+m+r : Nat) : Int)+d).toNat + i =
          (((p+m+r+i : Nat) : Int)+d).toNat by omega, back]
      congr 2
      omega
    have := minimal _ _ _ atEnd
    unfold r at *
    omega

theorem detect31 (R : Rules S n) (h : Lin S f) (a u : G)
    {s : Int} (move : ∀ i, u • f i = f (i+s)) (pos : 0 < s) :
    ∃ c p, At (S.path a (u ^ (31 : Nat)*a)) p f c (15*per f) := by
  have le := per_le (S := S) (f := f) (s := s.toNat) (by omega)
    (g := u) (fun i => by rw [move, Int.toNat_of_nonneg (by omega)])
  apply longTranslate R h a _ _ (shift_pow move 31)
  omega

end EB
