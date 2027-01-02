import InfiniteBurnside.Odd.Medium.Contact93

/-! Two separated exits, including the early split on the right. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

theorem ev_miss {n : Line O} {a b c : G} {l : Nat} (h : Parts O w v P a b c l n) :
    ∃ p : Nat, ∀ i, p ≤ i → ¬ Rch O a P w (n.back i) l := by
  rcases settle (O:=O) n a (P ++ seg w 0 l) with ⟨p,g⟩ | ⟨p,g⟩
  · exact absurd ⟨p, fun i hi => rch_front.mpr (g i hi)⟩ h.1
  · exact ⟨p,fun i hi x => g i hi (rch_front.mp x)⟩

theorem two_contacts [Ungapped O] (fr : Framed O) (d : O.d = 6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    {l m i o u : Nat} {n : C.Dir X.1} {n' : C.Dir Z.1}
    (mark : Six6 O w v U u)
    (pn : Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) l n.1)
    (pn' : Parts O (rv S.bar w) v (S.winv D) (C.pt b.1) (C.pt a.1) (C.pt c.1) m n'.1)
    (lm : l ≤ u + U.length) (rm : m ≤ 6*v-(u+5*U.length))
    (ii : i ≤ 6*v) (oo : o ≤ 6*v)
    (out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) i)
    (out' : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) o)
    (sees : ∃ p : Nat, ∀ j, p ≤ j → Rch O (C.pt a.1) P w (n'.1.back j) i)
    (sees' : ∃ p : Nat, ∀ j, p ≤ j → Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (n.1.back j) o) : False := by
  obtain ⟨_,sh⟩ := parts_shows d T n.cur pn out ii sees
  obtain ⟨_,sh'⟩ := parts_shows d T.flip n'.cur pn' out' oo sees'
  rw [← d] at sh sh'
  have same : n.1 = n'.1 := Scene.directed_contact (L:=n) (M:=n') sh sh'
  obtain ⟨p,h⟩ := ev_miss pn
  obtain ⟨p',h'⟩ := ev_miss pn'
  rw [← same] at h'
  rcases T.either fr d mark (n.1.back (p+p')) with g|g
  · exact h _ (by omega) (g.mono lm)
  · exact h' _ (by omega) (g.mono rm)

theorem split_ends [Ungapped O] (fr : Framed O) (d : O.d = 6)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    {l m i o u f : Nat} {n : C.Dir X.1} {n' : C.Dir Z.1}
    (left : Six6 O w v U u) (right : Six6 O w v V f)
    (pn : Parts O w v P (C.pt a.1) (C.pt b.1) (C.pt c.1) l n.1)
    (pn' : Parts O (rv S.bar w) v (S.winv D) (C.pt b.1) (C.pt a.1) (C.pt c.1) m n'.1)
    (lm : l ≤ u + U.length) (rm : m ≤ 6*v-(f+5*V.length))
    (order : u+5*U.length ≤ f+5*V.length)
    (ii : i ≤ f + V.length) (oo : o ≤ 6*v-(u+5*U.length))
    (out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) i)
    (out' : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) o) : False := by
  have := right.fit
  refine two_contacts (C:=C) (a:=a) (b:=b) (c:=c) (n:=n) (n':=n') fr d T left pn pn' lm (by omega)
    (by omega) (by omega) out out' ?_ ?_
  · obtain ⟨p,h⟩ := ev_miss pn'
    exact ⟨p,fun j hj => ((T.either fr d right (n'.1.back j)).resolve_right fun k => h j hj (k.mono rm)).mono ii⟩
  · obtain ⟨p,h⟩ := ev_miss pn
    exact ⟨p,fun j hj => ((T.either fr d left (n.1.back j)).resolve_left fun k => h j hj (k.mono lm)).mono oo⟩

theorem second [Ungapped O] (fr : Framed O) (cov : NoReturn.Covered O)
    (d : O.d = 6) (full : C.Full) (mv : ∀ t, ∃ f, Moves C t f)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2 * (v:Int) < x) (y4 : y < 4*v)
    (left : Misled C d X a b c P) (right : Misled C d Z b a c (S.winv D))
    (ir : (r:Int) = s + 10*U.length) (ac : Rch O (C.pt a.1) P w (C.pt c.1) r)
    (sp' : Spot R w v V k j t z) (j2 : 2 * (v:Int) < j) (z4 : z < 4*v)
    (eq : V.length = U.length) (far : s + 14 * U.length < t) : False := by
  have xs := sp.xs;have yl := sp.yl;have f := sp.fits;have p := sp.pos
  have hj := sp'.xs;have hz := sp'.yl; have hf := Nat.mul_le_mul_right V.length sp'.size
  let l := s.toNat+U.length
  let m := 6*v - (t.toNat+k*V.length) + V.length
  let i := s.toNat+11*U.length
  let o := 6*v - (t.toNat+k*V.length) + 11*V.length
  have hl : (l:Int) = s + U.length := by unfold l;omega
  have hi : (i:Int) = s + 11*U.length := by unfold i;omega
  have out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) i := by
    obtain ⟨_,_,_,g,h,r',ne⟩ := left
    exact one_side_left fr d full mv T sp x2 y4 g h r' ne (by omega)
  have spr := sp'.reverse.shift (reversed_late T.late).per 6
  have lw := S.length_winv V
  have hm : (m:Int) = -(t + ((k*V.length:Nat):Int))+6*v+(S.winv V).length := by unfold m;omega
  have ho : (o:Int) = -(t + ((k*V.length:Nat):Int))+6*v+11*(S.winv V).length := by unfold o;omega
  have out' : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) o := by
    obtain ⟨_,_,_,g,h,r',ne⟩ := right
    exact one_side_left fr d full mv T.flip spr (by omega) (by omega) g h r' ne (by omega)
  have mark := spot_block T sp' (by omega) (by omega) (sn:=t.toNat) (by omega) (k-6) (by have := sp'.size;omega)
  have h6 : (k-6)*V.length + 6*V.length = k*V.length := by rw [←Nat.add_mul,Nat.sub_add_cancel (by have := sp'.size;omega)]
  have oneR := (T.either fr d mark (C.pt c.1)).resolve_left (fun h => out (h.mono (by omega)))
  obtain ⟨n,pn⟩ := left_part fr cov.separated d full mv T sp x2 y4 left hl hi (ac.mono (by omega)) out
  obtain ⟨l',pl⟩ := left_part fr cov.separated d full mv T.flip spr (by omega) (by omega) right hm ho (oneR.mono (by omega)) out'
  exact split_ends (C:=C) (a:=a) (b:=b) (c:=c) (n:=n) (n':=l') fr d T
    (spot_block T sp (by omega) (by omega) (sn:=s.toNat) (by omega) 0 (by decide)) mark
    pn pl (by omega) (by omega) (by omega) (by omega) (by omega) out out'
end Paths.Scene.Measure.Lap15
