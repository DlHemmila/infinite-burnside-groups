import InfiniteBurnside.Odd.Long.LongScreens
import InfiniteBurnside.Odd.Long.LongC1
import InfiniteBurnside.Odd.Step.EndArms
import InfiniteBurnside.Odd.ThreeLaps.StripRun

/-! Part D. A maximal periodic run and the three missed translates, in either orientation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
namespace Paths.Scene.Measure
open Pin
open Tight (dst)
variable [model121 : ReadingModel] {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} {α : Type} {C : Scene R α} {a b u z c c' : Point C} {X Y Z : Observer C}
    {K : Policy C} {h : Int} {L : Line O} {k v m i j : Nat} {P D U : List A} {w : Int → A} {s : Int}
    {f g t : Mounted C (C.pt a.1) (C.pt b.1)}
variable {y : Mounted C (C.pt a.1) (C.pt b.1)}

/-- Prefer a longest letter period among the runs with at least 34 laps.
If there is no such run, any maximal extension of a 25-lap run works. -/
def SelectD97 (R : Ranks O) (w : Int → A) (U : List A) (k : Nat) : Prop :=
  ∀ V, R.Cur V → ∀ q, seg w q (34*V.length) = wpow V 34 → 34 ≤ k ∧ V.length ≤ U.length

theorem SelectD97.choose (late : Late R w v) (long : ¬Short R w 25) :
    ∃ U k s, LongRun R w v U k s ∧ SelectD97 R w U k := by
  by_cases short : Short R w 34
  · obtain ⟨V,q,cur,pow⟩ := witness97 long
    obtain ⟨k,_,s,_,T,_,_⟩ := exists_long late cur (by decide : 25 ≤ 25) pow
    exact ⟨V,k,s,T,fun V' cv t p => False.elim (short V' cv t p)⟩
  obtain ⟨V,q,cur,pow⟩ := witness97 short
  let Q := fun r => ∃ V, R.Cur V ∧ ∃ q, seg w q (34*V.length) = wpow V 34 ∧ V.length = r
  have bound : ∀ r, Q r → r ≤ v := by
    rintro _ ⟨V,cv,q,p,rfl⟩
    have := fitsTurn late cv (by decide : 2 ≤ 34) p
    omega
  obtain ⟨_,⟨U,cu,t,p,rfl⟩,best⟩ := bounded_peak Q bound (k:=V.length) ⟨V,cur,q,pow,rfl⟩
  obtain ⟨k,_,s,_,T,sz,_⟩ := exists_long late cu (by decide : 25 ≤ 34) p
  exact ⟨U,k,s,T,fun V' cv q' p' => ⟨by omega,best _ ⟨V',cv,q',p',rfl⟩⟩⟩

theorem SelectD97.flip (peak : SelectD97 R w U k) :
    SelectD97 R (rv S.bar w) (S.winv U) k := by
  intro V cv q p
  rw [seg_rv] at p
  have eq := congrArg S.winv p
  rw [S.winv_winv,S.winv_wpow] at eq
  have h := peak _ (R.cur_inv _ cv) (-q - ((34 * V.length : Nat) : Int)) (by rw [S.length_winv]; exact eq)
  rwa [S.length_winv] at h ⊢

structure DRow97 (a b u z : Point C) (P : List A) (w : Int → A) (v : Nat) (D U : List A)
    (k : Nat) (s : Int) (m i j : Nat) (f g t : Mounted C (C.pt a.1) (C.pt b.1)) : Prop where
  run : LongRun R w v U k s
  peak : SelectD97 R w U k
  base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) = P ++ (seg w 0 (m*v) ++ D)
  count : m = i + 3 + j
  li : 1 ≤ i
  lj : 1 ≤ j
  pf : Placed P s v U k i f
  pg : Placed P s v U k (i+1) g
  pt : Placed P s v U k (i+2) t
  ku : Rch O (C.pt a.1) P w (C.pt u.1) v
  kz : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) v
  ml : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (i*v+1)
  mr : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j*v+1)

namespace DRow97

theorem make (six : O.d = 6) (full : C.Full) (late : Late R w v) (long : ¬ Short R w 25)
    (hm : m = i+3+j)
    (base : O.pref ((C.pt a.1)⁻¹*C.pt b.1) = P ++ (seg w 0 (m*v) ++ D))
    (ku : Rch O (C.pt a.1) P w (C.pt u.1) v)
    (kz : Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) v)
    (ml : ¬ Rch O (C.pt a.1) P w (C.pt u.1) (i*v+1))
    (mr : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt z.1) (j*v+1)) :
    ∃ U k s f g t, DRow97 a b u z P w v D U k s m i j f g t := by
  obtain ⟨U,k,s,T,peak⟩ := SelectD97.choose late long
  have vp := late.v_pos
  have li : 1 ≤ i := by
    by_cases e : i = 0
    · exact False.elim (ml (ku.mono (by rw [e,Nat.zero_mul]; omega)))
    · omega
  have lj : 1 ≤ j := by
    by_cases e : j = 0
    · exact False.elim (mr (kz.mono (by rw [e,Nat.zero_mul]; omega)))
    · omega
  obtain ⟨p,B⟩ := T.flanks six full hm (by decide) li lj base ml mr
  exact ⟨U,k,s,p 0,p 1,p 2,T,peak,base,hm,li,lj,B.place 0 (by decide),B.place 1 (by decide),
    B.place 2 (by decide),ku,kz,ml,mr⟩

variable (B : DRow97 a b u z P w v D U k s m i j f g t)
include B

theorem flip :
    DRow97 b a z u (S.winv D) (rv S.bar w) v (S.winv P) (S.winv U) k
      (v - s - ((k*U.length : Nat) : Int)) m j i t.flip g.flip f.flip := by
  have hm := B.count
  refine ⟨B.run.flip,B.peak.flip,base_flip B.run.run.late B.base,by omega,B.lj,B.li,?_,?_,?_,B.kz,?_,B.mr,?_⟩
  · have p := B.pt.flip B.base (by omega)
    rwa [show m-1-(i+2) = j by omega] at p
  · have p := B.pg.flip B.base (by omega)
    rwa [show m-1-(i+1) = j+1 by omega] at p
  · have p := B.pf.flip B.base (by omega)
    rwa [show m-1-i = j+2 by omega] at p
  · rw [S.winv_winv,rv_twice]; exact B.ku
  · rw [S.winv_winv,rv_twice]
    exact B.ml

theorem left (six : O.d = 6) : Flank97 u k f g :=
  B.run.flank six B.base B.li (by have := B.count; omega) B.pf B.pg B.ml

theorem right (six : O.d = 6) : Flank97 z k t.flip g.flip := B.flip.left six

theorem cap_mid : g.B.bounded (g.B.k+1) := by
  have base := B.base
  rw [←List.append_assoc] at base
  exact B.run.bounded base B.pg (by omega) (by have := B.count; omega) (by rw [B.pg.count]; omega)

theorem starts : P.length ≤ f.B.st := by
  have := B.pf.start
  have := B.run.run.fits
  have := Nat.mul_le_mul_right U.length B.run.size
  have := (B.run.run.offsetM (M:=m) B.li (by have := B.count;omega)).1
  unfold Tile.st
  omega

theorem ends : t.B.en ≤ P.length + m*v := by
  have := B.pt.start
  have := B.run.run.fits
  have := Nat.mul_le_mul_right U.length B.run.size
  have := (B.run.run.offsetM (M:=m) (i:=i+2) (by omega) (by have := B.count; have := B.lj; omega)).2
  unfold Tile.en
  rw [B.pt.name,B.pt.count]
  omega

theorem shifts : g.B.st = f.B.st+v ∧ t.B.st = g.B.st+v ∧
    g.B.en = f.B.en+v ∧ t.B.en = g.B.en+v := by
  have a₁ := B.pf.gap B.pg
  have a₂ := B.pg.gap B.pt
  unfold Tile.st Tile.en
  rw [B.pf.count,B.pg.count,B.pt.count,B.pf.name,B.pg.name,B.pt.name]
  omega

end DRow97
end Paths.Scene.Measure
