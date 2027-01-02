import InfiniteBurnside.Odd.Medium.Peak93
import InfiniteBurnside.Odd.Medium.MediumWork93

/-! The last two height comparisons from the one-sided gate tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

def Often (n : Line O) (h : G → Prop) : Prop :=
  ∀ i₀ : Nat, ∃ i, i₀ ≤ i ∧ h (n.back i)

theorem often_all {n : Line O} {a : G}
    (h : Often n (fun e => enters O a e P w s U k)) :
    ∃ i₀ : Nat, ∀ i, i₀ ≤ i → enters O a (n.back i) P w s U k := by
  rcases settle n a (lead P w s ++ wpow U k) with g|⟨i₀,g⟩
  · exact g
  · obtain ⟨i,hi,f⟩ := h i₀
    exact (g i hi f).elim

theorem enters_mono {a c : G} {l : Nat} (h : enters O a c P w s U k) (le : l ≤ k) :
    enters O a c P w s U l := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  refine List.IsPrefix.trans ?_ h
  rw [wpow_add,←List.append_assoc]
  exact List.prefix_append .. 

/-- B3 read from the right. Subtract v to start at B4. -/
def revCut (s : Int) (v : Nat) (U : List A) := -(s+15*(U.length:Int))+6*v

def FarExit (O : Old S) (a b : G) (P D : List A) (w : Int → A)
    (v : Nat) (s : Int) (U : List A) : Prop :=
  ∀ k : Nat, ∃ t : G, enters O a t P w s U k ∧
    ¬ enters O b t (S.winv D) (rv S.bar w) (revCut s v U-v) (S.winv U) 15

def LeftGate (X : Observer C) (a b c : G) (P : List A) (w : Int → A)
    (v : Nat) (s : Int) (U : List A) : Prop :=
  ∃ n : C.Dir X.1, Parts O w v P a b c (s.toNat+U.length) n.1 ∧
    Often n.1 (fun e => enters O a e P w (s-v) U 20)

def RightGate (Z : Observer C) (a b c : G) (P D : List A) (w : Int → A)
    (v : Nat) (s : Int) (U : List A) : Prop :=
  let q := revCut s v U - v
  let L := S.winv D
  let I := S.winv U
  let u := rv S.bar w
  (∃ m : C.Dir Z.1, Parts O u v L b a c (q.toNat+I.length) m.1 ∧ ¬ enters O b c L u q I 11) ∨
  (∃ (m : C.Dir Z.1) (j : Int) (H : List A),
    Str O b c m.1 j 15 H ∧ ¬ H ++ wpow m.1.V 15 <+: O.pref (b⁻¹*a) ∧
    enters O b c L u q I 15 ∧ Often m.1 (fun f => enters O b f L u q I 20) ∧ FarExit O a b P D w v s U)

/-- At the central 15-lap run the suffix of the base word, read backwards,
is exactly the prefix computed from the reversed cut. -/
theorem central_factor {g h : G} (T : Stage R g h P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2*(v:Int)<x) (y4 : y<4*v) :
    ∃ M, O.pref (g⁻¹*h) = lead P w s ++ wpow U 15 ++ M ∧
      S.winv M = lead (S.winv D) (rv S.bar w) (revCut s v U) := by
  have xs := sp.xs
  have yl := sp.yl
  let r := revCut s v U
  have hr : r = -(s+15*(U.length:Int))+6*v := rfl
  let M := sg w (s+15*U.length) (6*v) ++ D
  refine ⟨M,?_,?_⟩
  · obtain ⟨l,hl⟩ : ∃ l : Nat, (l:Int)=s+15*U.length := ⟨_,Int.toNat_of_nonneg (by omega)⟩
    rw [inside sp (by omega) hl (by decide),T.base,seg_eq_sg,seg_eq_sg,Int.zero_add,Int.zero_add,
      hl,show ((6*v:Nat):Int) = 6*(v:Int) by omega,sg_split w (by omega : 0 ≤ s+15*U.length) (by omega : s+15*(U.length:Int) ≤ 6*v)]
    simp only [M,List.append_assoc]
  · unfold M; rw [lead,S.winv_append,sg_rv,show -r=s+15*(U.length:Int)+ -6*v by omega,show -(0:Int)=6*(v:Int)+ -6*v by omega,sg_per T.late.per]

theorem contact_after [Ungapped O] (d : O.d = 6) (cov : NoReturn.Covered O)
    (T : Stage R (C.pt a.1) (C.pt b.1) P w v D)
    (sp : Spot R w v U 15 x s y) (x2 : 2 * (v:Int) < x) (y4 : y < 4*v)
    (hit : enters O (C.pt a.1) (C.pt c.1) P w s U 10)
    (miss : ¬ enters O (C.pt a.1) (C.pt c.1) P w s U 11)
    (left : LeftGate X (C.pt a.1) (C.pt b.1) (C.pt c.1) P w v s U)
    (right : RightGate Z (C.pt a.1) (C.pt b.1) (C.pt c.1) P D w v s U) : False := by
  have fr := Ungapped.framed (O:=O)
  have xs := sp.xs; have yl := sp.yl;have f := sp.fits;have p := sp.pos
  let r := revCut s v U
  let q := r-v
  have hr : r = -(s+15*(U.length:Int))+6*v := rfl
  have hq : q = -(s+15*(U.length:Int))+5*v := by unfold q;omega
  have lw := S.length_winv U
  have spr := sp.reverse.shift (reversed_late T.late).per 6
  rw [show -(s + ((15*U.length:Nat):Int)) + 6*v = r by omega] at spr
  have sq := sp.reverse.shift (reversed_late T.late).per 5
  rw [show -(s + ((15*U.length:Nat):Int)) + 5*v = q by omega] at sq
  have out : ¬ Rch O (C.pt a.1) P w (C.pt c.1) (s.toNat+11*U.length) :=
    fun h => miss ((goes sp (by omega) (k:=11) (by omega) (by decide)).mpr h)
  obtain ⟨n,pn,high⟩ := left
  have mark := spot_block T sp (by omega) (by omega) (sn:=s.toNat) (by omega) 0 (by decide)
  obtain ⟨tail,base,revTail⟩ := central_factor T sp x2 y4
  rcases right with ⟨m,pm,out'⟩|⟨m,j,H,st,dep,bc,far,low⟩
  · have block := spot_block T (sp.shift T.late.per 1) (by omega) (by omega) (sn:=s.toNat+v) (by omega) 9 (by decide)
    have gone : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) (q.toNat+11*U.length) :=
      fun h => out' ((goes sq (by omega) (k:=11) (by omega) (by decide)).mpr h)
    exact split_ends (C:=C) (a:=a) (b:=b) (c:=c) (n:=n) (n':=m) fr d T mark block pn pm
      (by omega) (by change q.toNat+_ ≤ _;omega) (by omega) (by omega) (by omega) out gone
  · have bar := barrier_of_high d cov T sp x2 y4 hit miss n.cur pn.2.choose_spec.choose_spec.1
      pn.2.choose_spec.choose_spec.2 high
    let k := 6 + (S.winv tail).length
    have room : (S.winv tail).length + (S.winv U).length ≤ k * (S.winv U).length := by
      have := Nat.mul_le_mul_left (S.winv tail).length (show 1 ≤ (S.winv U).length by omega)
      unfold k; rw [Nat.add_mul];omega
    obtain ⟨t,⟨J,ft⟩,short⟩ := low (15+k)
    rw [wpow_add,←List.append_assoc (lead P w s)] at ft
    have ban := off16 sp (by omega) (by omega) T.reach
    have six := late_off d cov sp.cur m.cur room (by unfold k;omega) base hit miss ban ft.symm short bc
      (fun i₀ => by obtain ⟨i,hi,e⟩ := far i₀; exact ⟨i,hi,enters_mono e (by decide : 15 ≤ 20)⟩) st dep
    have few : ¬ Rch O (C.pt b.1) (S.winv D) (rv S.bar w) (C.pt c.1) (r.toNat+6*U.length) := by
      intro reach
      have hh := (goes spr (by omega) (k:=6) (by omega) (by decide)).mpr reach
      apply across_ten cov.separated (R.cur_lap _ sp.cur) base hit
      rwa [revTail]
    obtain ⟨i₀,g⟩ := often_all far
    have pm : Parts O (rv S.bar w) v (S.winv D) (C.pt b.1) (C.pt a.1) (C.pt c.1) (r.toNat+U.length) m.1 := by
      refine ⟨?_,j,H,st,six⟩
      rintro ⟨i₁,h⟩
      exact off16 sq (by omega) (by omega) (h (i₀+i₁) (by omega)) (enters_mono (g (i₀+i₁) (by omega)) (by decide))
    refine two_contacts (C:=C) (a:=a) (b:=b) (c:=c) (n:=n) (n':=m) fr d T mark pn pm (by omega)
      (by omega) (by omega) (by omega) out few ⟨i₀,fun i hi => ?_⟩ ?_
    · have h := g i hi
      change enters _ _ _ _ _ q _ _ at h
      rw [hq] at h
      exact (goes sp (by omega) (k:=11) (by omega) (by decide)).mp (bar _ h).1
    · obtain ⟨i,h⟩ := ev_miss pn
      exact ⟨i,fun l hl => ((T.either fr d mark (n.1.back l)).resolve_left fun e => h l hl (e.mono (by omega))).mono (by omega)⟩
end Paths.Scene.Measure.Lap15
