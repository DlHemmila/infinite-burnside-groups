import InfiniteBurnside.Odd.Medium.Clean93

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
namespace Paths.Scene.Measure.Lap15
open Words
variable [ReadingModel] {A G : Type} [Grp G] {S : Gens G A} {O : Old S}
  {U L M N P D I K Q H J V : List A} {R : Ranks O}
  {α : Type} {C : Scene R α} {X Z : Observer C} {a b c : Point C}
  {w : Int → A} {x s y t z j : Int} {v k r : Nat}

open Gates.L15
local notation "𝕋" => tree X.property
local notation "Λ" => Gates.law97.law
variable {g : G} {o : Int} {β : Nat} {π η ι : C.Dir X.1}

/-- Complete laps 10 through 15 suffice to locate the right endpoint. -/
theorem stops (V : ClockSight X.2 (address X b) w v o β g)
    (sp : Spot R w v U 15 x s y) (vis : (β:Int) ≤ s+9*U.length) (hi : y<5*v)
    (m : C.Dir X.1) (pm : (𝕋).p m = U.length)
    (σ : (𝕋).σ m ≤ o+s+9*U.length) :
    ¬ (𝕋).agree (address X b) ((𝕋).e m) (o+s+16*U.length) := by
  intro on
  have pm' : (m.1.p:Int)=U.length := pm
  have yl := sp.yl;have yu := sp.yu;have p0 := sp.pos
  have sm : (m.run X.2).σ ≤ o+s+9*U.length := σ
  let j := (m.run X.2).s+(o+y-(m.run X.2).σ)
  have hj : (m.run X.2).at j = o+y := by unfold Line.Run.at j;omega
  have rd := (V.read m (x:=j+1) (by unfold Line.Run.at at hj;omega)
    (Line.Agree.mono on (by unfold Line.Run.at at *;omega))
    (by unfold Line.Run.at at *;omega) (by unfold Line.Run.at at *;omega)).2.1
  have a := rd j (by unfold Line.Run.at at *;omega) (by omega) (by omega)
  have b := rd (j-U.length) (by unfold Line.Run.at at *;omega) (by omega) (by unfold Line.Run.at at *;omega)
  apply sp.right
  have r := m.1.per (j-U.length)
  rw [pm',show j-(U.length:Int)+U.length=j by omega] at r
  rw [show (m.run X.2).at (j-U.length)-o=y-U.length by unfold Line.Run.at at *;omega] at b
  rw [hj,show o+y-o=y by omega] at a
  rw [← a,← b,r]

theorem between_small [Ungapped O] (d : O.d = 6)
    (V : ClockSight X.2 (address X b) w v o β g) (sp : Spot R w v U 15 x s y)
    (y4 : y < 4*v) (vis : (β:Int) ≤ s-2*v+9*U.length)
    (uq : Unique R w v U s) (hp : (𝕋).p η = U.length)
    (st : ∃ r : Int, 0 ≤ r ∧ (𝕋).cut η r = o+s-v-v+9*U.length)
    (onh : (𝕋).agree (address X b) ((𝕋).e η) (o+s-v-v+15*U.length))
    (m : C.Dir X.1) (on : counted 𝕋 (address X b) m)
    (l : o+s-v-v+15*U.length < low 𝕋 m)
    (r : low 𝕋 m < o+s-v+15*U.length) : (𝕋).p m < U.length := by
  have yl := sp.yl;have p0 := sp.pos;have fit := sp.fits
  obtain ⟨i,ip,ic⟩ := st
  have dh := d97 (C:=C) d X.2
  have ne : η ≠ m := by
    rintro rfl
    unfold Clock.Tree.cut at ic
    rw [hp] at ic
    rw [low_eq,hp] at l
    have ii : i≤8 := by
      apply Int.le_of_not_gt; intro gt
      have := Int.mul_le_mul_of_nonneg_right (show 9 ≤ i by omega) (by omega : (0:Int)≤U.length)
      omega
    have ha := (𝕋).start η
    have nn := Int.mul_nonneg ip (show (0:Int)≤U.length by omega)
    have ll := Int.mul_le_mul_of_nonneg_right ii (show (0:Int)≤U.length by omega)
    apply stops V (sp.shift V.late.per (-2)) (by omega) (by omega) η hp (by omega)
    exact Gates.down on (by rw [low_eq,hp];omega)
  have st' : o+s-v-v+9*U.length < (𝕋).σ m := by
    apply Int.lt_of_not_ge;intro le
    exact (𝕋).only η m _ i ne (Gates.swap onh (Gates.down on (Int.le_of_lt l))) ip
      (by change _ ≤ (𝕋).cut η i;omega) (by rw [dh,Int.add_mul];unfold Clock.Tree.cut at ic;rw [hp] at ic ⊢;omega)
  have vv := display d V m on (by omega) (by have := (𝕋).start m;omega)
  have le := sp.longest _ _ m.cur vv
  have len : (𝕋).p m = m.1.V.length := by rw [m.1.length_V];rfl
  apply Int.lt_of_not_ge;intro ge
  obtain ⟨i,e⟩ := uq _ _ m.cur (by omega) vv
  rw [low_eq,len] at l r
  by_cases n : i ≤ -2
  · have := Int.mul_le_mul_of_nonneg_right n (show (0:Int)≤v by omega);omega
  · have := Int.mul_le_mul_of_nonneg_right (show -1≤i by omega) (show (0:Int)≤v by omega);omega

structure Fixed (X : Observer C) (b : Point C) (o : Int) (U : List A)
    (s : Int) (g : G) (w : Int → A) (n : C.Dir X.1) : Prop where
  word : n.1.V = U
  loc : (tree X.2).a n = o+s
  start : n.1.vtx (n.run X.2).q = g*S.ev (sg w 0 s)
  on : counted (tree X.2) (address X b) n

theorem Fixed.per (F : Fixed X b o U s g w ι) : (𝕋).p ι = U.length := by
  show (ι.1.p:Int) = _;rw [←ι.1.length_V,F.word]

theorem fixed_on (V : ClockSight X.2 (address X b) w v o β g)
    (d : O.d=6) (full : C.Full) (sp : Spot R w v U 15 x s y)
    (vis : (β:Int)≤x-1) (hi : y≤5*v) :
    ∃ m, Fixed X b o U s g w m ∧ (𝕋).σ m = o+x := by
  obtain ⟨m,hV,ha,hσ,⟨q,_,vt,_,hq⟩,on⟩ := sp.dir V d full vis hi
  refine ⟨m,⟨hV,ha,by rw [hq,vt],?_⟩,hσ⟩
  have pm : (𝕋).p m = U.length := by show (m.1.p:Int)=_;rw [←m.1.length_V,hV]
  unfold counted;rw [low_eq,pm,ha];exact Gates.down on (by omega)

theorem Fixed.moves {m n : C.Dir X.1} (mv : ∀ t, ∃ f, Moves C t f)
    (per : Per w v) (st : 0≤t) (L : Fixed X b o U t g w m) (H : Fixed X b o U (t+v) g w n) :
    move (lapStep S w v g) m = n :=
  (lap_moves mv per (H.word.trans L.word.symm) st (m.run X.2).q_phase
    (n.run X.2).q_phase L.start H.start).1

theorem Fixed.shows {n : C.Dir X.1} (d : O.d = 6) (F : Fixed X b o U s (C.pt a.1*S.ev P) w n)
    (base : enters O (C.pt a.1) (C.pt b.1) P w s U 6)
    (ge : 6≤k) (on : (𝕋).agree ((𝕋).e ((𝕋).rev ι)) ((𝕋).e n) ((𝕋).cut n k)) :
    Often ι.1 (fun y => enters O (C.pt a.1) y P w s U k) := by
  let r := n.run X.2
  have kp : (0:Int) ≤ (k:Int)*n.1.p := Int.mul_nonneg (by omega) (by omega)
  have on' : Line.Agree (C.ln X.1) ι.rev.e.1 n.1.rev.back (r.at (r.q+k*n.1.p)) :=
    Line.Agree.mono on (by change _ ≤ r.at r.q + k*(n.1.p:Int);unfold Line.Run.at;omega)
  rw [ι.e_rev] at on'
  have hq := r.q_ge
  obtain ⟨i₀,showIt⟩ := r.read (x:=r.q+k*n.1.p) (by omega) on' (Int.le_refl _)
  intro i
  obtain ⟨j₀,h⟩ := showIt (i+i₀) (by omega)
  obtain ⟨T,hT⟩ := h (j₀+r.i₁) (by omega)
  rw [sg_split n.1.lab hq (by omega : r.q ≤ r.q+k*n.1.p),n.1.sg_phase r.q_phase k rfl,F.word,
    ←List.append_assoc] at hT
  have he := r.src_at (i:=j₀+r.i₁) (by omega) hq
  have st : C.pt a.1*S.ev (lead P w s) =
      (C.ln X.1).back (j₀+r.i₁) * S.ev (r.U (j₀+r.i₁) ++ sg n.1.lab r.s r.q) := by
    rw [he,lead,S.ev_append,←mul_assoc]; exact F.start.symm
  refine ⟨i+i₀,by omega,T,?_⟩
  exact (transplant d (R.cur_lap _ (F.word ▸ n.cur)) ge base hT
    (t:=ι.1.back (i+i₀)) (by rw [st]; group)).symm
end Paths.Scene.Measure.Lap15
