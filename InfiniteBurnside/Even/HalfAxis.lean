import InfiniteBurnside.Even.Exit
import InfiniteBurnside.Even.Tile

/-! An exact half-turn of a reduced representative produces a periodic
line made of crossing edges and the complete paths between them. -/
namespace EB
variable {G : Type} [Group G] {S : PathSys G} {n : ℕ} (R : Rules S n) (hn : 239 < n)
variable {g : G} {X : OO S}

noncomputable def lapEdges (g : G) (X : OO S) : List (NE S) :=
  RR R hn X (g • X) ++ [crO (g • X) ((rot R hn).cp (g • X) X)
    ((rot R hn).cp (g • X) (g • (g • X)))]

theorem half_step (red : (rot R hn).Reduced g) (hX : (rot R hn).L X)
    (tie : (rot R hn).turn g X = 2 * n) {Z : OO S}
    (a : (rot R hn).Ahead g X Z) (t : (rot R hn).Tight X Z) :
    (rot R hn).Ahead g X (g • Z) ∧ (rot R hn).Tight X (g • Z) ∧
    RR R hn X (g • Z) = lapEdges R hn g X ++ (RR R hn X Z).map (fun e => g • e) := by
  have big : 239 < (rot R hn).turn g X := by omega
  have ne := (rot R hn).forward_ne big
  obtain ⟨u,v,p⟩ := (rot R hn).extend_ahead red hX big a t
  refine ⟨u,v,?_⟩
  have k : (rot R hn).Tie X (g • Z) (g • X) :=
    ⟨(rot R hn).L_smul g X hX,ne,fun e => a.1 (smul_left_cancel g e.symm),p.trans tie⟩
  have c : (rot R hn).cp X Z = (rot R hn).cp X (g • X) :=
    (rot R hn).cp_congr (by rw [a.2,sub_self]; exact dvd_zero _)
  have d : (rot R hn).cp (g • X) (g • Z) = (rot R hn).cp (g • X) (g • (g • X)) := by
    rw [← (rot R hn).cp_smul g a.1, ← (rot R hn).cp_smul g ne,c]
  rw [RR_split R hn v k,RR_smul R hn t,d,lapEdges,List.append_assoc,List.singleton_append]

noncomputable def lap (g : G) (X : OO S) : List (newS R hn).E :=
  (lapEdges R hn g X).map (Orb.mk (KD R hn))

/-- No need to identify the next tie: any other ties are included in RR. -/
theorem half_prefix (red : (rot R hn).Reduced g) (hX : (rot R hn).L X)
    (tie : (rot R hn).turn g X = 2 * n) (k : ℕ) :
    ∃ b : G, (rot R hn).Ahead g X (.inl b) ∧ (rot R hn).Tight X (.inl b) ∧
    Tiling.laps (g : QQ R hn) (lap R hn g X) k <+:
      (RR R hn X (.inl b)).map (Orb.mk (KD R hn)) := by
  induction k with
  | zero =>
    obtain ⟨b,t,u⟩ := end_ahead R hn red hX (by omega)
    exact ⟨b,u,t,by simp [Tiling.laps]⟩
  | succ k ih =>
    obtain ⟨b,a,t,W,e⟩ := ih
    obtain ⟨a',t',p⟩ := half_step R hn red hX tie a t
    refine ⟨g*b,a',t', W.map (fun x => (g : QQ R hn) • x),?_⟩
    change _ = (RR R hn X (g • Sum.inl b)).map (Orb.mk _)
    rw [p,List.map_append,Tiling.laps,List.append_assoc,← List.map_append,e]
    unfold lap
    simp only [List.map_map]
    rfl

theorem half_axis (red : (rot R hn).Reduced g) (hX : (rot R hn).L X)
    (tie : (rot R hn).turn g X = 2 * n) : Translates (newS R hn) (g : QQ R hn) := by
  have big : 239 < (rot R hn).turn g X := by omega
  obtain ⟨a,ta,pa⟩ := end_ahead R hn (red.inv _) hX (by rw [Rot.turn_inv]; exact big)
  apply Tiling.from_laps (l := lap R hn g X) (by simp [lap,lapEdges])
  intro k
  obtain ⟨b,pb,tb,U,e⟩ := half_prefix R hn red hX tie k
  have s : (rot R hn).Tie (.inl a) (.inl b) X := by
    refine ⟨hX,pa.1.symm,pb.1.symm,?_⟩
    unfold Rot.d
    rw [pa.2,pb.2]
    exact tie
  have t : (rot R hn).Tight (.inl a) (.inl b) :=
    ((rot R hn).glue_tight hX pa.1 pb.1 (by rw [s.2.2.2];omega) s.2.2.2.le).mpr ⟨ta.symm _,tb⟩
  refine ⟨a,b,?_⟩
  change _ <:+: qpath R hn a b
  rw [qpath_eq R hn t,RR_split R hn t s,List.map_append,List.map_cons,← e]
  exact ⟨(RR R hn (.inl a) X).map (Orb.mk (KD R hn)) ++
    [Orb.mk (KD R hn) (crO X ((rot R hn).cp X (.inl a)) ((rot R hn).cp X (.inl b)))],
    U,by simp [List.append_assoc]⟩
end EB
