import InfiniteBurnside.Odd.Frame.InFrame

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Paths.Scene.Measure
open Pin
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S} {R : Ranks O}
    {α : Type} {C : Scene R α}
    {ℓ Y : Line O} {a b x : Point C} {X : Observer C} {w : Int → A} {l r o t : Int} {v : Nat}
variable {s e q : Int} {U J P D H F Y : List A} {A₀ B₀ Z : G}

variable {V V₀ V₁ L N : List A}

theorem cannot_follow {i k : Nat} {x : A} (ray : ℓ.IsRay Z e D)
    (lo : ℓ.pos i ≤ e) (read : ℓ.far i Z = ℓ.W ++ sg ℓ.lab (ℓ.pos i) e ++ D)
    (edge : ℓ.V = x :: L) (hit : ℓ.far i Z = ℓ.W ++ wpow ℓ.V k ++ x :: N)
    (eq : r = ℓ.pos i + k * (ℓ.p:Int)) (early : e ≤ r) : False := by
  rw [read,←ℓ.sg_phase (ℓ.phase_pos i) k eq,List.append_assoc,List.append_assoc] at hit
  have h := List.append_cancel_left hit
  by_cases he : e < r
  · obtain ⟨D',same⟩ := sg_append_eq h lo he
    exact ray.stop _ _ same rfl
  · have same : e = r := by omega
    rw [same] at h
    have ph : ℓ.Phase r := eq.symm ▸ (ℓ.phase_pos i).add k
    apply ray.stop _ _ (List.append_cancel_left h)
    rw [ℓ.V_head edge,same]
    simpa only [Int.add_zero] using (ℓ.lab_phase ph 0).symm

theorem Framed.five (h : Framed O)
    (a : ℓ.IsRay Z e L) (b : ℓ.rev.IsRay Z t N)
    (pr : ℓ.Phase r) (early : e ≤ r) : -t < r + O.e*(ℓ.p:Int) - ℓ.p := by
  apply Int.lt_of_not_ge
  intro late
  have de : O.d = O.e+1 := rfl
  obtain ⟨k,hk⟩ := pr
  obtain ⟨i,large,lo,f⟩ := a.at (k.natAbs+O.d)
  obtain ⟨j,big,hi,g⟩ := b.at (k.natAbs+O.d)
  let m := (i+k-1).toNat
  let n := (j-k-O.e).toNat
  have em : (m:Int) = i+k-1 := by unfold m; omega
  have en : (n:Int) = j-k-O.e := by unfold n; omega
  have total : i+j = m+O.d+n := by omega
  have base : O.pref (((ℓ.back i)⁻¹*Z)*(Z⁻¹*ℓ.rev.back j)) =
      ℓ.W ++ wpow ℓ.V m ++ wpow ℓ.V O.d ++ (wpow ℓ.V n ++ ℓ.Z) := by
    rw [←mul_assoc,mul_assoc _ Z, mul_inv, mul_one]
    change ℓ.far i (ℓ.rev.back j) = _
    rw [ℓ.far_cross (by omega), total, periodic_slide]
  rcases h ℓ.V ℓ.lapV _ _ _ _ base with ⟨x,U,T,edge,hit⟩|⟨U,y,T,last,hit⟩
  · refine cannot_follow (k:=m+1) (r:=r) (N:=T) a lo f edge ?_ ?_ early
    · rw [wpow_succ',←List.append_assoc]; exact hit
    · unfold Line.pos
      rw [Int.natCast_add,em,show ↑i+k-1+((1:Nat):Int) = ↑i+k by omega,Int.add_mul,hk]
      omega
  · have edge : ℓ.rev.V = S.bar y :: S.winv U := by
      rw [ℓ.rev_V,last,S.winv_append,S.winv_singleton,List.singleton_append]
    refine cannot_follow (k:=n+1) (r:=-(r+O.e*ℓ.p-ℓ.p)) (N:=S.winv T) b hi g edge ?_ ?_ (by omega)
    · unfold Line.far
      rw [reflect O Z (ℓ.rev.back j),hit,ℓ.rev_W,ℓ.rev_V,wpow_succ']
      simp only [S.winv_append,S.winv_cons,S.winv_wpow,List.append_assoc,List.cons_append,List.nil_append]
    · rw [Line.rev_pos,Line.rev_p]
      unfold Line.pos
      rw [Int.natCast_add,en,show ↑j-k-O.e+((1:Nat):Int) = ↑j-k-(O.e-1) by omega,
        Int.sub_mul,Int.sub_mul,Int.sub_mul,hk]
      omega

theorem Framed.ungapped (h : Framed O) (gap : ∀ (m : Line O) (f : Nat → G) (e r : Int), Dep m f e → Dep m.rev f r → -r ≤ m.nextPhase e + 3 * m.p) (lost : Lost3 O) : Ungapped O := by
  refine ⟨h, ?_, gap, lost⟩
  rintro m f ⟨e,u,⟨i,di⟩,⟨j,dj⟩,lt,_⟩
  obtain ⟨_,a⟩ := di (i+j) (by omega)
  obtain ⟨_,b⟩ := dj (i+j) (by omega)
  have up : e ≤ m.nextPhase e := (m.up_spec e).1
  have := h.five a b (m.phase_up e) up
  exact (Int.lt_asymm lt this)

end Paths.Scene.Measure
