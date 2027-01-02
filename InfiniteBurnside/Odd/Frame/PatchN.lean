import InfiniteBurnside.Odd.Frame.TriangleN
import InfiniteBurnside.Odd.Frame.Seams

/-! # Crossing over for the new preferred words

From `P Vᵈ T` and `Q Vᵈ S` follows `P Vᵏ S` for every `k ≥ d` (`splice_close`). This is a part
of (8.8) of docs/odd.md. -/

set_option linter.unusedSectionVars false
variable [model121 : Paths.Scene.ReadingModel]

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Paths.Scene.Measure.RealN
open Policy.SafeN
variable {G : Type} [Grp G] {A : Type} {S : Gens G A} {O : Old S}
    {R : Ranks O} [Ungapped O] [Narrow O] {r₀ : Raw R} {d : 6 ≤ O.d} {n : Int} {hn : Room O.d n}
    {odd : n % 2 = 1}
local notation "π" => coord r₀ d n hn

variable {w : Int → A} {v : Nat} {U V P D L N : List A} {a b c u z : G}

def Big {α : Type} (P : Sharp.Proj α) (a b X : α) : Prop := P.line X ∧ P.H < P.d X a b

theorem gap_comm {α : Type} {P : Sharp.Proj α} {X a b : α} :
    P.d X a b = P.d X b a := by
  unfold Sharp.Proj.d Tight.dst
  omega

theorem viol_of_not_tight (hodd : n % 2 = 1) {a z : G} (h : ¬ Close r₀ d n hn a z) :
    ∃ X, Big (π) (.point a) (.point z) X := by
  apply Classical.byContradiction
  intro hc
  apply h
  intro X lX hX
  have na : (Obj.point a : Obj R) ≠ X := fun e => by subst e; exact lX
  have ne := (turns r₀ d n hn hodd).no_tie lX na (Ne.symm hX)
  have le : ¬ (π).H < (π).d X (.point a) (.point z) := fun j => hc ⟨X,lX,j⟩
  omega

theorem sits_left {V P₀ B P : List A} {a u c : G} {k m : Nat} {X : Obj R} {nn : Line O} {q : Int}
    {N : Nat} (hN : N = O.d + (Policy.safePolicy (allScene r₀) d).top) (hV : O.Lap V) (hlate : ¬ R.Cur V) (hocc : ∃ P T, O.Pref (P ++ wpow V O.d ++ T))
    (hw : (allScene r₀).Way X nn) (hv : Big (π) (.point a) (.point u) X)
    (hu : O.pref (a⁻¹ * u) = P₀ ++ (wpow V k ++ B)) (hst : Str O a u nn q N P)
    (hne : (π).p X (.point c) ≠ (π).p X (.point u))
    (hcw : ∃ T', O.pref (a⁻¹ * c) = P₀ ++ (wpow V (m + 1) ++ T')) (hm : 4 ≤ m) (hk : m + 1 ≤ k) :
    P₀.length < P.length ∧ P₀.length + m * V.length < P.length + N * nn.p := by
  have lX : IsLine X := hv.1
  obtain ⟨w, L, hVw⟩ := late_of (R := R) hV hlate hocc
  have hpow : ∀ j : Nat, seg w 0 (j * V.length) = wpow V j := fun j => by
    rw [seg_pow L.per, hVw]
  have ru : Rch O a P₀ w u ((m + 1) * V.length) := by
    obtain ⟨r, rfl⟩ : ∃ r, k = m + 1 + r := ⟨k - (m + 1), by omega⟩
    exact ⟨wpow V r ++ B, by rw [hu, hpow, wpow_add]; simp only [List.append_assoc]⟩
  have rc : Rch O a P₀ w c ((m + 1) * V.length) := by
    obtain ⟨T', hT'⟩ := hcw
    exact ⟨T', by rw [hT', hpow]⟩
  have h6 : 5 * V.length ≤ (m + 1) * V.length := Nat.mul_le_mul_right _ (by omega)
  have low := Policy.startsAfter (d:=d) L lX hw hN hst (ru.mono h6) (rc.mono h6) hne
  rw [Nat.add_mul,Nat.one_mul] at ru rc
  exact ⟨low, Policy.endsAfter (d:=d) L lX hw hN hst low ru rc hne⟩

/-- A violation stays fixed when the source recedes further along a
shared periodic tail. Only the opposite endpoint needs a tight comparison. -/
theorem persists {V P₀ S₀ : List A} {a b u c : G} {k m : Nat} {X : Obj R}
    (hV : O.Lap V) (hlate : ¬ R.Cur V) (hocc : ∃ P T, O.Pref (P ++ wpow V O.d ++ T))
    (h12k : 5 ≤ m) (hm : m ≤ k) (hk : k ≤ m + 1)
    (wu : O.pref (a⁻¹ * u) = P₀ ++ (wpow V k ++ S₀))
    (t : Close r₀ d n hn a b)
    (left : ∃ T', O.pref (a⁻¹ * b) = P₀ ++ (wpow V m ++ T'))
    (right : ∃ D, O.pref (c⁻¹ * u) = D ++ (wpow V 5 ++ S₀))
    (hv : Big (π) (.point a) (.point u) X) :
    (π).p X (.point a) = (π).p X (.point c) := by
  have lX : IsLine X := hv.1
  have dif : (π).p X (.point b) ≠ (π).p X (.point u) := by
    intro e
    have h := t X lX (fun he => by subst X; exact lX)
    have f := hv.2
    unfold Sharp.Proj.d at h f
    rw [e] at h; omega
  apply Classical.byContradiction
  intro ne
  -- the stretch
  have big : 10050 * n < (((π).p X (.point a) -
      (π).p X (.point u)).natAbs : Int) := hv.2
  obtain ⟨N, hN⟩ : ∃ N, N = O.d + (Policy.safePolicy (allScene r₀) d).top := ⟨_, rfl⟩
  have lift := hn.size
  rw [← Policy.safe_top (allScene r₀) d] at lift
  have d0 := O.d_pos
  obtain ⟨nn,q,_,_,hwy,trk⟩ := showsN (Policy.safePolicy (allScene r₀) d) ⟨X,lX⟩ ⟨.point a,fun h => h⟩ ⟨.point u,fun h => h⟩
    (k := N) (by omega) (by
      change 10050*n < Tight.dst ((Policy.safePolicy (allScene r₀) d).grid X (.point a)) ((Policy.safePolicy (allScene r₀) d).grid X (.point u)) at big
      refine Int.lt_of_le_of_lt ?_ big
      omega)
  obtain ⟨P,_,hst⟩ := trk.str
  change Str O a u nn q N P at hst
  obtain ⟨T, hT⟩ := hst.word
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨a1,a2⟩ := sits_left (d:=d) (n:=n) (hn:=hn) hN hV hlate hocc hwy hv wu hst dif
    left (by omega) (by omega)
  have hstr := Str.rev hst.phase hT hst.src
  have hVi : O.Lap (S.winv V) := O.lap_inv _ hV
  have hli : ¬ R.Cur (S.winv V) := fun hc => hlate (by
    have := R.cur_inv _ hc
    rw [S.winv_winv] at this
    exact this)
  have hoi : ∃ P T, O.Pref (P ++ wpow (S.winv V) O.d ++ T) := by
    obtain ⟨P,T,h⟩ := hocc
    have := h.inv
    rw [S.winv_append,S.winv_append,S.winv_wpow,←List.append_assoc] at this
    exact ⟨_,_,this⟩
  have hvr : Big (π) (.point u) (.point a) X :=
    ⟨lX,by rw [gap_comm]; exact hv.2⟩
  have rev {x : G} {F : List A} {j : Nat}
      (h : O.pref (x⁻¹ * u) = F ++ (wpow V j ++ S₀)) :
      O.pref (u⁻¹ * x) = S.winv S₀ ++ (wpow (S.winv V) j ++ S.winv F) := by
    rw [show u⁻¹*x = (x⁻¹*u)⁻¹ by group,O.pref_inv,h,S.winv_append,S.winv_append,
      S.winv_wpow,List.append_assoc]
  obtain ⟨D,wc⟩ := right
  obtain ⟨b1,b2⟩ := sits_left (d:=d) (n:=n) (hn:=hn) (m:=4) hN hVi hli hoi hwy.rev hvr
    (rev wu) hstr (Ne.symm ne) ⟨_,rev wc⟩ (by omega) (by omega)
  simp only [S.length_winv] at b1 b2
  -- the lengths
  have hlen := congrArg List.length (wu.symm.trans hT)
  simp only [List.length_append, length_wpow, nn.length_V] at hlen
  obtain ⟨w, L, hVw⟩ := late_of (R := R) hV hlate hocc
  have rk : Rch O a P₀ w u (k * V.length) := ⟨S₀, by rw [wu, seg_pow L.per, hVw]⟩
  have hs₁ : P.length = P₀.length + (P.length - P₀.length) := by omega
  have hpw := hst.power rk hs₁ (by omega)
  have hsh := L.power_short (hwy.cur (C := allScene r₀) lX) (by omega) hst.phase hpw
  have hrp : nn.rev.p = nn.p := nn.rev_p
  rw [hrp] at b2
  have e1 : k * V.length ≤ m' * V.length + 2 * V.length := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- One step: `k` laps from a tight word with `m` laps on the left and one with `d` on
the right. -/
theorem insert_one (hodd : n % 2 = 1) {V P₀ Q₀ S₀ T' : List A} {k m : Nat} (hV : O.Lap V)
    (hlate : ¬ R.Cur V) (hw : O.Pref (P₀ ++ wpow V k ++ S₀)) (h12k : 5 ≤ m) (hm : m ≤ k)
    (hk : k ≤ m + 1)
    (h1 : O.Pref (P₀ ++ wpow V m ++ T')) (t1 : Close r₀ d n hn 1 (S.ev (P₀ ++ wpow V m ++ T')))
    (h2 : O.Pref (Q₀ ++ wpow V O.d ++ S₀))
    (t2 : Close r₀ d n hn 1 (S.ev (Q₀ ++ wpow V O.d ++ S₀))) :
    Close r₀ d n hn 1 (S.ev (P₀ ++ wpow V k ++ S₀)) := by
  apply Classical.byContradiction
  intro hnt
  obtain ⟨X, hv⟩ := viol_of_not_tight hodd hnt
  have lX : IsLine X := hv.1
  obtain ⟨u, hu⟩ : ∃ u, u = S.ev (P₀ ++ wpow V k ++ S₀) := ⟨_, rfl⟩
  rw [← hu] at hv
  have one_inv : ∀ x : G, (1 : G)⁻¹ * x = x := fun x => by group
  have wu : O.pref ((1 : G)⁻¹ * u) = P₀ ++ (wpow V k ++ S₀) := by
    rw [one_inv, hu, hw.eq, List.append_assoc]
  obtain ⟨c, hc⟩ : ∃ c, c = u * (S.ev (Q₀ ++ wpow V O.d ++ S₀))⁻¹ := ⟨_, rfl⟩
  have tc : Close r₀ d n hn u c := by
    have h3 := close_swap (close_move c t2)
    have e1 : c * S.ev (Q₀ ++ wpow V O.d ++ S₀) = u := by rw [hc]; group
    have e2 : c * 1 = c := mul_one c
    rw [e1, e2] at h3
    exact h3
  have rc : O.pref (c⁻¹ * u) = Q₀ ++ (wpow V O.d ++ S₀) := by
    rw [hc,show (u * (S.ev (Q₀ ++ wpow V O.d ++ S₀))⁻¹)⁻¹ * u =
      S.ev (Q₀ ++ wpow V O.d ++ S₀) by group,h2.eq,List.append_assoc]
  have eq := persists hV hlate ⟨Q₀,S₀,h2⟩ h12k hm hk wu t1
    ⟨T',by rw [one_inv,h1.eq,List.append_assoc]⟩ ⟨Q₀ ++ wpow V (O.d-5), by
        rw [rc,show wpow V O.d = wpow V (O.d-5) ++ wpow V 5 by rw [←wpow_add]; congr 1; omega];simp only [List.append_assoc]⟩ hv
  have small := tc X lX (fun he => by subst X; exact lX)
  have big := hv.2
  rw [gap_comm] at small
  unfold Sharp.Proj.d at big small
  rw [eq] at big
  omega

/-- **Splicing for the new preferred words.** -/
theorem splice_close (hodd : n % 2 = 1) {V P₀ T₀ Q₀ S₀ : List A} (hV : O.Lap V)
    (hlate : ¬ R.Cur V) (h1 : O.Pref (P₀ ++ wpow V O.d ++ T₀))
    (t1 : Close r₀ d n hn 1 (S.ev (P₀ ++ wpow V O.d ++ T₀)))
    (h2 : O.Pref (Q₀ ++ wpow V O.d ++ S₀))
    (t2 : Close r₀ d n hn 1 (S.ev (Q₀ ++ wpow V O.d ++ S₀))) (k : Nat) (hk : O.d ≤ k) :
    Close r₀ d n hn 1 (S.ev (P₀ ++ wpow V k ++ S₀)) := by
  have hpk : ∀ k, O.d ≤ k → O.Pref (P₀ ++ wpow V k ++ S₀) := fun k hk => h1.splice hV h2 hk
  obtain ⟨j, rfl⟩ : ∃ j, k = O.d + j := ⟨k - O.d, by omega⟩
  clear hk
  induction j with
  | zero =>
    exact insert_one hodd hV hlate (hpk _ (by omega)) (by omega : 5 ≤ O.d) (Nat.le_refl _) (by omega)
      h1 t1 h2 t2
  | succ j ih =>
    exact insert_one hodd hV hlate (hpk _ (by omega)) (m := O.d + j) (by omega) (by omega) (by omega)
      (hpk _ (by omega)) ih h2 t2

end Paths.Scene.Measure.RealN
