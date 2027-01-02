import InfiniteBurnside.Even.FreeRules
import InfiniteBurnside.Even.Axis
/-! Minimal conjugates and periodic edge axes in the free tree. -/
set_option autoImplicit false
namespace EB.Base
open EPaths EPaths.Free EOdd
variable {a g : FG} {v : Word}

theorem double (ne : v ≠ []) (r : Red v)
    (cyclic : ∀ x y, v = x ++ y → Red (y++x)) : Red (v++v) := by
  cases v with
  | nil => contradiction
  | cons i w =>
    by_cases wn : w = []
    · subst w; exact ⟨opposite _,r⟩
    have s : Red (w++[i]) := cyclic [i] w rfl
    have u := Red.join (u := [i]) (v := w) (w := [i]) r s wn
    have m := Red.join (u := i::w) (v := [i]) (w := w) u r (by simp)
    rw [List.append_assoc] at m
    exact m

theorem cyclicShort (w₀ : Word) (g : FG) (ne : g ≠ 1) (e₀ : g = S.ev w₀) :
    ∃ a v, v.length ≤ w₀.length ∧ v ≠ [] ∧ Red (v++v) ∧ g*a = a*S.ev v := by
  let P : Nat → Prop := fun n => ∃ a w, g*a = a*S.ev w ∧ w.length = n
  have start : ∃ n, P n := ⟨_,1,g.val,by rw [pref_ev,EPaths.mul_one,EPaths.one_mul],rfl⟩
  obtain ⟨n,⟨a,w,eq,rfl⟩,minim⟩ := leastNat start
  have red : ∀ u : Word, u.length = w.length → ∀ b, g*b = b*S.ev u → Red u := by
    intro u l b h
    apply (lower u).2
    have m := minim _ ⟨b,(S.ev u).val,by rw [pref_ev,h],rfl⟩
    exact Nat.le_antisymm (lower u).1 (l ▸ m)
  have wn : w ≠ [] := by
    intro e; rw [e,S.ev_nil,EPaths.mul_one] at eq
    exact ne (EPaths.mul_right_cancel (eq.trans (EPaths.one_mul a).symm))
  refine ⟨a,w,minim _ ⟨1,w₀,by rw [e₀,EPaths.mul_one,EPaths.one_mul],rfl⟩,wn,double wn (red _ rfl _ eq) ?_,eq⟩
  intro x y e
  apply red _ (by rw [e]; simp [Nat.add_comm]) (a*S.ev x)
  rw [← EPaths.mul_assoc,eq,e,S.ev_append,S.ev_append]
  simp only [EPaths.mul_assoc]

theorem cyclicWord (g : FG) (ne : g ≠ 1) :
    ∃ a v, v ≠ [] ∧ Red (v++v) ∧ g*a = a*S.ev v := by
  obtain ⟨a,v,_,proof⟩ := cyclicShort g.val g ne (pref_ev g).symm
  exact ⟨a,v,proof⟩

theorem zInc (g : FG) (i : Int) : g ^ (i+1) = g * g ^ i := by
  rw [Int.add_comm,zpow_add,zpow_one]

/-- A fundamental interval of directed edges extended by a group shift. -/
def tile (g : FG) (l : List Edge) (i : Int) : Edge :=
  g ^ (i / (l.length : Int)) • (l[(i % l.length).toNat]?).getD (1,(false,true))

theorem shift_tile (g : FG) (l : List Edge) (pos : 0 < l.length) (i : Int) :
    g • tile g l i = tile g l (i+l.length) := by
  have e : (i+(l.length:Int))%l.length = i % l.length := by
    rw [Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]
  rw [tile,tile,e,Int.add_ediv_of_dvd_right (Int.dvd_refl _),Int.ediv_self (by omega),zInc,
      mul_smul]

theorem fundamental (g : FG) (l : List Edge) : seg (tile g l) 0 l.length = l := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < l.length
  · rw [seg_get _ _ _ _ h,Int.zero_add,tile,Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast,List.getElem?_eq_getElem h]
    rw [zpow_zero,one_smul]; rfl
  · rw [seg_get_none _ _ _ _ (by omega),List.getElem?_eq_none (by omega)]

theorem shifted {f : Int → Edge} {u : FG} {d : Int} (shift : ∀ i, u • f i = f (i+d))
    (j : Int) (m : Nat) :
    seg f (j*d) m = (seg f 0 m).map (fun e => u ^ j • e) := by
  unfold seg
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  change f _ = u ^ j • f (0+k)
  rw [shift_zpow (S := graph) shift]; congr 1; omega

theorem many (ne : v ≠ []) (move : g*a = a*S.ev v) (k : Nat) :
    seg (tile g (route a v)) 0 (k*v.length) = route a (wpow v k) := by
  have pos : 0 < (route a v).length := by rw [size]; simp [List.length_pos_iff,ne]
  have e := shift_tile g (route a v) pos
  have d := fundamental g (route a v)
  rw [size] at e d
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    have mid := shifted e 1 (k*v.length)
    rw [Int.one_mul,zpow_one] at mid
    rw [Nat.succ_mul,Nat.add_comm,seg_add,d,Int.zero_add,mid,ih,← translate,move,wpow_succ,append]

end EB.Base
