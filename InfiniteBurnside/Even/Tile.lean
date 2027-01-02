import InfiniteBurnside.Even.Project
/-! Repeat an edge interval under a shift. Whole forward
intervals on paths suffice to construct a two-sided line. -/
namespace EB.Tiling
variable {G : Type} [Group G] {S : PathSys G}

theorem zInc (g : G) (i : Int) : g ^ (i+1) = g * g ^ i := by
  rw [Int.add_comm,zpow_add,zpow_one]

/-- A fundamental interval of directed edges extended by a group shift. -/
def tile (e₀ : S.E) (g : G) (l : List S.E) (i : Int) : S.E :=
  g ^ (i / (l.length : Int)) • (l[(i % l.length).toNat]?).getD e₀

theorem shift_tile (e₀ : S.E) (g : G) (l : List S.E) (pos : 0 < l.length) (i : Int) :
    g • tile e₀ g l i = tile e₀ g l (i+l.length) := by
  have e : (i+(l.length:Int))%l.length = i % l.length := by
    rw [Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]
  rw [tile,tile,e,Int.add_ediv_of_dvd_right (Int.dvd_refl _),Int.ediv_self (by omega),zInc,
      mul_smul]

theorem fundamental (e₀ : S.E) (g : G) (l : List S.E) : seg (tile e₀ g l) 0 l.length = l := by
  apply List.ext_getElem?
  intro j
  by_cases h : j < l.length
  · rw [seg_get _ _ _ _ h,Int.zero_add,tile,Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast,List.getElem?_eq_getElem h]
    rw [zpow_zero,one_smul]; rfl
  · rw [seg_get_none _ _ _ _ (by omega),List.getElem?_eq_none (by omega)]

theorem shifted {f : Int → S.E} {u : G} {d : Int} (shift : ∀ i, u • f i = f (i+d))
    (j : Int) (m : Nat) :
    seg f (j*d) m = (seg f 0 m).map (fun e => u ^ j • e) := by
  unfold seg
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  change f _ = u ^ j • f (0+k)
  rw [shift_zpow (S := S) shift]; congr 1; omega

theorem occurs {f : Int → S.E} {d : Nat} {g : G}
    (pos : 0 < d) (move : ∀ i, g • f i = f (i+d))
    (full : ∀ k : Nat, ∃ a b, seg f 0 (k*d) <:+: S.path a b)
    (c : Int) (m : Nat) : ∃ a b, seg f c m <:+: S.path a b := by
  let j := c / d
  let r := (c % d).toNat
  have lo : 0 ≤ c % d := Int.emod_nonneg _ (by omega)
  have hi : c % d < d := Int.emod_lt_of_pos _ (by omega)
  have e : j*d + ↑r = c := by
    have h := Int.emod_add_mul_ediv c (d : Int)
    unfold j r; rw [Int.mul_comm]; omega
  obtain ⟨a,b,eq⟩ := full (m+1)
  refine ⟨g ^ j*a,g ^ j*b,?_⟩
  rw [S.smul_path]
  have align := shifted move j ((m+1)*d)
  change seg f c m <:+: (S.path a b).map (fun e => g ^ j • e)
  refine List.IsInfix.trans (l₂ := seg f (j*d) ((m+1)*d)) ?_ ?_
  case refine_2 => rw [align]; exact eq.map _
  have bound : m+r ≤ (m+1)*d := by
    have le := Nat.mul_le_mul_left m pos
    rw [Nat.succ_mul]
    unfold r; omega
  apply List.infix_iff_getElem?.mpr
  simp only [length_seg]
  refine ⟨r,bound,?_⟩
  intro l hl
  rw [seg_get _ _ _ _ (by omega),show j*(d:Int)+↑(l+r) = c+↑l by omega]
  exact (seg_get _ _ _ _ hl).symm.trans (List.getElem?_eq_getElem (by simpa using hl))

def laps (g : G) (w : List S.E) : ℕ → List S.E
  | 0 => []
  | k+1 => w ++ (laps g w k).map (fun e => g • e)

theorem repetitions (e₀ : S.E) (g : G) (l : List S.E) (pos : 0 < l.length) (k : ℕ) :
    seg (tile e₀ g l) 0 (k*l.length) = laps g l k := by
  induction k with
  | zero => simp [seg,laps]
  | succ k ih =>
    have e := shifted (shift_tile e₀ g l pos) 1 (k*l.length)
    rw [one_mul,zpow_one,ih] at e
    rw [Nat.succ_mul,Nat.add_comm,seg_add,zero_add,fundamental,e,laps]

theorem from_laps {g : G} {l : List S.E} (pos : 0 < l.length)
    (occ : ∀ k, ∃ a b, laps g l k <:+: S.path a b) : Translates S g := by
  let e₀ := l[0]'pos
  have shift := shift_tile e₀ g l pos
  refine ⟨_,⟨⟨_,pos,g,shift⟩,occurs pos shift ?_⟩,l.length,by omega,shift⟩
  intro k
  rw [repetitions e₀ g l pos k]
  exact occ k

end EB.Tiling
