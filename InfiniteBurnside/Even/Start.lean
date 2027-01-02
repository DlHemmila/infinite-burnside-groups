import InfiniteBurnside.Even.FreeAxis
import InfiniteBurnside.Even.Ranks
/-! Construct the first space and prove the startup invariant. -/
set_option autoImplicit false
namespace EB.Base
open EPaths EPaths.Free EOdd EvenBurnside.Limit

theorem occurs {f : Int → graph.E} {d : Nat} {g : FG}
    (pos : 0 < d) (move : ∀ i, g • f i = f (i+d))
    (full : ∀ k : Nat, ∃ a b, seg f 0 (k*d) = graph.path a b)
    (c : Int) (m : Nat) : ∃ a b, seg f c m <:+: graph.path a b := by
  let j := c / d
  let r := (c % d).toNat
  have lo : 0 ≤ c % d := Int.emod_nonneg _ (by omega)
  have hi : c % d < d := Int.emod_lt_of_pos _ (by omega)
  have e : j*d + ↑r = c := by
    have h := Int.emod_add_mul_ediv c (d : Int)
    unfold j r; rw [Int.mul_comm]; omega
  obtain ⟨a,b,eq⟩ := full (m+1)
  refine ⟨g ^ j*a,g ^ j*b,?_⟩
  rw [graph.smul_path,← eq]
  have align := shifted move j ((m+1)*d)
  change seg f c m <:+: ((seg f 0 ((m+1)*d)) : List Edge).map (fun e => g ^ j • e)
  refine List.IsInfix.trans (l₂ := seg f (j*d) ((m+1)*d)) ?_ ⟨[],[],?_⟩
  case refine_2 => rw [List.nil_append,List.append_nil]; exact align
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

theorem axes (n : Nat) (u : FG) (bad : u ^ n ≠ 1) :
    ∃ f : Int → graph.E, Lin graph f ∧ ∃ s : Int, 0 < s ∧ ∀ i, u • f i = f (i+s) := by
  have ne : u ≠ 1 := by intro e; exact bad (by rw [e,one_pow])
  obtain ⟨a,v,nv,r,move⟩ := cyclicWord u ne
  have sizeV : 0 < v.length := by simp [List.length_pos_iff,nv]
  have step := shift_tile u (route a v) (by rw [size]; exact sizeV)
  rw [size] at step
  refine ⟨tile u (route a v),⟨⟨_,sizeV,u,step⟩,occurs sizeV step ?_⟩,v.length,by omega,step⟩
  intro k
  exact ⟨a,a*S.ev (wpow v k),(many nv move k).trans (geod_eq (r.powers nv k) rfl).symm⟩

def space : Space where
  G := FG
  groupLaw := inferInstance
  S := graph
  gen i := S.gen (i,true)

theorem evaluation (w : Word) : space.ev w = S.ev w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have e : (signs space.gen).gen t = S.gen t := by rcases t with ⟨i,b⟩; cases b <;> rfl
    change (signs space.gen).gen t * space.ev w = S.gen t * S.ev w
    rw [e,ih]

theorem spells {w : Word} (red : Red w) : space.trail w = route 1 w := by
  unfold Space.trail
  rw [evaluation]
  exact geod_eq red (EPaths.one_mul _)

theorem letters (i k : Nat) : (segment i k).length = k ∧
    ∀ j, j < k → (segment i k)[j]? = some (EWords.tm (i+j),true) := by
  induction k with
  | zero => simp [EvenBurnside.Limit.segment]
  | succ k ih =>
    rw [EvenBurnside.Limit.segment]
    refine ⟨by simp [syllable,ih.1],?_⟩
    intro j hj
    by_cases h : j < k
    · rw [List.getElem?_append_left (by omega),ih.2 j h]
    · rw [List.getElem?_append_right (by omega),ih.1,show j=k by omega,Nat.sub_self]
      rfl

theorem positive {w : Word} (h : ∀ t ∈ w, t.2 = true) : Red w := by
  induction w with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih (fun t e => h t (List.mem_cons_of_mem _ e))⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      intro e
      have h1 := h x (by simp)
      have h2 := h y (by simp)
      exact Bool.false_ne_true (by simpa [opp,h1,h2] using congrArg Prod.snd e)

theorem noFold (i k : Nat) : Red (segment i k) := by
  apply positive
  intro t mem
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have h : j < k := by
    apply Nat.lt_of_not_ge; intro bad
    rw [List.getElem?_eq_none (by rw [(letters i k).1]; omega)] at hj
    contradiction
  rw [(letters i k).2 j h] at hj
  exact (congrArg Prod.snd (Option.some.inj hj)).symm

theorem startup (n : Nat) : Tree (space.rank (rules n) (axes n)) where
  unit := by
    intro r h
    have m := (space.rank (rules n) (axes n)).fit _ _ h
    have z := (space.rank (rules n) (axes n)).vanish [] ((space.rank (rules n) (axes n)).group.eqv.refl _)
    omega
  letter := by
    intro t r h
    change ContainsLaps graph (space.trail [t]) 15 r at h
    have l := h.fit
    rw [spells (Red.one t), size,List.length_singleton] at l
    omega
  long := by
    intro i k pos
    change 0 < (space.trail (segment i k)).length
    rw [spells (noFold i k),size,(letters i k).1]
    exact pos
  periodic := by
    intro i k r h
    change ContainsLaps graph (space.trail (segment i k)) 15 r at h
    obtain ⟨f,c,lin,rfl,e⟩ := h
    obtain ⟨s,hit⟩ := infix_at e
    have pos := lin.pos
    have l := hit.len (by omega)
    have decode : (space.trail (segment i k)).map Prod.snd = segment i k := by
      rw [spells (noFold _ _),labels]
    rw [spells (noFold _ _),size,(letters i k).1] at l
    have bits (j) (lt : j < 15*per f) :
        (f (c+j)).2.1 = EWords.tm (i+(s+j)) := by
      have bit := (letters i k).2 (s+j) (by omega)
      rw [← decode,List.getElem?_map] at bit
      have t := congrArg (Option.map Prod.snd) (hit j lt)
      exact congrArg Prod.fst (Option.some.inj (t.symm.trans bit))
    refine ⟨⟨s,per f,pos,by omega,?_⟩⟩
    intro j hj
    have same : (f (c+j)).2.1 = (f (c+↑(j+per f))).2.1 := by
      rw [show c+↑(j+per f) = c+j+↑(per f) by omega,← lin.sh_spec]
      rfl
    rw [bits j (by omega),bits (j+per f) (by omega)] at same
    simpa only [Nat.add_assoc] using same

end EB.Base
