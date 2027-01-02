import InfiniteBurnside.Even.FreeStack
import InfiniteBurnside.Even.PathSys

/-! Start before imposing any relations. A directed Cayley edge
remembers its source and its signed letter. -/
set_option autoImplicit false
namespace EB.Base
open EPaths EPaths.Free EOdd

abbrev Edge := FG × Letter
instance freeGroup : Group FG where
  one := EPaths.Grp.one
  mul := EPaths.Grp.mul
  inv := EPaths.Grp.inv
  mul_assoc := EPaths.mul_assoc
  one_mul := EPaths.one_mul
  mul_one := EPaths.mul_one
  inv_mul_cancel := EPaths.inv_mul

instance edgeAct : MulAction FG Edge where
  smul g e := (g * e.1,e.2)
  one_smul e := by change ((1 : FG)*e.1,e.2) = e; rw [EPaths.one_mul]
  mul_smul g h e := by change (g*h*e.1,e.2) = (g*(h*e.1),e.2); rw [EPaths.mul_assoc]

def flip (e : Edge) : Edge := (e.1 * S.gen e.2, opp e.2)

def route : FG → Word → List Edge
  | _,[] => []
  | a,x::xs => (a,x) :: route (a * S.gen x) xs

variable {a b c : FG} {w : Word}

theorem append (a : FG) (x y : Word) :
    route a (x++y) = route a x ++ route (a * S.ev x) y := by
  induction x generalizing a with
  | nil => simp [route,S.ev_nil,EPaths.mul_one]
  | cons t x ih =>
    rw [List.cons_append,route,route,ih,List.cons_append,S.ev_cons,EPaths.mul_assoc]

@[simp] theorem labels (a : FG) (w : Word) : (route a w).map Prod.snd = w := by
  induction w generalizing a <;> simp_all [route]

@[simp] theorem size (a : FG) (w : Word) : (route a w).length = w.length := by
  simpa only [List.length_map] using congrArg List.length (labels a w)

theorem walk (a : FG) (w : Word) : Walk Prod.fst flip a (route a w) (a * S.ev w) := by
  induction w generalizing a with
  | nil => simp [route,Walk,S.ev_nil,EPaths.mul_one]
  | cons t w ih =>
    rw [route,Walk,S.ev_cons,← EPaths.mul_assoc]
    exact ⟨rfl,ih _⟩

theorem translate (g a : FG) (w : Word) :
    route (g*a) w = (route a w).map (fun e => g • e) := by
  induction w generalizing a with
  | nil => rfl
  | cons t w ih => rw [route,route,EPaths.mul_assoc,ih]; rfl

theorem reverse (a : FG) (w : Word) :
    route (a*S.ev w) (rev w) = ((route a w).map flip).reverse := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    have e : S.ev (rev w) = (S.ev w)⁻¹ := S.ev_winv w
    rw [rev_cons,append,S.ev_cons,← EPaths.mul_assoc,ih,e,EPaths.mul_assoc _ (S.ev w),EPaths.mul_inv,EPaths.mul_one,
        route,route,route,List.map_cons,List.reverse_cons]
    rfl

def geod (a b : FG) : List Edge := route a (a⁻¹ * b).val

theorem endOf (a b : FG) : a * S.ev (a⁻¹*b).val = b := by
  rw [pref_ev,EPaths.mul_inv_left]

theorem geod_eq (r : Red w) (t : a*S.ev w = b) : geod a b = route a w := by
  rw [geod,← t,EPaths.inv_mul_left,fixed r]

def graph : PathSys FG where
  E := Edge
  V := FG
  aE := edgeAct
  aV := inferInstance
  inv := flip
  inv_inv := by
    rintro ⟨x,i⟩
    have v : S.gen (opp i) = (S.gen i)⁻¹ := S.gen_bar i
    simp [flip,v,twice,EPaths.mul_assoc,EPaths.mul_inv,EPaths.mul_one]
  smul_inv := by
    intro g e
    change (g*(e.1*S.gen e.2),opp e.2) = (g*e.1*S.gen e.2,opp e.2)
    rw [EPaths.mul_assoc]
  src := Prod.fst
  smul_src := fun _ _ => rfl
  pt := id
  smul_pt := fun _ _ => rfl
  path := geod
  walk := by
    intro a b
    have k := walk a (a⁻¹*b).val
    rw [endOf] at k
    exact k
  smul_path := by
    intro g a b
    rw [geod,geod,EPaths.mul_inv_rev,EPaths.mul_assoc,EPaths.inv_mul_left,translate]
  rev_path := by
    intro a b
    have r := reverse a (a⁻¹*b).val
    rw [endOf] at r
    rw [geod,geod,show b⁻¹*a = (a⁻¹*b)⁻¹ by rw [EPaths.mul_inv_rev,EPaths.inv_inv]]
    change route b (run (rev (a⁻¹*b).val) []) = _
    rw [run_fixed (red_rev (a⁻¹*b).property),r]
  path_self := by intro a; rw [geod,EPaths.inv_mul]; rfl
  path_ne := by
    intro a b e
    have t := endOf a b
    have l := labels a (a⁻¹*b).val
    unfold geod at e
    rw [e,List.map_nil] at l
    rw [← l,S.ev_nil,EPaths.mul_one] at t
    exact t
  stab := by
    intro x
    refine Finite.of_injective (fun _ => ()) ?_
    intro g h _
    apply Subtype.ext
    have eg : g.val * x = x := g.property
    have eh : h.val * x = x := h.property
    exact EPaths.mul_right_cancel (eg.trans eh.symm)

theorem read_path (a b : FG) : (geod a b).map Prod.snd = (a⁻¹*b).val := labels _ _

theorem cut {U V : List Edge} (e : geod a b = U ++ V) :
    U = route a (U.map Prod.snd) ∧
    V = route (a * S.ev (U.map Prod.snd)) (V.map Prod.snd) ∧
    a * S.ev (U.map Prod.snd) * S.ev (V.map Prod.snd) = b ∧
    Red (U.map Prod.snd ++ V.map Prod.snd) := by
  have t := (read_path a b).symm
  rw [e,List.map_append] at t
  have h := endOf a b
  rw [t,S.ev_append,← EPaths.mul_assoc] at h
  rw [geod,t,append] at e
  exact ⟨(List.append_inj_left e (by simp)).symm,
    (List.append_inj_right e (by simp)).symm,h,by rw [← t]; exact (a⁻¹*b).property⟩

end EB.Base
